/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/catchUpDefrag.lean` (defrag plan step 2,
`notes/defrag-proof/plan.md`, "The catch-up's proof"). Lean-first (no Rocq counterpart).

As the etcdapi example's `defragdb`: the live read transaction `tx` split in halves (the root cursor,
`Tx.Bucket`, the bucket cursors and `ForEach` on one; the other the pool `cuPool` the values `Put` keeps
are lent from, given back at each commit of the temporary writer by `putLoan_done`), the temporary
writer at its whole right. The root cursor walks `rootCurEnts D`; the outer invariant: the writer's
contents hold `D`'s bucket on the first `j` names and `Dt`'s elsewhere (`cuMix`). A bucket's copy
(`cuCov`): its entries agree with the live bucket's, every entry the copy has visited is present, and
so is every live entry below the recorded last key (a safe-range bucket's recorded part, `bktUpTo`).
Every `limit` entries of a safe-range bucket the writer commits (its whole right comes back with the
mapping flag set) and `Begin(true)` reopens it, which then cannot fail (`DB.Begin.spec`'s flag and
closer token).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.catchUpDefrag
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.verifyBulkCopyConsistency
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.isRegisteredSafeRangeBucket
public import Spec.go_etcd_io.bbolt.DB__Begin
public import Spec.go_etcd_io.bbolt.Tx__Cursor
public import Spec.go_etcd_io.bbolt.Tx__Bucket
public import Spec.go_etcd_io.bbolt.Tx__CreateBucketIfNotExists
public import Spec.go_etcd_io.bbolt.Tx__Commit
public import Spec.go_etcd_io.bbolt.Tx__Rollback
public import Spec.go_etcd_io.bbolt.Cursor__First
public import Spec.go_etcd_io.bbolt.Cursor__Next
public import Spec.go_etcd_io.bbolt.Cursor__Seek
public import Spec.go_etcd_io.bbolt.Bucket__Cursor
public import Spec.go_etcd_io.bbolt.Bucket__ForEach
public import Spec.go_etcd_io.bbolt.Bucket__Put
public import Perennial.Spec.bytes.Equal

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs go_etcd_io.etcd.server.v3.storage.backend
open bbolt (Data BktData BoltEnt bktEnts rootCurEnts seekIdx TxView)

namespace backend

/-! ### Pure lemmas -/

private theorem cu_mem_bktEnts (m : BktData) (e : BoltEnt) : e ∈ bktEnts m ↔ m.lookup e.1 = some e.2 := by
  unfold bktEnts
  rw [(List.mergeSort_perm _ _).mem_iff]
  obtain ⟨k, v⟩ := e
  exact GMap.mem_toList _ _ _

private theorem cu_bktEnts_get (m : BktData) (i : Nat) (e : BoltEnt) (h : (bktEnts m)[i]? = some e) :
    m.lookup e.1 = some e.2 :=
  (cu_mem_bktEnts m e).1 (List.mem_of_getElem? h)

private theorem cu_mem_rootCurEnts (D : Data) (e : BoltEnt) :
    e ∈ rootCurEnts D ↔ e.2 = [] ∧ ∃ m, D.lookup e.1 = some m := by
  unfold rootCurEnts
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_map]
  constructor
  · rintro ⟨⟨k, m⟩, hm, rfl⟩
    exact ⟨rfl, m, (GMap.mem_toList D k m).1 hm⟩
  · rintro ⟨h2, m, hm⟩
    refine ⟨(e.1, m), (GMap.mem_toList D e.1 m).2 hm, ?_⟩
    obtain ⟨e1, e2⟩ := e
    simp only at h2 ⊢
    rw [h2]

private theorem cu_rootCurEnts_nodup (D : Data) : ((rootCurEnts D).map Prod.fst).Nodup := by
  unfold rootCurEnts
  rw [((List.mergeSort_perm _ _).map Prod.fst).nodup_iff, List.map_map]
  exact GMap.toList_keys_nodup D

private theorem cu_take_nmem (l : List BoltEnt) (j : Nat) (e : BoltEnt) (hnd : (l.map Prod.fst).Nodup)
    (he : l[j]? = some e) : e.1 ∉ (l.take j).map Prod.fst := by
  intro hmem
  have hlt : j < l.length := (List.getElem?_eq_some_iff.1 he).1
  have hsplit : l.map Prod.fst = (l.take j).map Prod.fst ++ (l.drop j).map Prod.fst := by
    rw [← List.map_append, List.take_append_drop]
  rw [hsplit] at hnd
  have hdrop : e.1 ∈ (l.drop j).map Prod.fst := by
    rw [List.drop_eq_getElem_cons hlt]
    have : l[j] = e := (List.getElem?_eq_some_iff.1 he).2
    rw [this]
    exact List.mem_cons_self
  exact (List.nodup_append.1 hnd).2.2 _ hmem _ hdrop rfl

private theorem cu_take_succ (l : List BoltEnt) (j : Nat) (e : BoltEnt) (he : l[j]? = some e) :
    (l.take (j + 1)).map Prod.fst = (l.take j).map Prod.fst ++ [e.1] := by
  rw [List.take_add_one, he]
  simp

/-- The writer's contents in the outer loop: `D`'s bucket on the names `ks` done, `Dt`'s elsewhere. -/
private def cuMix (D Dt : Data) (ks : List GoString) (C : Data) : Prop :=
  ∀ x, C.lookup x = if x ∈ ks then D.lookup x else Dt.lookup x

private theorem cuMix_nil (D Dt : Data) : cuMix D Dt [] Dt := by
  intro x; simp

private theorem cuMix_snoc (D Dt : Data) (ks : List GoString) (C : Data) (n : GoString) (md : BktData)
    (h : cuMix D Dt ks C) (hmd : D.lookup n = some md) :
    cuMix D Dt (ks ++ [n]) (C.insert n md) := by
  intro x
  show (if n = x then some md else C.lookup x) = _
  by_cases hx : n = x
  · subst hx; simp [hmd]
  · rw [ite_eq_right hx, h x]
    have : (x ∈ ks ++ [n]) ↔ x ∈ ks := by
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd h.symm hx
      · exact Or.inl
    by_cases hk : x ∈ ks
    · rw [ite_eq_left hk, ite_eq_left (this.2 hk)]
    · rw [ite_eq_right hk, ite_eq_right (fun h' => hk (this.1 h'))]

private theorem cuMix_out (D Dt : Data) (ks : List GoString) (C : Data) (n : GoString)
    (h : cuMix D Dt ks C) (hn : n ∉ ks) : C.lookup n = Dt.lookup n := by
  rw [h n, ite_eq_right hn]

private theorem cuMix_end (D Dt : Data) (lk : GMap GoString GoString) (C : Data)
    (h : cuMix D Dt ((rootCurEnts D).map Prod.fst) C) (hok : catchUpOk D Dt lk) : C = D := by
  apply GMap.ext
  intro x
  rw [h x]
  by_cases hx : x ∈ (rootCurEnts D).map Prod.fst
  · rw [ite_eq_left hx]
  · rw [ite_eq_right hx]
    have hD : D.lookup x = none := by
      cases hd : D.lookup x with
      | none => rfl
      | some md =>
        exfalso; apply hx
        rw [List.mem_map]
        exact ⟨(x, []), (cu_mem_rootCurEnts D (x, [])).2 ⟨rfl, md, hd⟩, rfl⟩
    rw [hD]
    cases ht : Dt.lookup x with
    | none => rfl
    | some m =>
      obtain ⟨md, hmd, -⟩ := hok.2 x m ht
      rw [hD] at hmd; cases hmd

/-- A bucket's copy `bk` of the live bucket `md` after the `i`-th entry: its entries are `md`'s, every
entry visited from `s` on is present, and so is every live entry with a key in `L`. -/
private def cuCov (md bk : BktData) (L : GoString → Prop) (s i : Nat) : Prop :=
  (∀ kk v, bk.lookup kk = some v → md.lookup kk = some v) ∧
  (∀ kk, L kk → md.lookup kk ≠ none → bk.lookup kk ≠ none) ∧
  (∀ p e, s ≤ p → p < i → (bktEnts md)[p]? = some e → bk.lookup e.1 ≠ none)

private theorem cuCov_put (md bk : BktData) (L : GoString → Prop) (s i : Nat) (e : BoltEnt)
    (h : cuCov md bk L s i) (he : (bktEnts md)[i]? = some e) :
    cuCov md (bk.insert e.1 e.2) L s (i + 1) := by
  have hme := cu_bktEnts_get md i e he
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro kk v hk
    change (if e.1 = kk then some e.2 else bk.lookup kk) = some v at hk
    by_cases hx : e.1 = kk
    · rw [ite_eq_left hx] at hk; subst hx; cases hk; exact hme
    · rw [ite_eq_right hx] at hk; exact h1 kk v hk
  · intro kk hL hmd
    change (if e.1 = kk then some e.2 else bk.lookup kk) ≠ none
    by_cases hx : e.1 = kk
    · rw [ite_eq_left hx]; simp
    · rw [ite_eq_right hx]; exact h2 kk hL hmd
  · intro p e' hs hp he'
    change (if e.1 = e'.1 then some e.2 else bk.lookup e'.1) ≠ none
    by_cases hx : e.1 = e'.1
    · rw [ite_eq_left hx]; simp
    · rw [ite_eq_right hx]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | hp
      · exact h3 p e' hs hp he'
      · subst hp; rw [he] at he'; cases he'; exact absurd rfl hx

private theorem cuCov_skip (md bk : BktData) (L : GoString → Prop) (s i : Nat) (e : BoltEnt)
    (h : cuCov md bk L s i) (he : (bktEnts md)[i]? = some e) (hL : L e.1) :
    cuCov md bk L s (i + 1) := by
  have hme := cu_bktEnts_get md i e he
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  intro p e' hs hp he'
  rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | hp
  · exact h3 p e' hs hp he'
  · subst hp; rw [he] at he'; cases he'
    exact h2 e.1 hL (by rw [hme]; simp)

private theorem cuCov_end (md bk : BktData) (L : GoString → Prop) (s i : Nat)
    (h : cuCov md bk L s i) (hi : (bktEnts md).length ≤ i)
    (hL : ∀ p e, p < s → (bktEnts md)[p]? = some e → L e.1) : bk = md := by
  obtain ⟨h1, h2, h3⟩ := h
  apply GMap.ext
  intro kk
  cases hm : md.lookup kk with
  | none =>
    cases hb : bk.lookup kk with
    | none => rfl
    | some v => rw [h1 kk v hb] at hm; cases hm
  | some v =>
    have hmem : (kk, v) ∈ bktEnts md := (cu_mem_bktEnts md (kk, v)).2 hm
    obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem hmem
    have hp' : (bktEnts md)[p]? = some (kk, v) := by rw [List.getElem?_eq_getElem hp, hpe]
    have hne : bk.lookup kk ≠ none := by
      by_cases hs : s ≤ p
      · exact h3 p (kk, v) hs (Nat.lt_of_lt_of_le hp hi) hp'
      · exact h2 kk (hL p (kk, v) (Nat.lt_of_not_le hs) hp') (by rw [hm]; simp)
    cases hb : bk.lookup kk with
    | none => exact absurd hb hne
    | some w => rw [h1 kk w hb] at hm; exact hm

private theorem cuCov_init_gen (md bk : BktData) (h : ∀ kk v, bk.lookup kk = some v → md.lookup kk = some v) :
    cuCov md bk (fun _ => False) 0 0 :=
  ⟨h, fun _ h _ => h.elim, fun _ _ _ hp _ => absurd hp (Nat.not_lt_zero _)⟩

private theorem cuCov_init_safe (md m : BktData) (k : GoString) (s : Nat) (h : bktUpTo md k m) :
    cuCov md m (fun kk => ¬ go.GoStringLt k kk) s s := by
  refine ⟨?_, ?_, fun _ _ h1 h2 _ => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)⟩
  · intro kk v hk
    rw [h kk] at hk
    by_cases hl : go.GoStringLt k kk
    · rw [ite_eq_left hl] at hk; cases hk
    · rw [ite_eq_right hl] at hk; exact hk
  · intro kk hl hmd
    rw [h kk, ite_eq_right hl]; exact hmd

private theorem cu_seek_prefix (es : List BoltEnt) (k : GoString) (p : Nat) (e : BoltEnt)
    (hp : p < seekIdx es k) (he : es[p]? = some e) : ¬ go.GoStringLt k e.1 := by
  unfold seekIdx at hp
  have hsplit := List.takeWhile_append_dropWhile (p := fun e => decide (go.GoStringLt e.1 k)) (l := es)
  have he' : (es.takeWhile (fun e => decide (go.GoStringLt e.1 k)))[p]? = some e := by
    rw [← hsplit, List.getElem?_append_left hp] at he
    exact he
  have hmem := List.mem_of_getElem? he'
  have hpr := List.all_eq_true.1 (List.all_takeWhile (p := fun e => decide (go.GoStringLt e.1 k)) (l := es)) e hmem
  simp only [decide_eq_true_eq] at hpr
  exact go.goStringLt_asymm hpr

private theorem cu_setBkt_setBkt (T : TxView) (n : GoString) (a b : BktData) :
    (T.setBkt n a).setBkt n b = T.setBkt n b := by
  cases T
  simp only [TxView.setBkt, GMap.insert_insert]

private theorem cu_setBkt_id (T : TxView) (n : GoString) (m : BktData) (h : T.cur.lookup n = some m) :
    T.setBkt n m = T := by
  cases T
  simp only [TxView.setBkt] at h ⊢
  rw [GMap.insert_id _ _ _ h]

private theorem cu_put_view (T : TxView) (C : Data) (n : GoString) (bk bk' : BktData)
    (h : T.cur = C.insert n bk) : (T.setBkt n bk').cur = C.insert n bk' := by
  show T.cur.insert n bk' = _
  rw [h, GMap.insert_insert]

private theorem cu_create (T : TxView) (n : GoString) :
    (if T.cur.lookup n = none then T.setBkt n ∅ else T) = T.setBkt n ((T.cur.lookup n).getD ∅) := by
  cases h : T.cur.lookup n with
  | none => simp
  | some m => simp only [reduceCtorEq, ↓reduceIte, Option.getD_some]; exact (cu_setBkt_id T n m h).symm

end backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [go_etcd_io.bbolt.Assumptions]

namespace backend

/-- The share of the live read transaction `tx` set aside for the loans of `Put`'s values to the
temporary writer `t`: a fraction `p` of `tx` on hand, and the rest of the half back once `t` is done. -/
private def cuPool [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc) (γ : bbolt.BoltName)
    (T : TxView) (t : Loc) : IProp GF :=
  iprop(∃ p : Qp, bbolt.boltTx tx γ p T ∗
    (bbolt.txDone t -∗ bbolt.boltTx tx γ p T ={⊤}=∗ bbolt.boltTx tx γ (1 : Qp).half T))

private theorem cuPool_new [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc)
    (γ : bbolt.BoltName) (T : TxView) (t : Loc) :
    bbolt.boltTx (GF := GF) tx γ (1 : Qp).half T ⊢ cuPool tx γ T t := by
  iintro H
  unfold cuPool
  iexists (1 : Qp).half
  iframe H
  iintro - H
  imodintro
  iexact H

private theorem cuPool_done [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc)
    (γ : bbolt.BoltName) (T : TxView) (t : Loc) :
    bbolt.txDone (GF := GF) t ∗ cuPool tx γ T t ⊢ |={⊤}=> bbolt.boltTx tx γ (1 : Qp).half T := by
  unfold cuPool
  iintro ⟨#Hd, %p, H, W⟩
  iapply W $$ Hd H

private theorem cuPool_lend [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc)
    (γ γt : bbolt.BoltName) (T : TxView) (t : Loc) (v : GoSlice) (vb : GoString) :
    bbolt.txBytes (GF := GF) tx γ v vb ∗ cuPool tx γ T t ⊢
      ∃ dq : DFrac, v ↦*{dq} vb ∗ ((bbolt.putLoan t γt v dq vb -∗ cuPool tx γ T t) ∧
        (v ↦*{dq} vb -∗ cuPool tx γ T t)) := by
  unfold cuPool
  iintro ⟨#Hb, %p, H, W⟩
  ihave L := bbolt.txBytes_lend (GF := GF) tx γ p T v vb $$ [Hb H]
  · iframe Hb H
  icases L with ⟨%dq, Hs, Hh, Hw⟩
  iexists dq
  iframe Hs
  have hfr := ((bbolt.boltTx_fractional (GF := GF) tx γ T).fractional p.half p.half).2
  rw [Qp.half_add_half] at hfr
  isplit
  · iintro Hloan
    iexists p.half
    iframe Hh
    iintro #Hd Hh2
    imod bbolt.putLoan_done ⊤ t γt v dq vb CoPset.subseteq_top $$ [Hd Hloan] with Hs
    · iframe Hd Hloan
    ihave Hh1 := Hw $$ Hs
    ihave Hfull : bbolt.boltTx tx γ p T $$ [Hh1 Hh2]
    · iapply hfr
      iframe Hh1 Hh2
    iapply W $$ Hd Hfull
  · iintro Hs
    ihave Hh1 := Hw $$ Hs
    iexists p
    iframe W
    iapply hfr
    iframe Hh1 Hh

private theorem cu_tx_split [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc)
    (γ : bbolt.BoltName) (T : TxView) :
    bbolt.boltTx (GF := GF) tx γ 1 T ⊣⊢ bbolt.boltTx tx γ (1 : Qp).half T ∗ bbolt.boltTx tx γ (1 : Qp).half T := by
  have h := (bbolt.boltTx_fractional (GF := GF) tx γ T).fractional (1 : Qp).half (1 : Qp).half
  rwa [Qp.half_add_half] at h

/-- The writer's right given back by its `Commit`, against the whole share it began with: on a
success, with the mapping flag set (the next `Begin(true)` cannot fail). -/
private theorem cu_wr_backM [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc) (γ : bbolt.BoltName)
    (e : GoInterface) :
    ⊢ bbolt.txWr (GF := GF) tx γ 1 -∗
      (∃ q m, bbolt.txWr tx γ q ∗ bbolt.boltWrM γ q false m ∗ ⌜e = GoInterface.nil → q = 1 → m = true⌝) -∗
      ∃ m, bbolt.boltWrM γ 1 false m ∗ ⌜e = GoInterface.nil → m = true⌝ := by
  iintro #Hw ⟨%q, %m, #Hw', Hb, %hm⟩
  ihave %hq := bbolt.txWr_agree tx γ 1 q $$ [Hw Hw']
  · iframe Hw Hw'
  subst hq
  iexists m
  iframe Hb
  ipureintro
  exact fun he => hm he rfl

/-- A writer's right given back by its `rollback`, against the whole share it began with. -/
private theorem cu_wr_back [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc) (γ : bbolt.BoltName) :
    ⊢ bbolt.txWr (GF := GF) tx γ 1 -∗ (∃ q, bbolt.txWr tx γ q ∗ bbolt.boltWr γ q false) -∗ bbolt.boltWr γ 1 false := by
  iintro #Hw ⟨%q, #Hw', Hb⟩
  ihave %hq := bbolt.txWr_agree tx γ 1 q $$ [Hw Hw']
  · iframe Hw Hw'
  subst hq
  iexact Hb

set_option maxRecDepth 100000 in
theorem catchUpDefrag.wp_proof
    (hVerify : backend.verifyBulkCopyConsistency.spec (GF := GF) (hG := hG))
    (hBegin : bbolt.DB.Begin.spec (GF := GF) (hG := hG))
    (hCursor : bbolt.Tx.Cursor.spec (GF := GF) (hG := hG))
    (hFirst : bbolt.Cursor.First.spec (GF := GF) (hG := hG))
    (hNext : bbolt.Cursor.Next.spec (GF := GF) (hG := hG))
    (hBucket : bbolt.Tx.Bucket.spec (GF := GF) (hG := hG))
    (hIsReg : backend.isRegisteredSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hBCursor : bbolt.Bucket.Cursor.spec (GF := GF) (hG := hG))
    (hSeek : bbolt.Cursor.Seek.spec (GF := GF) (hG := hG))
    (hEq : bytes.Equal.spec (GF := GF) (hG := hG))
    (hCommit : bbolt.Tx.Commit.spec (GF := GF) (hG := hG))
    (hPut : bbolt.Bucket.Put.spec (GF := GF) (hG := hG))
    (hCreate : bbolt.Tx.CreateBucketIfNotExists.spec (GF := GF) (hG := hG))
    (hFE : bbolt.Bucket.ForEach.spec (GF := GF) (hG := hG))
    (hRollback : bbolt.Tx.Rollback.spec (GF := GF) (hG := hG)) :
    backend.catchUpDefrag.spec (GF := GF) (hG := hG) := by
  intro _ _ _ odb tmpdb lkm γo γt lks lk limit Dt νt st Pd R Rerr Q hok
  have hRbF := fun tx γ T => hRollback tx γ T false false
  have hRbT := fun tx γ T => hRollback tx γ T true false
  simp only [Bool.false_eq_true, ↓reduceIte] at hRbF hRbT
  wp_start as ⟨%Hvoff, Hlkm, Hlks, %Hlkd, Hit, Hwr, Hcl, Ht, HR, HBeg⟩
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  try wp_auto
  wp_apply hVerify
  · ipureintro; exact Hvoff
  icases Hlks with #Hlks
  icases Hit with #Hit
  wp_apply HBeg $$ [$HR] as %tx %err Hb
  icases Hb with (⟨%Herr, %D, Htx, %HPd, HQm⟩ | ⟨%Herr, HRerr⟩)
  rotate_left
  · -- the live `Begin(false)` failed
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl Herr
      | ok ei => exact ⟨ei, rfl⟩
    try wp_auto
    iapply HΦ
    iframe Hlkm Hcl
    isplitl [HRerr]
    · iright; iexact HRerr
    iright
    isplitr
    · ipureintro; exact Herr
    iexists Dt, νt, st
    iframe Ht Hwr
  subst Herr
  try wp_auto
  ihave Ht : bbolt.boltState γt 1 Dt $$ [Ht]
  · iapply (bbolt.boltState_eq_V γt 1 Dt).2; iexists νt; iexact Ht
  -- the temporary writer, its closer token lent
  have hB1 := hBegin false tmpdb γt true (fun _ => iprop(emp)) 1 st false true
  simp only [↓reduceIte] at hB1
  rw [← bbolt.boltWr_eq_M] at hB1
  wp_apply hB1 $$ [$Hit Hwr Hcl] as %tmptx %err Hb
  · iframe Hwr Hcl
  icases Hb with (⟨%Herr, #Httdb, %D0, Htt, #Htw, Hcl⟩ | ⟨⟨%Herr, %Hnull⟩, -, Hwr, Hcl, -⟩)
  rotate_left
  · -- the first `Begin(true)` failed
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl Herr
      | ok ei => exact ⟨ei, rfl⟩
    try wp_auto
    wp_apply hRbF tx γo (TxView.ro D) $$ [$Htx] as %rerr ⟨-, -, Hlvl⟩
    try wp_auto
    iapply HΦ
    iframe Hlkm Hcl
    isplitl [Hlvl HQm]
    · ileft; iframe Hlvl; iright; iexists D; iexact HQm
    iright
    isplitr
    · ipureintro; exact Herr
    icases (bbolt.boltState_eq_V γt 1 Dt).1 $$ Ht with ⟨%ν, Ht⟩
    iexists Dt, ν, st
    iframe Ht Hwr
  subst Herr
  try wp_auto
  icases persistent_entails_right (bbolt.boltTx_base tmptx γt 1 1 (TxView.wr D0) Dt) $$ [Htt Ht]
    with ⟨%Hb0, Htt, Ht⟩
  · iframe Htt Ht
  have hD0 : D0 = Dt := Hb0 rfl
  subst D0
  icases persistent_entails_right (bbolt.boltTx_names tx γo 1 D) $$ Htx with ⟨%hnames, Htx⟩
  icases (cu_tx_split tx γo (TxView.ro D)).1 $$ Htx with ⟨Htx, Hpl⟩
  ihave Hpool := cuPool_new tx γo (TxView.ro D) tmptx $$ Hpl
  wp_apply hCursor $$ [$Htx] as %c ⟨Htx, Hcur⟩
  wp_apply hFirst $$ [$Htx $Hcur] as %k0 %v0 ⟨Htx, Hcur, #Hat⟩
  ihave HI : (∃ (j p : Nat) (ck cv : GoSlice) (ttx : Loc) (Tt : TxView) (Dc : Data),
      "next" ∷ next_ptr ↦ ck ∗ "tmptx" ∷ tmptx_ptr ↦ ttx ∗
      "Hcur" ∷ bbolt.boltCur tx γo c (TxView.ro D) (rootCurEnts D) (some p) ∗
      "#Hcj" ∷ bbolt.curAt tx γo (rootCurEnts D) j ck cv ∗
      "%Hj" ∷ ⌜j < (rootCurEnts D).length → p = j⌝ ∗
      "Ht" ∷ bbolt.boltState γt 1 Dc ∗ "Htt" ∷ bbolt.boltTx ttx γt 1 Tt ∗ "#Htw" ∷ bbolt.txWr ttx γt 1 ∗
      "%HTt" ∷ ⌜Tt.rw = true ∧ Tt.base = Dc ∧
        cuMix D Dt (((rootCurEnts D).take j).map Prod.fst) Tt.cur⌝ ∗
      "Hpool" ∷ cuPool tx γo (TxView.ro D) ttx ∗ "HQm" ∷ Q D : IProp GF)
      $$ [next tmptx Hcur Hat Ht Htt Hpool HQm]
  · iexists 0, 0, k0, v0, tmptx, TxView.wr Dt, Dt
    iframe
    iframe #
    ipureintro
    refine ⟨fun _ => rfl, rfl, rfl, ?_⟩
    simpa using cuMix_nil D Dt
  iclear Hat
  wp_for HI
  cases he : (rootCurEnts D)[j]? with
  | none =>
    unfold bbolt.curAt
    rw [he]
    icases Hcj with %Hnil
    obtain ⟨rfl, rfl⟩ := Hnil
    simp only [Bool.not_true, ↓reduceIte, _root_.decide_true]
    cleanup_bool_decide
    try wp_auto
    have hj : (rootCurEnts D).length ≤ j := List.getElem?_eq_none_iff.1 he
    obtain ⟨hrw, hbase, hcur⟩ := HTt
    rw [List.take_of_length_le hj] at hcur
    have hcD : Tt.cur = D := cuMix_end D Dt lk Tt.cur hcur (hok D HPd)
    wp_apply (hCommit false ttx γt Tt (fun _ => bbolt.boltState γt 1 Tt.cur) (bbolt.boltState γt 1 Dc))
      $$ [Htt Ht] as %err ⟨#Hdone, Hclosed, Hwb, Hr⟩
    · iframe Htt
      isplitr
      · ipureintro; exact hrw
      iframe Ht
      iintro Ht
      dsimp only [bbolt.ncAUd]
      rw [hbase]
      iapply bbolt.boltState_commit_au γt Dc Tt.cur $$ Ht
    iapply fupd_wp
    imod cuPool_done tx γo (TxView.ro D) ttx $$ [Hdone Hpool] with Hpl
    · iframe Hdone Hpool
    ihave Htx := (cu_tx_split tx γo (TxView.ro D)).2 $$ [Htx Hpl]
    · iframe Htx Hpl
    imodintro
    ihave Hwb := cu_wr_backM ttx γt err $$ Htw Hwb
    icases Hwb with ⟨%m, Hwb, -⟩
    ihave Hwr := bbolt.boltWrM_boltWr γt 1 false m $$ Hwb
    icases Hr with (⟨%He, %ν2, HQ, -⟩ | ⟨%He, Hst⟩)
    · subst He
      try wp_auto
      wp_apply hRbF tx γo (TxView.ro D) $$ [$Htx] as %rerr ⟨-, -, Hlvl⟩
      iapply HΦ
      iframe Hlkm Hcl
      isplitl [Hlvl]
      · ileft; iframe Hlvl; ileft; ipureintro; rfl
      ileft
      isplitr
      · ipureintro; rfl
      icases (bbolt.boltState_eq_V γt 1 Tt.cur).1 $$ HQ with ⟨%ν, HQ⟩
      iexists Tt.cur, ν
      iframe HQ Hwr
      rw [hcD]
      iframe HQm
      ipureintro; exact HPd
    · obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
        cases err with
        | nil => exact absurd rfl He
        | ok ei => exact ⟨ei, rfl⟩
      try wp_auto
      wp_apply hRbT ttx γt Tt $$ [$Hclosed] as %rerr -
      wp_apply hRbF tx γo (TxView.ro D) $$ [$Htx] as %rerr ⟨-, -, Hlvl⟩
      iapply HΦ
      iframe Hlkm Hcl
      isplitl [Hlvl HQm]
      · ileft; iframe Hlvl; iright; iexists D; iexact HQm
      iright
      isplitr
      · ipureintro; exact He
      ihave Hst : bbolt.boltState γt 1 Tt.cur ∨ bbolt.boltState γt 1 Dc $$ [Hst]
      · icases Hst with (⟨%ν2, Hs⟩ | Hs)
        · ileft; iexact Hs
        · iright; iexact Hs
      ihave Hst : ∃ Dx, bbolt.boltState γt 1 Dx $$ [Hst]
      · icases Hst with (Hs | Hs)
        · iexists _; iexact Hs
        · iexists _; iexact Hs
      icases Hst with ⟨%Dx, Hs⟩
      icases (bbolt.boltState_eq_V γt 1 Dx).1 $$ Hs with ⟨%ν, Hs⟩
      iexists Dx, ν, false
      iframe Hs Hwr
  | some e =>
    unfold bbolt.curAt
    rw [he]
    icases Hcj with ⟨%Hnn, #Hek, #Hev⟩
    rw [_root_.decide_eq_false Hnn]
    simp only [Bool.not_false, ↓reduceIte, _root_.decide_true]
    try wp_auto
    have hlt : j < (rootCurEnts D).length := (List.getElem?_eq_some_iff.1 he).1
    obtain ⟨-, md, hmd⟩ := (cu_mem_rootCurEnts D e).1 (List.mem_of_getElem? he)
    have hnin := cu_take_nmem _ j e (cu_rootCurEnts_nodup D) he
    have hB := hBucket tx γo (1 : Qp).half (TxView.ro D) ck e.1 (DFrac.own 1) true
    simp only [↓reduceIte] at hB
    wp_apply hB $$ [$Htx $Hek] as %b ⟨Htx, -, Hb⟩
    · ipureintro; intro h; cases h
    icases Hb with (⟨%Hnone, -⟩ | ⟨⟨%-, %Hbnn⟩, #Hb⟩)
    · exfalso
      rw [Hnone] at hmd; cases hmd
    try wp_auto
    rw [_root_.decide_eq_false Hbnn]
    try wp_auto
    obtain ⟨hrw, hbase, hcur⟩ := HTt
    have hcn : Tt.cur.lookup e.1 = Dt.lookup e.1 := cuMix_out D Dt _ Tt.cur e.1 hcur hnin
    icases bbolt.txBytes_acc tx γo _ _ ck e.1 $$ [Hek Htx] with ⟨%dq, Hck, Hckw⟩
    · iframe Hek Htx
    wp_apply wp_bytes_to_string $$ Hck as Hck
    ihave Htx := Hckw $$ Hck
    wp_apply wp_map_lookup2 $$ Hlkm as Hlkm
    wp_join (Q := fun v => iprop(∃ cc : Bool, ⌜v = #cc⌝ ∗ ⌜cc = true → (lks !! e.1).isSome = true⌝ ∗
        bbolt.boltTx tx γo (1 : Qp).half (TxView.ro D) ∗ next_ptr ↦ ck))
      at (if: _ then _ else #false) with [Htx next] as ⟨%cc, %Hv, %Hcc, Htx, next⟩
    · wp_if_destruct
      · icases bbolt.txBytes_acc tx γo _ _ ck e.1 $$ [Hek Htx] with ⟨%dq, Hck, Hckw⟩
        · iframe Hek Htx
        try wp_auto
        wp_apply hIsReg ck e.1 dq $$ [$Hck] as %ok ⟨Hck, -⟩
        ihave Htx := Hckw $$ Hck
        iexists ok
        iframe Htx next
        ipureintro
        exact ⟨rfl, fun _ => Hif⟩
      · iexists false
        iframe Htx next
        ipureintro
        exact ⟨rfl, fun h => by cases h⟩
    subst Hv
    cases cc
    · -- every entry of the live bucket: `CreateBucketIfNotExists` and `ForEach`
      try wp_auto
      icases bbolt.txBytes_acc tx γo _ _ ck e.1 $$ [Hek Htx] with ⟨%dq, Hck, Hckw⟩
      · iframe Hek Htx
      have hfn : e.1.length ≤ bbolt.maxKeySize := (hnames e.1 md hmd).2
      wp_apply hCreate ttx γt Tt ck e.1 dq $$ [$Htt $Hck] as %tb %cerr ⟨Hck, Hc⟩
      · ipureintro; exact ⟨hrw, hfn⟩
      ihave Htx := Hckw $$ Hck
      by_cases h0 : e.1.length = 0
      · isimp only [h0, ↓reduceIte] at Hc
        icases Hc with ⟨%Hce, Htt⟩
        obtain ⟨ei, rfl⟩ : ∃ ei, cerr = GoInterface.ok ei := by
          cases cerr with
          | nil => exact absurd rfl Hce
          | ok ei => exact ⟨ei, rfl⟩
        try wp_auto
        wp_for_post
        wp_apply hRbF ttx γt Tt $$ [$Htt] as %rerr ⟨-, #Hdone, Hwb⟩
        try isimp only [hrw, ↓reduceIte] at Hwb
        ihave Hwr := cu_wr_back ttx γt $$ Htw Hwb
        iapply fupd_wp
        imod cuPool_done tx γo (TxView.ro D) ttx $$ [Hdone Hpool] with Hpl
        · iframe Hdone Hpool
        ihave Htx := (cu_tx_split tx γo (TxView.ro D)).2 $$ [Htx Hpl]
        · iframe Htx Hpl
        imodintro
        try wp_auto
        wp_apply hRbF tx γo (TxView.ro D) $$ [$Htx] as %rerr2 ⟨-, -, Hlvl⟩
        iapply HΦ
        iframe Hlkm Hcl
        isplitl [Hlvl HQm]
        · ileft; iframe Hlvl; iright; iexists D; iexact HQm
        iright
        isplitr
        · ipureintro; exact Hce
        icases (bbolt.boltState_eq_V γt 1 Dc).1 $$ Ht with ⟨%ν, Ht⟩
        iexists Dc, ν, false
        iframe Ht Hwr
      isimp only [h0, ↓reduceIte, cu_create] at Hc
      icases Hc with ⟨%Hce, #Htb, Htt⟩
      subst Hce
      try wp_auto
      have hsub : ∀ kk v, ((Tt.cur.lookup e.1).getD ∅).lookup kk = some v → md.lookup kk = some v := by
        intro kk v hk
        rw [hcn] at hk
        cases hdt : Dt.lookup e.1 with
        | none => rw [hdt] at hk; cases hk
        | some m =>
          rw [hdt] at hk
          obtain ⟨md', hmd', hsub', -⟩ := (hok D HPd).2 e.1 m hdt
          rw [hmd] at hmd'; cases hmd'
          exact hsub' kk v hk
      icases bbolt.boltTx_fill ttx tb γt (Tt.setBkt e.1 ((Tt.cur.lookup e.1).getD ∅)) e.1 _ hrw
        $$ [Htt Htb] with ⟨%f, Hf, Hfw⟩
      · iframe Htt Htb
      try wp_auto
      ispecialize Hfw $$ %_ %(by decide : ¬ bbolt.float64IsNaN (W64 4606281698874543309)) Hf
      try wp_auto
      wp_apply (hFE tx γo (1 : Qp).half (TxView.ro D) b e.1 md _
        (fun i => iprop(∃ (bk : BktData),
          "tmpb" ∷ tmpb_ptr ↦ tb ∗ "Htt" ∷ bbolt.boltTx ttx γt 1 (Tt.setBkt e.1 bk) ∗
          "%Hbk" ∷ ⌜cuCov md bk (fun _ => False) 0 i⌝ ∗ "Hpool" ∷ cuPool tx γo (TxView.ro D) ttx))
        (fun _ _ => iprop(∃ (bk : BktData), tmpb_ptr ↦ tb ∗ bbolt.boltTx ttx γt 1 (Tt.setBkt e.1 bk) ∗
          cuPool tx γo (TxView.ro D) ttx)))
        $$ [$Htx tmpb Hfw Hpool] as %ferr ⟨Htx, Hr⟩
      · isplitr
        · rw [show (TxView.ro D).gen e.1 = 0 from rfl]; iexact Hb
        isplitr
        · ipureintro; exact hmd
        isplitl
        · iexists ((Tt.cur.lookup e.1).getD ∅)
          iframe
          ipureintro
          exact cuCov_init_gen md _ hsub
        iintro !> %i %k %v
        wp_start as ⟨%Hi, HI2, #Hat2, Htx⟩
        icases HI2 with ⟨%bk, HI2⟩
        iNamed HI2
        obtain ⟨e', he'⟩ : ∃ e', (bktEnts md)[i]? = some e' := ⟨_, List.getElem?_eq_getElem Hi⟩
        unfold bbolt.curAt
        rw [he']
        icases Hat2 with ⟨%Hknn, #Hk, #Hv⟩
        try wp_auto
        icases bbolt.txBytes_acc tx γo _ _ k e'.1 $$ [Hk Htx] with ⟨%dk, Hks, Hkw⟩
        · iframe Hk Htx
        icases cuPool_lend tx γo γt (TxView.ro D) ttx v e'.2 $$ [Hv Hpool] with ⟨%dv, Hvs, Hpw⟩
        · iframe Hv Hpool
        wp_apply (hPut ttx γt (Tt.setBkt e.1 bk) tb e.1 bk k v e'.1 e'.2 dk dv)
          $$ [$Htt $Hks $Hvs] as %perr ⟨Hks, Hpr⟩
        · isplitr
          · rw [show (Tt.setBkt e.1 bk).gen e.1 = Tt.gen e.1 from rfl]; iexact Htb
          ipureintro
          exact ⟨hrw, GMap.lookup_insert _ _ _⟩
        ihave Htx := Hkw $$ Hks
        by_cases hc : (e'.1.length = 0 ∨ bbolt.maxKeySize < e'.1.length ∨
            bbolt.bboltEntryMax < e'.1.length + e'.2.length)
        · isimp only [hc, ↓reduceIte] at Hpr
          icases Hpr with ⟨%Hpe, Hvs, Htt⟩
          icases Hpw with ⟨-, Hpw⟩
          ihave Hpool := Hpw $$ Hvs
          try wp_auto
          iapply HΦ
          iframe Htx
          iright
          isplitr
          · ipureintro; exact Hpe
          iexists bk
          iframe
        · isimp only [hc, ↓reduceIte] at Hpr
          icases Hpr with ⟨%Hpe, Hloan, Htt⟩
          icases Hpw with ⟨Hpw, -⟩
          ihave Hpool := Hpw $$ Hloan
          subst Hpe
          try wp_auto
          iapply HΦ
          iframe Htx
          ileft
          isplitr
          · ipureintro; rfl
          iexists (bk.insert e'.1 e'.2)
          isimp only [cu_setBkt_setBkt] at Htt
          iframe
          ipureintro
          exact cuCov_put md bk _ 0 i e' Hbk he'
      icases Hr with (⟨%Hfe, HI3⟩ | ⟨%i, ⟨%Hfe, -⟩, %bk, tmpb, Htt, Hpool⟩)
      rotate_left
      · -- a `Put` failed
        obtain ⟨ei, rfl⟩ : ∃ ei, ferr = GoInterface.ok ei := by
          cases ferr with
          | nil => exact absurd rfl Hfe
          | ok ei => exact ⟨ei, rfl⟩
        try wp_auto
        wp_for_post
        wp_apply hRbF ttx γt (Tt.setBkt e.1 bk) $$ [$Htt] as %rerr ⟨-, #Hdone, Hwb⟩
        try isimp only [hrw, ↓reduceIte] at Hwb
        ihave Hwr := cu_wr_back ttx γt $$ Htw Hwb
        iapply fupd_wp
        imod cuPool_done tx γo (TxView.ro D) ttx $$ [Hdone Hpool] with Hpl
        · iframe Hdone Hpool
        ihave Htx := (cu_tx_split tx γo (TxView.ro D)).2 $$ [Htx Hpl]
        · iframe Htx Hpl
        imodintro
        try wp_auto
        wp_apply hRbF tx γo (TxView.ro D) $$ [$Htx] as %rerr2 ⟨-, -, Hlvl⟩
        iapply HΦ
        iframe Hlkm Hcl
        isplitl [Hlvl HQm]
        · ileft; iframe Hlvl; iright; iexists D; iexact HQm
        iright
        isplitr
        · ipureintro; exact Hfe
        icases (bbolt.boltState_eq_V γt 1 Dc).1 $$ Ht with ⟨%ν, Ht⟩
        iexists Dc, ν, false
        iframe Ht Hwr
      subst Hfe
      icases HI3 with ⟨%bk, HI3⟩
      iNamed HI3
      have hbk : bk = md := cuCov_end md bk _ 0 _ Hbk (Nat.le_refl _)
        (fun _ _ hp _ => absurd hp (Nat.not_lt_zero _))
      subst bk
      try wp_auto
      wp_for_post
      have hp := Hj hlt
      subst hp
      wp_apply hNext $$ [$Htx $Hcur] as %ck2 %cv2 ⟨Htx, Hcur, #Hat3⟩
      iframe
      iexists p + 1, (if p + 1 < (rootCurEnts D).length then p + 1 else p), ck2, cv2, ttx,
        Tt.setBkt e.1 md, Dc
      iframe
      iframe Htw
      isplitl []
      · iunfold bbolt.curAt at Hat3; iexact Hat3
      ipureintro
      refine ⟨fun h => by simp [h], hrw, hbase, ?_⟩
      rw [cu_take_succ _ p e he]
      exact cuMix_snoc D Dt _ Tt.cur e.1 md hcur hmd
    · -- a recorded safe-range bucket: the entries above its last key
      obtain ⟨sl, hsl⟩ : ∃ sl, lks !! e.1 = some sl := Option.isSome_iff_exists.1 (Hcc rfl)
      ihave #Hlk := BigSepM.bigSepM_lookup (Φ := fun (n : GoString) (s : GoSlice) =>
          iprop(∃ b : GoString, ⌜lk !! n = some b⌝ ∗ s ↦*□ b)) hsl $$ Hlks
      icases Hlk with ⟨%kb, %hkb, #Hkb⟩
      isimp only [hsl, Option.getD_some] at lastKey
      try wp_auto
      obtain ⟨mt, hmt⟩ : ∃ mt, Dt.lookup e.1 = some mt := Option.ne_none_iff_exists'.1 ((hok D HPd).1 e.1 kb hkb)
      obtain ⟨md', hmd', -, hupto⟩ := (hok D HPd).2 e.1 mt hmt
      rw [hmd] at hmd'
      cases hmd'
      have hupto := hupto kb hkb
      icases bbolt.txBytes_acc tx γo _ _ ck e.1 $$ [Hek Htx] with ⟨%dq2, Hck, Hckw⟩
      · iframe Hek Htx
      have hB3 := hBucket ttx γt 1 Tt ck e.1 dq2 false
      simp only [Bool.false_eq_true, ↓reduceIte] at hB3
      wp_apply hB3 $$ [$Htt $Hck] as %tb ⟨Htt, Hck, Htb⟩
      · ipureintro; intro _; trivial
      ihave Htx := Hckw $$ Hck
      icases Htb with (⟨%Hnone2, -⟩ | ⟨⟨%-, %Htbnn⟩, #Htb⟩)
      · exfalso
        rw [hcn, hmt] at Hnone2
        cases Hnone2
      rw [_root_.decide_eq_false Htbnn]
      try wp_auto
      icases bbolt.boltTx_fill ttx tb γt Tt e.1 _ hrw $$ [Htt Htb] with ⟨%f, Hf, Hfw⟩
      · iframe Htt Htb
      try wp_auto
      ispecialize Hfw $$ %_ %(by decide : ¬ bbolt.float64IsNaN (W64 4606281698874543309)) Hf
      try wp_auto
      wp_apply hBCursor tx γo (1 : Qp).half (TxView.ro D) b e.1 md $$ [$Htx] as %bc ⟨Htx, Hbc⟩
      · isplitr
        · rw [show (TxView.ro D).gen e.1 = 0 from rfl]; iexact Hb
        ipureintro; exact hmd
      try wp_auto
      wp_apply hSeek tx bc γo (1 : Qp).half (TxView.ro D) (bktEnts md) none sl kb DFrac.discard
        $$ [$Htx $Hbc $Hkb] as %k0 %v0 ⟨Htx, -, Hbc, #Hat⟩
      have htm : Tt.cur = Tt.cur.insert e.1 mt := by
        rw [GMap.insert_id _ _ _ (by rw [hcn]; exact hmt)]
      ihave HJ : (∃ (i q : Nat) (k v : GoSlice) (ttx2 tb2 : Loc) (cnt : w64) (Tq : TxView) (Dq : Data)
          (bk : BktData),
          "k" ∷ k_ptr ↦ k ∗ "v" ∷ v_ptr ↦ v ∗ "tmptx" ∷ tmptx_ptr ↦ ttx2 ∗ "tmpb" ∷ tmpb_ptr ↦ tb2 ∗
          "count" ∷ count_ptr ↦ cnt ∗
          "Hbc" ∷ bbolt.boltCur tx γo bc (TxView.ro D) (bktEnts md) (some q) ∗
          "#Hci" ∷ bbolt.curAt tx γo (bktEnts md) i k v ∗
          "%Hi" ∷ ⌜(i < (bktEnts md).length → q = i) ∧ seekIdx (bktEnts md) kb ≤ i⌝ ∗
          "Ht" ∷ bbolt.boltState γt 1 Dq ∗ "Htt" ∷ bbolt.boltTx ttx2 γt 1 Tq ∗
          "#Htw2" ∷ bbolt.txWr ttx2 γt 1 ∗ "#Htb2" ∷ bbolt.boltBkt ttx2 γt tb2 e.1 (Tq.gen e.1) ∗
          "%HTq" ∷ ⌜Tq.rw = true ∧ Tq.base = Dq ∧ Tq.cur = Tt.cur.insert e.1 bk ∧
            cuCov md bk (fun kk => ¬ go.GoStringLt kb kk) (seekIdx (bktEnts md) kb) i⌝ ∗
          "Hpool" ∷ cuPool tx γo (TxView.ro D) ttx2 ∗ "HQm" ∷ Q D : IProp GF)
          $$ [k v tmptx tmpb count Hbc Ht Hfw Hpool HQm]
      · iexists seekIdx (bktEnts md) kb, seekIdx (bktEnts md) kb, k0, v0, ttx, tb, W64 0, Tt, Dc, mt
        iframe
        iframe Hat Htw Htb
        ipureintro
        exact ⟨⟨fun _ => rfl, Nat.le_refl _⟩, hrw, hbase, htm, cuCov_init_safe md mt kb _ hupto⟩
      iclear Hat
      wp_for HJ
      cases hei : (bktEnts md)[i]? with
      | none =>
        unfold bbolt.curAt
        rw [hei]
        icases Hci with %Hnil
        obtain ⟨rfl, rfl⟩ := Hnil
        simp only [Bool.not_true, ↓reduceIte, _root_.decide_true]
        cleanup_bool_decide
        try wp_auto
        have hlen : (bktEnts md).length ≤ i := List.getElem?_eq_none_iff.1 hei
        obtain ⟨hrwq, hbq, hcq, hcov⟩ := HTq
        have hbk : bk = md := cuCov_end md bk _ _ i hcov hlen
          (fun p' e' hp' he' => cu_seek_prefix _ kb p' e' hp' he')
        subst bk
        wp_for_post
        have hp := Hj hlt
        subst hp
        wp_apply hNext $$ [$Htx $Hcur] as %ck2 %cv2 ⟨Htx, Hcur, #Hat3⟩
        iframe
        iexists p + 1, (if p + 1 < (rootCurEnts D).length then p + 1 else p), ck2, cv2, ttx2, Tq, Dq
        iframe
        iframe Htw2
        isplitl []
        · iunfold bbolt.curAt at Hat3; iexact Hat3
        ipureintro
        refine ⟨fun h => by simp [h], hrwq, hbq, ?_⟩
        rw [cu_take_succ _ p e he, hcq]
        exact cuMix_snoc D Dt _ Tt.cur e.1 md hcur hmd
      | some e' =>
        unfold bbolt.curAt
        rw [hei]
        icases Hci with ⟨%Hknn, #Hk, #Hv⟩
        rw [_root_.decide_eq_false Hknn]
        simp only [Bool.not_false, ↓reduceIte, _root_.decide_true]
        try wp_auto
        have hlti : i < (bktEnts md).length := (List.getElem?_eq_some_iff.1 hei).1
        obtain ⟨⟨hqi, hsi⟩, hrwq, hbq, hcq, hcov⟩ := And.intro Hi HTq
        have hq := hqi hlti
        subst q
        ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.bytes $$ []
        · iPkgInit
        icases bbolt.txBytes_acc tx γo _ _ k e'.1 $$ [Hk Htx] with ⟨%dk, Hks, Hkw⟩
        · iframe Hk Htx
        wp_apply hEq k sl dk DFrac.discard e'.1 kb $$ [$Hks $Hkb] as ⟨Hks, -⟩
        ihave Htx := Hkw $$ Hks
        by_cases hek : e'.1 = kb
        · -- the recorded last key itself: skipped
          rw [_root_.decide_eq_true hek]
          try wp_auto
          wp_for_post
          wp_apply hNext $$ [$Htx $Hbc] as %k2 %v2 ⟨Htx, Hbc, #Hat3⟩
          iframe
          iexists i + 1, (if i + 1 < (bktEnts md).length then i + 1 else i), k2, v2, ttx2, tb2, cnt, Tq, Dq, bk
          iframe
          iframe Htw2 Htb2
          isplitl []
          · iunfold bbolt.curAt at Hat3; iexact Hat3
          ipureintro
          refine ⟨⟨fun h => by simp [h], by omega⟩, hrwq, hbq, hcq, ?_⟩
          exact cuCov_skip md bk _ _ i e' hcov hei (by rw [hek]; exact go.goStringLt_irrefl kb)
        rw [_root_.decide_eq_false hek]
        try wp_auto
        wp_if_destruct
        · -- more than `limit` entries since the last commit: commit, and begin again
          wp_apply (hCommit false ttx2 γt Tq (fun _ => bbolt.boltState γt 1 Tq.cur) (bbolt.boltState γt 1 Dq))
            $$ [Htt Ht] as %cerr ⟨#Hdone, Hclosed, Hwb, Hr⟩
          · iframe Htt
            isplitr
            · ipureintro; exact hrwq
            iframe Ht
            iintro Ht
            dsimp only [bbolt.ncAUd]
            rw [hbq]
            iapply bbolt.boltState_commit_au γt Dq Tq.cur $$ Ht
          iapply fupd_wp
          imod cuPool_done tx γo (TxView.ro D) ttx2 $$ [Hdone Hpool] with Hpl
          · iframe Hdone Hpool
          ihave Hwb := cu_wr_backM ttx2 γt cerr $$ Htw2 Hwb
          icases Hwb with ⟨%m, Hwb, %Hm⟩
          imodintro
          icases Hr with (⟨%Hce, %ν2, Ht, -⟩ | ⟨%Hce, Hst⟩)
          rotate_left
          · -- the commit failed: `return commitErr`, the closed writer rolled back
            obtain ⟨ei, rfl⟩ : ∃ ei, cerr = GoInterface.ok ei := by
              cases cerr with
              | nil => exact absurd rfl Hce
              | ok ei => exact ⟨ei, rfl⟩
            try wp_auto
            wp_for_post
            try wp_for_post
            wp_apply hRbT ttx2 γt Tq $$ [$Hclosed] as %rerr -
            ihave Htx := (cu_tx_split tx γo (TxView.ro D)).2 $$ [Htx Hpl]
            · iframe Htx Hpl
            try wp_auto
            wp_apply hRbF tx γo (TxView.ro D) $$ [$Htx] as %rerr2 ⟨-, -, Hlvl⟩
            ihave Hwr := bbolt.boltWrM_boltWr γt 1 false m $$ Hwb
            iapply HΦ
            iframe Hlkm Hcl
            isplitl [Hlvl HQm]
            · ileft; iframe Hlvl; iright; iexists D; iexact HQm
            iright
            isplitr
            · ipureintro; exact Hce
            ihave Hst : bbolt.boltState γt 1 Tq.cur ∨ bbolt.boltState γt 1 Dq $$ [Hst]
            · icases Hst with (⟨%ν2, Hs⟩ | Hs)
              · ileft; iexact Hs
              · iright; iexact Hs
            ihave Hst : ∃ Dx, bbolt.boltState γt 1 Dx $$ [Hst]
            · icases Hst with (Hs | Hs)
              · iexists _; iexact Hs
              · iexists _; iexact Hs
            icases Hst with ⟨%Dx, Hs⟩
            icases (bbolt.boltState_eq_V γt 1 Dx).1 $$ Hs with ⟨%ν, Hs⟩
            iexists Dx, ν, false
            iframe Hs Hwr
          subst Hce
          have hm := Hm rfl
          subst hm
          try wp_auto
          have hB2 := hBegin false tmpdb γt true (fun _ => iprop(emp)) 1 false true true
          simp only [↓reduceIte] at hB2
          wp_apply hB2 $$ [$Hit $Hwb $Hcl] as %ntx %berr Hbg
          icases Hbg with (⟨%Hbe, #Hntdb, %D2, Hntt, #Hntw, Hcl⟩ | ⟨⟨%Hbe, %Hnull⟩, -, -, -, %Hf⟩)
          rotate_left
          · exfalso; simp at Hf
          subst Hbe
          try wp_auto
          icases persistent_entails_right (bbolt.boltTx_base ntx γt 1 1 (TxView.wr D2) Tq.cur) $$ [Hntt Ht]
            with ⟨%Hb2, Hntt, Ht⟩
          · iframe Hntt Ht
          have hD2 : D2 = Tq.cur := Hb2 rfl
          icases bbolt.txBytes_acc tx γo _ _ ck e.1 $$ [Hek Htx] with ⟨%dq3, Hck, Hckw⟩
          · iframe Hek Htx
          have hB4 := hBucket ntx γt 1 (TxView.wr D2) ck e.1 dq3 false
          simp only [Bool.false_eq_true, ↓reduceIte] at hB4
          wp_apply hB4 $$ [$Hntt $Hck] as %b2 ⟨Hntt, Hck, Hbk2⟩
          · ipureintro; intro _; trivial
          ihave Htx := Hckw $$ Hck
          icases Hbk2 with (⟨%Hnone2, -⟩ | ⟨⟨%-, %Hb2nn⟩, #Hbk2⟩)
          · exfalso
            have h' : D2.lookup e.1 = none := Hnone2
            rw [hD2, hcq, GMap.lookup_insert] at h'
            cases h'
          try wp_auto
          icases bbolt.boltTx_fill ntx b2 γt (TxView.wr D2) e.1 _ rfl $$ [Hntt Hbk2] with ⟨%f2, Hf2, Hfw2⟩
          · iframe Hntt Hbk2
          try wp_auto
          ispecialize Hfw2 $$ %_ %(by decide : ¬ bbolt.float64IsNaN (W64 4606281698874543309)) Hf2
          try wp_auto
          ihave Hpool := cuPool_new tx γo (TxView.ro D) ntx $$ Hpl
          have hrw2 : (TxView.wr D2).rw = true := rfl
          have hb2 : (TxView.wr D2).base = Tq.cur := hD2
          have hc2 : (TxView.wr D2).cur = Tt.cur.insert e.1 bk := by
            show D2 = _
            rw [hD2, hcq]
          ihave #Htb3 : bbolt.boltBkt ntx γt b2 e.1 ((TxView.wr D2).gen e.1) $$ []
          · rw [show (TxView.wr D2).gen e.1 = 0 from rfl]; iexact Hbk2
          icases bbolt.txBytes_acc tx γo _ _ k e'.1 $$ [Hk Htx] with ⟨%dk2, Hks, Hkw⟩
          · iframe Hk Htx
          icases cuPool_lend tx γo γt (TxView.ro D) ntx v e'.2 $$ [Hv Hpool] with ⟨%dv, Hvs, Hpw⟩
          · iframe Hv Hpool
          wp_apply (hPut ntx γt (TxView.wr D2) b2 e.1 bk k v e'.1 e'.2 dk2 dv) $$ [$Hfw2 $Hks $Hvs] as %perr ⟨Hks, Hpr⟩
          · isplitr
            · iexact Htb3
            ipureintro
            refine ⟨hrw2, ?_⟩
            rw [hc2]; exact GMap.lookup_insert _ _ _
          ihave Htx := Hkw $$ Hks
          by_cases hc : (e'.1.length = 0 ∨ bbolt.maxKeySize < e'.1.length ∨
              bbolt.bboltEntryMax < e'.1.length + e'.2.length)
          · -- the `Put` failed: `return err`
            isimp only [hc, ↓reduceIte] at Hpr
            icases Hpr with ⟨%Hpe, Hvs, Htt⟩
            icases Hpw with ⟨-, Hpw⟩
            ihave Hpool := Hpw $$ Hvs
            obtain ⟨ei, rfl⟩ : ∃ ei, perr = GoInterface.ok ei := by
              cases perr with
              | nil => exact absurd rfl Hpe
              | ok ei => exact ⟨ei, rfl⟩
            try wp_auto
            wp_for_post
            try wp_for_post
            wp_apply hRbF ntx γt (TxView.wr D2) $$ [$Htt] as %rerr ⟨-, #Hdone, Hwb⟩
            try isimp only [hrw2, ↓reduceIte] at Hwb
            ihave Hwr := cu_wr_back ntx γt $$ Hntw Hwb
            iapply fupd_wp
            imod cuPool_done tx γo (TxView.ro D) ntx $$ [Hdone Hpool] with Hpl
            · iframe Hdone Hpool
            ihave Htx := (cu_tx_split tx γo (TxView.ro D)).2 $$ [Htx Hpl]
            · iframe Htx Hpl
            imodintro
            try wp_auto
            wp_apply hRbF tx γo (TxView.ro D) $$ [$Htx] as %rerr2 ⟨-, -, Hlvl⟩
            iapply HΦ
            iframe Hlkm Hcl
            isplitl [Hlvl HQm]
            · ileft; iframe Hlvl; iright; iexists D; iexact HQm
            iright
            isplitr
            · ipureintro; exact Hpe
            icases (bbolt.boltState_eq_V γt 1 (Tq.cur)).1 $$ Ht with ⟨%ν, Ht⟩
            iexists (Tq.cur), ν, false
            iframe Ht Hwr
          · isimp only [hc, ↓reduceIte] at Hpr
            icases Hpr with ⟨%Hpe, Hloan, Htt⟩
            icases Hpw with ⟨Hpw, -⟩
            ihave Hpool := Hpw $$ Hloan
            subst Hpe
            try wp_auto
            wp_for_post
            wp_apply hNext $$ [$Htx $Hbc] as %k2 %v2 ⟨Htx, Hbc, #Hat3⟩
            iframe
            iexists i + 1, (if i + 1 < (bktEnts md).length then i + 1 else i), k2, v2, ntx, b2, W64 0,
              (TxView.wr D2).setBkt e.1 (bk.insert e'.1 e'.2), (Tq.cur), bk.insert e'.1 e'.2
            rw [show ((TxView.wr D2).setBkt e.1 (bk.insert e'.1 e'.2)).gen = (TxView.wr D2).gen from rfl]
            iframe
            iframe Hntw Htb3
            isplitl []
            · iunfold bbolt.curAt at Hat3; iexact Hat3
            ipureintro
            exact ⟨⟨fun h => by simp [h], by omega⟩, hrw2, hb2, cu_put_view _ _ _ _ _ hc2,
              cuCov_put md bk _ _ i e' hcov hei⟩
        · icases bbolt.txBytes_acc tx γo _ _ k e'.1 $$ [Hk Htx] with ⟨%dk2, Hks, Hkw⟩
          · iframe Hk Htx
          icases cuPool_lend tx γo γt (TxView.ro D) ttx2 v e'.2 $$ [Hv Hpool] with ⟨%dv, Hvs, Hpw⟩
          · iframe Hv Hpool
          wp_apply (hPut ttx2 γt (Tq) tb2 e.1 bk k v e'.1 e'.2 dk2 dv) $$ [$Htt $Hks $Hvs] as %perr ⟨Hks, Hpr⟩
          · isplitr
            · iexact Htb2
            ipureintro
            refine ⟨hrwq, ?_⟩
            rw [hcq]; exact GMap.lookup_insert _ _ _
          ihave Htx := Hkw $$ Hks
          by_cases hc : (e'.1.length = 0 ∨ bbolt.maxKeySize < e'.1.length ∨
              bbolt.bboltEntryMax < e'.1.length + e'.2.length)
          · -- the `Put` failed: `return err`
            isimp only [hc, ↓reduceIte] at Hpr
            icases Hpr with ⟨%Hpe, Hvs, Htt⟩
            icases Hpw with ⟨-, Hpw⟩
            ihave Hpool := Hpw $$ Hvs
            obtain ⟨ei, rfl⟩ : ∃ ei, perr = GoInterface.ok ei := by
              cases perr with
              | nil => exact absurd rfl Hpe
              | ok ei => exact ⟨ei, rfl⟩
            try wp_auto
            wp_for_post
            try wp_for_post
            wp_apply hRbF ttx2 γt (Tq) $$ [$Htt] as %rerr ⟨-, #Hdone, Hwb⟩
            try isimp only [hrwq, ↓reduceIte] at Hwb
            ihave Hwr := cu_wr_back ttx2 γt $$ Htw2 Hwb
            iapply fupd_wp
            imod cuPool_done tx γo (TxView.ro D) ttx2 $$ [Hdone Hpool] with Hpl
            · iframe Hdone Hpool
            ihave Htx := (cu_tx_split tx γo (TxView.ro D)).2 $$ [Htx Hpl]
            · iframe Htx Hpl
            imodintro
            try wp_auto
            wp_apply hRbF tx γo (TxView.ro D) $$ [$Htx] as %rerr2 ⟨-, -, Hlvl⟩
            iapply HΦ
            iframe Hlkm Hcl
            isplitl [Hlvl HQm]
            · ileft; iframe Hlvl; iright; iexists D; iexact HQm
            iright
            isplitr
            · ipureintro; exact Hpe
            icases (bbolt.boltState_eq_V γt 1 (Dq)).1 $$ Ht with ⟨%ν, Ht⟩
            iexists (Dq), ν, false
            iframe Ht Hwr
          · isimp only [hc, ↓reduceIte] at Hpr
            icases Hpr with ⟨%Hpe, Hloan, Htt⟩
            icases Hpw with ⟨Hpw, -⟩
            ihave Hpool := Hpw $$ Hloan
            subst Hpe
            try wp_auto
            wp_for_post
            wp_apply hNext $$ [$Htx $Hbc] as %k2 %v2 ⟨Htx, Hbc, #Hat3⟩
            iframe
            iexists i + 1, (if i + 1 < (bktEnts md).length then i + 1 else i), k2, v2, ttx2, tb2, (cnt + W64 1),
              (Tq).setBkt e.1 (bk.insert e'.1 e'.2), (Dq), bk.insert e'.1 e'.2
            rw [show ((Tq).setBkt e.1 (bk.insert e'.1 e'.2)).gen = (Tq).gen from rfl]
            iframe
            iframe Htw2 Htb2
            isplitl []
            · iunfold bbolt.curAt at Hat3; iexact Hat3
            ipureintro
            exact ⟨⟨fun h => by simp [h], by omega⟩, hrwq, hbq, cu_put_view _ _ _ _ _ hcq,
              cuCov_put md bk _ _ i e' hcov hei⟩

end backend

end proof

end EtcdGrove
end Perennial
