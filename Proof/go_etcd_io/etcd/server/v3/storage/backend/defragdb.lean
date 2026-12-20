/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/defragdb.lean` (landing 2a, `notes/defrag-proof/plan.md`).
Lean-first (no Rocq counterpart).

The bulk copy's proof (`defragdbAndTrackLastKeys.lean`) without the registry and the last keys: the live read
transaction `tx` split in halves (the root cursor, `Tx.Bucket` and `ForEach` on one; the other the pool `ddPool`
the values `Put` keeps are lent from, given back at each commit of the temporary writer), the temporary writer at
its whole right. The root cursor walks `rootCurEnts D`; the outer invariant: the writer's contents are exactly
`D`'s buckets of the names done (`ddOk`), so the next name is fresh and `CreateBucketIfNotExists` creates it
empty; a bucket's copy as the bulk copy's (`ddCov`). Every `limit` entries the writer commits and `Begin(true)`
reopens it, which then cannot fail. `CreateBucketIfNotExists` cannot fail (bbolt's `boltTx_names` of the live
transaction); a `Put` error (a key over `MaxKeySize`) gives the pool back through the rollback-only writer
(`boltTx_rb`, `putLoan_rb`), so the deferred `tx.Rollback()` gets the live transaction whole and the deferred
`tmptx.Rollback()` takes `Rollback.spec`'s `rb` arm (2026-12-18). At the end every name of `D` is done, so the
writer's contents are `D`, and the final `Commit` gives them committed.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.defragdb
public import Spec.go_etcd_io.bbolt.DB__Begin
public import Spec.go_etcd_io.bbolt.Tx__Cursor
public import Spec.go_etcd_io.bbolt.Tx__Bucket
public import Spec.go_etcd_io.bbolt.Tx__CreateBucketIfNotExists
public import Spec.go_etcd_io.bbolt.Tx__Commit
public import Spec.go_etcd_io.bbolt.Tx__Rollback
public import Spec.go_etcd_io.bbolt.Cursor__First
public import Spec.go_etcd_io.bbolt.Cursor__Next
public import Spec.go_etcd_io.bbolt.Bucket__ForEach
public import Spec.go_etcd_io.bbolt.Bucket__Put

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs go_etcd_io.etcd.server.v3.storage.backend
open bbolt (Data BktData BoltEnt bktEnts rootCurEnts TxView)

namespace backend

/-! ### Pure lemmas (the bulk copy's, `defragdbAndTrackLastKeys.lean`) -/

private theorem dd_mem_bktEnts (m : BktData) (e : BoltEnt) : e ∈ bktEnts m ↔ m.lookup e.1 = some e.2 := by
  unfold bktEnts
  rw [(List.mergeSort_perm _ _).mem_iff]
  obtain ⟨k, v⟩ := e
  exact GMap.mem_toList _ _ _

private theorem dd_bktEnts_get (m : BktData) (i : Nat) (e : BoltEnt) (h : (bktEnts m)[i]? = some e) :
    m.lookup e.1 = some e.2 :=
  (dd_mem_bktEnts m e).1 (List.mem_of_getElem? h)

private theorem dd_mem_rootCurEnts (D : Data) (e : BoltEnt) :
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

private theorem dd_rootCurEnts_nodup (D : Data) : ((rootCurEnts D).map Prod.fst).Nodup := by
  unfold rootCurEnts
  rw [((List.mergeSort_perm _ _).map Prod.fst).nodup_iff, List.map_map]
  exact GMap.toList_keys_nodup D

private theorem dd_take_nmem (l : List BoltEnt) (j : Nat) (e : BoltEnt) (hnd : (l.map Prod.fst).Nodup)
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

private theorem dd_take_succ (l : List BoltEnt) (j : Nat) (e : BoltEnt) (he : l[j]? = some e) :
    (l.take (j + 1)).map Prod.fst = (l.take j).map Prod.fst ++ [e.1] := by
  rw [List.take_add_one, he]
  simp

/-- A bucket's copy `bk` of the live bucket `md` after the `i`-th entry: its entries are `md`'s and every
entry visited is present (the catch-up's `cuCov` with nothing below a recorded key). -/
private def ddCov (md bk : BktData) (i : Nat) : Prop :=
  (∀ kk v, bk.lookup kk = some v → md.lookup kk = some v) ∧
  (∀ p e, p < i → (bktEnts md)[p]? = some e → bk.lookup e.1 ≠ none)

private theorem ddCov_put (md bk : BktData) (i : Nat) (e : BoltEnt)
    (h : ddCov md bk i) (he : (bktEnts md)[i]? = some e) :
    ddCov md (bk.insert e.1 e.2) (i + 1) := by
  have hme := dd_bktEnts_get md i e he
  obtain ⟨h1, h3⟩ := h
  refine ⟨?_, ?_⟩
  · intro kk v hk
    change (if e.1 = kk then some e.2 else bk.lookup kk) = some v at hk
    by_cases hx : e.1 = kk
    · rw [ite_eq_left hx] at hk; subst hx; cases hk; exact hme
    · rw [ite_eq_right hx] at hk; exact h1 kk v hk
  · intro p e' hp he'
    change (if e.1 = e'.1 then some e.2 else bk.lookup e'.1) ≠ none
    by_cases hx : e.1 = e'.1
    · rw [ite_eq_left hx]; simp
    · rw [ite_eq_right hx]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | hp
      · exact h3 p e' hp he'
      · subst hp; rw [he] at he'; cases he'; exact absurd rfl hx

private theorem ddCov_end (md bk : BktData) (i : Nat) (h : ddCov md bk i)
    (hi : (bktEnts md).length ≤ i) : bk = md := by
  obtain ⟨h1, h3⟩ := h
  apply GMap.ext
  intro kk
  cases hm : md.lookup kk with
  | none =>
    cases hb : bk.lookup kk with
    | none => rfl
    | some v => rw [h1 kk v hb] at hm; cases hm
  | some v =>
    have hmem : (kk, v) ∈ bktEnts md := (dd_mem_bktEnts md (kk, v)).2 hm
    obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem hmem
    have hp' : (bktEnts md)[p]? = some (kk, v) := by rw [List.getElem?_eq_getElem hp, hpe]
    have hne : bk.lookup kk ≠ none := h3 p (kk, v) (Nat.lt_of_lt_of_le hp hi) hp'
    cases hb : bk.lookup kk with
    | none => exact absurd hb hne
    | some w => rw [h1 kk w hb] at hm; exact hm

private theorem dd_setBkt_setBkt (T : TxView) (n : GoString) (a b : BktData) :
    (T.setBkt n a).setBkt n b = T.setBkt n b := by
  cases T
  simp only [TxView.setBkt, GMap.insert_insert]

private theorem dd_setBkt_id (T : TxView) (n : GoString) (m : BktData) (h : T.cur.lookup n = some m) :
    T.setBkt n m = T := by
  cases T
  simp only [TxView.setBkt] at h ⊢
  rw [GMap.insert_id _ _ _ h]

private theorem dd_put_view (T : TxView) (C : Data) (n : GoString) (bk bk' : BktData)
    (h : T.cur = C.insert n bk) : (T.setBkt n bk').cur = C.insert n bk' := by
  show T.cur.insert n bk' = _
  rw [h, GMap.insert_insert]

private theorem dd_create (T : TxView) (n : GoString) :
    (if T.cur.lookup n = none then T.setBkt n ∅ else T) = T.setBkt n ((T.cur.lookup n).getD ∅) := by
  cases h : T.cur.lookup n with
  | none => simp
  | some m => simp only [reduceCtorEq, ↓reduceIte, Option.getD_some]; exact (dd_setBkt_id T n m h).symm

/-- The writer's data `C` after the buckets named `ks`: exactly `D`'s buckets of those names. -/
private def ddOk (D C : Data) (ks : List GoString) : Prop :=
  (∀ n, n ∈ ks → C.lookup n = D.lookup n) ∧ (∀ n, n ∉ ks → C.lookup n = none)

private theorem ddOk_nil (D : Data) : ddOk D ∅ [] :=
  ⟨fun _ h => by simp at h, fun _ _ => by simp⟩

/-- One more bucket, copied whole. -/
private theorem ddOk_snoc (D C : Data) (ks : List GoString) (n : GoString) (md : BktData)
    (h : ddOk D C ks) (hmd : D.lookup n = some md) : ddOk D (C.insert n md) (ks ++ [n]) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · change (if n = x then some md else C.lookup x) = D.lookup x
    by_cases hnx : n = x
    · rw [ite_eq_left hnx]; subst hnx; exact hmd.symm
    · rw [ite_eq_right hnx]
      rcases List.mem_append.1 hx with hx | hx
      · exact h1 x hx
      · exact absurd (List.mem_singleton.1 hx).symm hnx
  · change (if n = x then some md else C.lookup x) = none
    have hnx : ¬ n = x := fun e => hx (List.mem_append_right _ (by rw [e]; exact List.mem_singleton_self _))
    rw [ite_eq_right hnx]
    exact h2 x (fun hm => hx (List.mem_append_left _ hm))

/-- Every name of `D` done: the writer's data is `D`. -/
private theorem ddOk_end (D C : Data) (h : ddOk D C ((rootCurEnts D).map Prod.fst)) : C = D := by
  obtain ⟨h1, h2⟩ := h
  apply GMap.ext
  intro n
  by_cases hn : n ∈ (rootCurEnts D).map Prod.fst
  · exact h1 n hn
  · rw [h2 n hn]
    cases hd : D.lookup n with
    | none => rfl
    | some m =>
      exfalso; apply hn
      exact List.mem_map.2 ⟨(n, []), (dd_mem_rootCurEnts D (n, [])).2 ⟨rfl, m, hd⟩, rfl⟩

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
temporary writer `t` of `γt` (the catch-up's `cuPool`), given back once `t` is done, or (2026-12-18,
a `Put` error) once `t` is rollback-only (`boltTxRb`, its loans back by `putLoan_rb`). -/
private def ddPool [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc) (γ : bbolt.BoltName)
    (T : TxView) (t : Loc) (γt : bbolt.BoltName) : IProp GF :=
  iprop(∃ p : Qp, bbolt.boltTx tx γ p T ∗
    ((bbolt.txDone t -∗ bbolt.boltTx tx γ p T ={⊤}=∗ bbolt.boltTx tx γ (1 : Qp).half T) ∧
     (∀ Tw : TxView, bbolt.boltTxRb t γt Tw -∗ bbolt.boltTx tx γ p T -∗
       bbolt.boltTx tx γ (1 : Qp).half T ∗ bbolt.boltTxRb t γt Tw)))

private theorem ddPool_new [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc)
    (γ : bbolt.BoltName) (T : TxView) (t : Loc) (γt : bbolt.BoltName) :
    bbolt.boltTx (GF := GF) tx γ (1 : Qp).half T ⊢ ddPool tx γ T t γt := by
  iintro H
  unfold ddPool
  iexists (1 : Qp).half
  iframe H
  isplit
  · iintro - H
    imodintro
    iexact H
  · iintro %Tw Hrb H
    iframe H Hrb

private theorem ddPool_done [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc)
    (γ : bbolt.BoltName) (T : TxView) (t : Loc) (γt : bbolt.BoltName) :
    bbolt.txDone (GF := GF) t ∗ ddPool tx γ T t γt ⊢ |={⊤}=> bbolt.boltTx tx γ (1 : Qp).half T := by
  unfold ddPool
  iintro ⟨#Hd, %p, H, W⟩
  icases W with ⟨W, -⟩
  iapply W $$ Hd H

/-- The pool given back by a rollback-only writer (2026-12-18: a `Put` error). -/
private theorem ddPool_rb [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc)
    (γ : bbolt.BoltName) (T : TxView) (t : Loc) (γt : bbolt.BoltName) (Tw : TxView) :
    bbolt.boltTxRb (GF := GF) t γt Tw ∗ ddPool tx γ T t γt ⊢
      bbolt.boltTx tx γ (1 : Qp).half T ∗ bbolt.boltTxRb t γt Tw := by
  unfold ddPool
  iintro ⟨Hrb, %p, H, W⟩
  icases W with ⟨-, W⟩
  ispecialize W $$ %Tw
  iapply W $$ Hrb H

private theorem ddPool_lend [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc)
    (γ γt : bbolt.BoltName) (T : TxView) (t : Loc) (v : GoSlice) (vb : GoString) :
    bbolt.txBytes (GF := GF) tx γ v vb ∗ ddPool tx γ T t γt ⊢
      ∃ dq : DFrac, v ↦*{dq} vb ∗ ((bbolt.putLoan t γt v dq vb -∗ ddPool tx γ T t γt) ∧
        (v ↦*{dq} vb -∗ ddPool tx γ T t γt)) := by
  unfold ddPool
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
    isplit
    · icases W with ⟨W, -⟩
      iintro #Hd Hh2
      imod bbolt.putLoan_done ⊤ t γt v dq vb CoPset.subseteq_top $$ [Hd Hloan] with Hs
      · iframe Hd Hloan
      ihave Hh1 := Hw $$ Hs
      ihave Hfull : bbolt.boltTx tx γ p T $$ [Hh1 Hh2]
      · iapply hfr
        iframe Hh1 Hh2
      iapply W $$ Hd Hfull
    · icases W with ⟨-, W⟩
      iintro %Tw Hrb Hh2
      ihave Hx := bbolt.putLoan_rb t γt Tw v dq vb $$ [Hrb Hloan]
      · iframe Hrb Hloan
      icases Hx with ⟨Hs, Hrb⟩
      ihave Hh1 := Hw $$ Hs
      ihave Hfull : bbolt.boltTx tx γ p T $$ [Hh1 Hh2]
      · iapply hfr
        iframe Hh1 Hh2
      ispecialize W $$ %Tw
      iapply W $$ Hrb Hfull
  · iintro Hs
    ihave Hh1 := Hw $$ Hs
    iexists p
    iframe W
    iapply hfr
    iframe Hh1 Hh

private theorem dd_tx_split [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc)
    (γ : bbolt.BoltName) (T : TxView) :
    bbolt.boltTx (GF := GF) tx γ 1 T ⊣⊢ bbolt.boltTx tx γ (1 : Qp).half T ∗ bbolt.boltTx tx γ (1 : Qp).half T := by
  have h := (bbolt.boltTx_fractional (GF := GF) tx γ T).fractional (1 : Qp).half (1 : Qp).half
  rwa [Qp.half_add_half] at h

private theorem dd_wr_backM [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc) (γ : bbolt.BoltName)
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

private theorem dd_wr_back [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc) (γ : bbolt.BoltName) :
    ⊢ bbolt.txWr (GF := GF) tx γ 1 -∗ (∃ q, bbolt.txWr tx γ q ∗ bbolt.boltWr γ q false) -∗ bbolt.boltWr γ 1 false := by
  iintro #Hw ⟨%q, #Hw', Hb⟩
  ihave %hq := bbolt.txWr_agree tx γ 1 q $$ [Hw Hw']
  · iframe Hw Hw'
  subst hq
  iexact Hb

set_option maxRecDepth 100000 in
theorem defragdb.wp_proof
    (hBegin : bbolt.DB.Begin_storage.spec (GF := GF) (hG := hG))
    (hCursor : bbolt.Tx.Cursor.spec (GF := GF) (hG := hG))
    (hFirst : bbolt.Cursor.First.spec (GF := GF) (hG := hG))
    (hNext : bbolt.Cursor.Next.spec (GF := GF) (hG := hG))
    (hBucket : bbolt.Tx.Bucket.spec (GF := GF) (hG := hG))
    (hCreate : bbolt.Tx.CreateBucketIfNotExists.spec (GF := GF) (hG := hG))
    (hFE : bbolt.Bucket.ForEach.spec (GF := GF) (hG := hG))
    (hPut : bbolt.Bucket.Put_storage.spec (GF := GF) (hG := hG))
    (hCommit : bbolt.Tx.Commit_storage.spec (GF := GF) (hG := hG))
    (hRollback : bbolt.Tx.Rollback.spec (GF := GF) (hG := hG)) :
    backend.defragdb.spec (GF := GF) (hG := hG) := by
  intro _ _ _ odb tmpdb γo γt limit νt st Pd R Rerr Q
  have hRbF := fun tx γ T => hRollback tx γ T false false
  have hRbT := fun tx γ T => hRollback tx γ T true false
  have hRbR := fun tx γ T => hRollback tx γ T false true
  simp only [Bool.false_eq_true, ↓reduceIte] at hRbF hRbT hRbR
  wp_start as ⟨Hit, Hwr, Hcl, Ht, HR, HBeg⟩
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  try wp_auto
  icases Hit with #Hit
  ihave Ht : bbolt.boltState γt 1 ∅ $$ [Ht]
  · iapply (bbolt.boltState_eq_V γt 1 ∅).2; iexists νt; iexact Ht
  -- the temporary writer, its closer token lent
  have hB1 := hBegin false tmpdb γt true (fun _ => iprop(emp)) 1 st false true
  simp only [↓reduceIte] at hB1
  rw [← bbolt.boltWr_eq_M] at hB1
  wp_apply hB1 $$ [$Hit Hwr Hcl] as %tmptx %err Hb
  · iframe Hwr Hcl
  icases Hb with (⟨%Herr, #Httdb, %D0, Htt, #Htw, Hcl⟩ | ⟨⟨%Herr, %Hnull⟩, #Hfmt, Hwr, Hcl, -⟩)
  rotate_left
  · -- the first `Begin(true)` failed: returned before the defers
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl Herr
      | ok ei => exact ⟨ei, rfl⟩
    try wp_auto
    iapply HΦ
    iframe Hcl
    isplitl [HR]
    · iright; iright; iexact HR
    iright
    isplitr
    · ipureintro; exact Herr
    iframe Hfmt
    icases (bbolt.boltState_eq_V γt 1 ∅).1 $$ Ht with ⟨%ν, Ht⟩
    iexists ∅, ν, st
    iframe Ht Hwr
  subst Herr
  try wp_auto
  icases persistent_entails_right (bbolt.boltTx_nonnull tmptx γt 1 (TxView.wr D0)) $$ Htt with ⟨%Httnn, Htt⟩
  icases persistent_entails_right (bbolt.boltTx_base tmptx γt 1 1 (TxView.wr D0) ∅) $$ [Htt Ht]
    with ⟨%Hb0, Htt, Ht⟩
  · iframe Htt Ht
  have hD0 : D0 = ∅ := Hb0 rfl
  subst D0
  wp_apply HBeg $$ [$HR] as %tx %err Hb
  icases Hb with (⟨%Herr, %D, Htx, %HPd, HQm⟩ | ⟨%Herr, #Hfmt, HRerr⟩)
  rotate_left
  · -- the live `Begin(false)` failed: the deferred rollback of the live writer
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl Herr
      | ok ei => exact ⟨ei, rfl⟩
    try wp_auto
    wp_apply hRbF tmptx γt (TxView.wr ∅) $$ [$Htt] as %rerr ⟨-, -, Hwb⟩
    ihave Hwr := dd_wr_back tmptx γt $$ Htw Hwb
    try wp_auto
    iapply HΦ
    iframe Hcl
    isplitl [HRerr]
    · iright; ileft; iexact HRerr
    iright
    isplitr
    · ipureintro; exact Herr
    iframe Hfmt
    icases (bbolt.boltState_eq_V γt 1 ∅).1 $$ Ht with ⟨%ν, Ht⟩
    iexists ∅, ν, false
    iframe Ht Hwr
  subst Herr
  try wp_auto
  icases persistent_entails_right (bbolt.boltTx_names tx γo 1 D) $$ Htx with ⟨%hnames, Htx⟩
  icases (dd_tx_split tx γo (TxView.ro D)).1 $$ Htx with ⟨Htx, Hpl⟩
  ihave Hpool := ddPool_new tx γo (TxView.ro D) tmptx γt $$ Hpl
  wp_apply hCursor $$ [$Htx] as %c ⟨Htx, Hcur⟩
  try wp_auto
  wp_apply hFirst $$ [$Htx $Hcur] as %k0 %v0 ⟨Htx, Hcur, #Hat⟩
  try wp_auto
  ihave HI : (∃ (j p : Nat) (np : Loc) (ck cv : GoSlice) (ttx : Loc) (cnt : w64) (Tt : TxView)
      (Dc : Data),
      "Hitn" ∷ «$iter_next_ptr» ↦ np ∗ "next" ∷ np ↦ ck ∗
      "tmptx" ∷ tmptx_ptr ↦ ttx ∗ "count" ∷ count_ptr ↦ cnt ∗
      "Hcur" ∷ bbolt.boltCur tx γo c (TxView.ro D) (rootCurEnts D) (some p) ∗
      "#Hcj" ∷ bbolt.curAt tx γo (rootCurEnts D) j ck cv ∗
      "%Hj" ∷ ⌜j < (rootCurEnts D).length → p = j⌝ ∗
      "Ht" ∷ bbolt.boltState γt 1 Dc ∗ "Htt" ∷ bbolt.boltTx ttx γt 1 Tt ∗ "#Htw" ∷ bbolt.txWr ttx γt 1 ∗
      "%HTt" ∷ ⌜Tt.rw = true ∧ Tt.base = Dc ∧ ttx ≠ Loc.null ∧
        ddOk D Tt.cur (((rootCurEnts D).take j).map Prod.fst)⌝ ∗
      "Hpool" ∷ ddPool tx γo (TxView.ro D) ttx γt ∗ "HQm" ∷ Q D : IProp GF)
      $$ [«$iter_next» next tmptx count Hcur Hat Ht Htt Hpool HQm]
  · iexists 0, 0, next_ptr, k0, v0, tmptx, W64 0, TxView.wr ∅, ∅
    iframe
    iframe #
    ipureintro
    refine ⟨fun _ => rfl, rfl, rfl, Httnn, ?_⟩
    simp only [List.take_zero, List.map_nil]
    exact ddOk_nil D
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
    obtain ⟨hrw, hbase, httnn, hok⟩ := HTt
    have hlen : (rootCurEnts D).length ≤ j := List.getElem?_eq_none_iff.1 he
    rw [List.take_of_length_le hlen] at hok
    have hcurD : Tt.cur = D := ddOk_end D Tt.cur hok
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
    imod ddPool_done tx γo (TxView.ro D) ttx γt $$ [Hdone Hpool] with Hpl
    · iframe Hdone Hpool
    ihave Htx := (dd_tx_split tx γo (TxView.ro D)).2 $$ [Htx Hpl]
    · iframe Htx Hpl
    imodintro
    ihave Hwb := dd_wr_backM ttx γt err $$ Htw Hwb
    icases Hwb with ⟨%m, Hwb, -⟩
    ihave Hwr := bbolt.boltWrM_boltWr γt 1 false m $$ Hwb
    icases Hr with (⟨%He, %ν2, HQ, -⟩ | ⟨%He, #Hfmt, Hst⟩)
    · subst He
      try wp_auto
      wp_apply hRbF tx γo (TxView.ro D) $$ [$Htx] as %rerr ⟨-, -, Hlvl⟩
      try wp_auto
      iapply HΦ
      iframe Hcl
      isplitl [Hlvl]
      · ileft; iframe Hlvl; ileft; ipureintro; rfl
      ileft
      isplitr
      · ipureintro; rfl
      icases (bbolt.boltState_eq_V γt 1 Tt.cur).1 $$ HQ with ⟨%ν, HQ⟩
      rw [hcurD]
      iexists D, ν
      iframe HQ Hwr HQm
      ipureintro
      exact HPd
    · obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
        cases err with
        | nil => exact absurd rfl He
        | ok ei => exact ⟨ei, rfl⟩
      try wp_auto
      wp_apply hRbF tx γo (TxView.ro D) $$ [$Htx] as %rerr ⟨-, -, Hlvl⟩
      try wp_auto
      try rw [_root_.decide_eq_false httnn]
      try wp_auto
      wp_apply hRbT ttx γt Tt $$ [$Hclosed] as %rerr2 -
      try wp_auto
      iapply HΦ
      iframe Hcl
      isplitl [Hlvl HQm]
      · ileft; iframe Hlvl; iright; iexists D; iexact HQm
      iright
      isplitr
      · ipureintro; exact He
      iframe Hfmt
      ihave Hst : ∃ Dx, bbolt.boltState γt 1 Dx $$ [Hst]
      · icases Hst with (⟨%ν2, Hs⟩ | Hs)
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
    obtain ⟨-, md, hmd⟩ := (dd_mem_rootCurEnts D e).1 (List.mem_of_getElem? he)
    have hnin := dd_take_nmem _ j e (dd_rootCurEnts_nodup D) he
    obtain ⟨hrw, hbase, httnn, hok⟩ := HTt
    have hp := Hj hlt
    subst hp
    obtain ⟨h0', hfn⟩ := hnames e.1 md hmd
    have h0 : e.1.length ≠ 0 := by omega
    have hfresh : Tt.cur.lookup e.1 = none := hok.2 e.1 hnin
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
    icases bbolt.txBytes_acc tx γo _ _ ck e.1 $$ [Hek Htx] with ⟨%dq, Hck, Hckw⟩
    · iframe Hek Htx
    wp_apply hCreate ttx γt Tt ck e.1 dq $$ [$Htt $Hck] as %tb %cerr ⟨Hck, Hc⟩
    · ipureintro; exact ⟨hrw, hfn⟩
    ihave Htx := Hckw $$ Hck
    isimp only [h0, ↓reduceIte, dd_create] at Hc
    icases Hc with ⟨%Hce, #Htb, Htt⟩
    subst Hce
    try wp_auto
    have hsub : ddCov md ((Tt.cur.lookup e.1).getD ∅) 0 := by
      rw [hfresh, Option.getD_none]
      exact ⟨fun _ _ h => by simp at h, fun _ _ hp _ => absurd hp (Nat.not_lt_zero _)⟩
    icases bbolt.boltTx_fill ttx tb γt (Tt.setBkt e.1 ((Tt.cur.lookup e.1).getD ∅)) e.1 _ hrw
      $$ [Htt Htb] with ⟨%f, Hf, Hfw⟩
    · iframe Htt Htb
    try wp_auto
    ispecialize Hfw $$ %_ %(by decide : ¬ bbolt.float64IsNaN (W64 4606281698874543309)) Hf
    try wp_auto
    have hTb : (Tt.setBkt e.1 ((Tt.cur.lookup e.1).getD ∅)).gen = Tt.gen := rfl
    wp_apply (hFE tx γo (1 : Qp).half (TxView.ro D) b e.1 md _
      (fun i => iprop(∃ (ttx1 tb1 : Loc) (cnt1 : w64) (Tq : TxView) (Dq : Data) (bk : BktData),
        "tmptx" ∷ tmptx_ptr ↦ ttx1 ∗ "tmpb" ∷ tmpb_ptr ↦ tb1 ∗ "count" ∷ count_ptr ↦ cnt1 ∗
        "next" ∷ np ↦ ck ∗ "limit" ∷ limit_ptr ↦ limit ∗
        "tmpdb" ∷ tmpdb_ptr ↦ tmpdb ∗ "Hcl" ∷ bbolt.boltCloser γt ∗
        "Ht" ∷ bbolt.boltState γt 1 Dq ∗ "Htt" ∷ bbolt.boltTx ttx1 γt 1 Tq ∗ "#Htw" ∷ bbolt.txWr ttx1 γt 1 ∗
        "#Htb" ∷ bbolt.boltBkt ttx1 γt tb1 e.1 (Tq.gen e.1) ∗
        "%HTq" ∷ ⌜Tq.rw = true ∧ Tq.base = Dq ∧ ttx1 ≠ Loc.null ∧ Tq.cur = Tt.cur.insert e.1 bk ∧
          ddCov md bk i⌝ ∗
        "Hpool" ∷ ddPool tx γo (TxView.ro D) ttx1 γt))
      (fun _ err => iprop(storageErr err ∗ ∃ (ttx1 : Loc), tmptx_ptr ↦ ttx1 ∗ ⌜ttx1 ≠ Loc.null⌝ ∗
        ((bbolt.txClosed ttx1 ∗ bbolt.boltWr γt 1 false) ∨
         (∃ Tw : TxView, bbolt.boltTxRb ttx1 γt Tw ∗ bbolt.txWr ttx1 γt 1)) ∗
        (∃ Dx, bbolt.boltState γt 1 Dx) ∗ bbolt.boltCloser γt ∗
        bbolt.boltTx tx γo (1 : Qp).half (TxView.ro D))))
      $$ [$Htx tmptx tmpb count next limit tmpdb Hcl Ht Hfw Hpool] as %ferr ⟨Htx, Hr⟩
    · isplitr
      · rw [show (TxView.ro D).gen e.1 = 0 from rfl]; iexact Hb
      isplitr
      · ipureintro; exact hmd
      isplitl
      · iexists ttx, tb, cnt, Tt.setBkt e.1 ((Tt.cur.lookup e.1).getD ∅), Dc, ((Tt.cur.lookup e.1).getD ∅)
        rw [hTb]
        iframe
        iframe Htw Htb
        ipureintro
        exact ⟨hrw, hbase, httnn, rfl, hsub⟩
      iintro !> %i %k %v
      wp_start as ⟨%Hi, HI2, #Hat2, Htx⟩
      icases HI2 with ⟨%ttx1, %tb1, %cnt1, %Tq, %Dq, %bk, HI2⟩
      iNamed HI2
      obtain ⟨e', he'⟩ : ∃ e', (bktEnts md)[i]? = some e' := ⟨_, List.getElem?_eq_getElem Hi⟩
      have hme' := dd_bktEnts_get md i e' he'
      unfold bbolt.curAt
      rw [he']
      icases Hat2 with ⟨%Hknn, #Hk, #Hv⟩
      obtain ⟨hrw1, hbase1, htnn1, hcur1, hcov⟩ := HTq
      try wp_auto
      wp_if_destruct
      · -- more than `limit` entries since the last commit: commit, and begin again
        wp_apply (hCommit false ttx1 γt Tq (fun _ => bbolt.boltState γt 1 Tq.cur) (bbolt.boltState γt 1 Dq))
          $$ [Htt Ht] as %cerr ⟨#Hdone, Hclosed, Hwb, Hr⟩
        · iframe Htt
          isplitr
          · ipureintro; exact hrw1
          iframe Ht
          iintro Ht
          dsimp only [bbolt.ncAUd]
          rw [hbase1]
          iapply bbolt.boltState_commit_au γt Dq Tq.cur $$ Ht
        iapply fupd_wp
        imod ddPool_done tx γo (TxView.ro D) ttx1 γt $$ [Hdone Hpool] with Hpl
        · iframe Hdone Hpool
        ihave Hwb := dd_wr_backM ttx1 γt cerr $$ Htw Hwb
        icases Hwb with ⟨%m, Hwb, %Hm⟩
        imodintro
        icases Hr with (⟨%Hce, %ν2, Ht, -⟩ | ⟨%Hce, #Hfmt, Hst⟩)
        rotate_left
        · -- the commit failed: `return commitErr`
          obtain ⟨ei, rfl⟩ : ∃ ei, cerr = GoInterface.ok ei := by
            cases cerr with
            | nil => exact absurd rfl Hce
            | ok ei => exact ⟨ei, rfl⟩
          try wp_auto
          ihave Hwr := bbolt.boltWrM_boltWr γt 1 false m $$ Hwb
          iapply HΦ
          iframe Htx
          iright
          isplitr
          · ipureintro; exact Hce
          iframe Hfmt
          iexists ttx1
          iframe tmptx Hcl Hpl
          isplitr
          · ipureintro; exact htnn1
          isplitl [Hclosed Hwr]
          · ileft; iframe Hclosed Hwr
          icases Hst with (⟨%ν2, Hs⟩ | Hs)
          · iexists _; iexact Hs
          · iexists _; iexact Hs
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
        icases persistent_entails_right (bbolt.boltTx_nonnull ntx γt 1 (TxView.wr D2)) $$ Hntt
          with ⟨%Hntnn, Hntt⟩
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
          rw [hD2, hcur1, GMap.lookup_insert] at h'
          cases h'
        try wp_auto
        icases bbolt.boltTx_fill ntx b2 γt (TxView.wr D2) e.1 _ rfl $$ [Hntt Hbk2] with ⟨%f2, Hf2, Hfw2⟩
        · iframe Hntt Hbk2
        try wp_auto
        ispecialize Hfw2 $$ %_ %(by decide : ¬ bbolt.float64IsNaN (W64 4606281698874543309)) Hf2
        try wp_auto
        ihave Hpool := ddPool_new tx γo (TxView.ro D) ntx γt $$ Hpl
        have hrw2 : (TxView.wr D2).rw = true := rfl
        have hb2 : (TxView.wr D2).base = Tq.cur := hD2
        have hc2 : (TxView.wr D2).cur = Tt.cur.insert e.1 bk := by
          show D2 = _
          rw [hD2, hcur1]
        ihave #Htb3 : bbolt.boltBkt ntx γt b2 e.1 ((TxView.wr D2).gen e.1) $$ []
        · rw [show (TxView.wr D2).gen e.1 = 0 from rfl]; iexact Hbk2
        icases bbolt.txBytes_acc tx γo _ _ k e'.1 $$ [Hk Htx] with ⟨%dk2, Hks, Hkw⟩
        · iframe Hk Htx
        icases ddPool_lend tx γo γt (TxView.ro D) ntx v e'.2 $$ [Hv Hpool] with ⟨%dv, Hvs, Hpw⟩
        · iframe Hv Hpool
        wp_apply (hPut ntx γt (TxView.wr D2) b2 e.1 bk k v e'.1 e'.2 dk2 dv) $$ [$Hfw2 $Hks $Hvs] as %perr ⟨Hks, Hpr⟩
        · isplitr
          · iexact Htb3
          ipureintro
          refine ⟨hrw2, ?_⟩
          rw [hc2]; exact GMap.lookup_insert _ _ _
        ihave Htx := Hkw $$ Hks
        by_cases hc : e'.1.length = 0 ∨ bbolt.maxKeySize < e'.1.length ∨
            bbolt.bboltEntryMax < e'.1.length + e'.2.length
        · -- `Put` refused the entry: its value back to the pool, the writer rollback-only, the pool's loans back
          isimp only [hc, ↓reduceIte] at Hpr
          icases Hpr with ⟨%Hpe, #Hfmt, Hvs, Htt⟩
          icases Hpw with ⟨-, Hpw⟩
          ihave Hpool := Hpw $$ Hvs
          ihave Hrb := bbolt.boltTx_rb ntx γt (TxView.wr D2) hrw2 $$ Htt
          icases ddPool_rb tx γo (TxView.ro D) ntx γt (TxView.wr D2) $$ [Hrb Hpool] with ⟨Hpl, Hrb⟩
          · iframe Hrb Hpool
          obtain ⟨ei, rfl⟩ : ∃ ei, perr = GoInterface.ok ei := by
            cases perr with
            | nil => exact absurd rfl Hpe
            | ok ei => exact ⟨ei, rfl⟩
          try wp_auto
          iapply HΦ
          iframe Htx
          iright
          isplitr
          · ipureintro; exact Hpe
          iframe Hfmt
          iexists ntx
          iframe tmptx Hcl Hpl
          isplitr
          · ipureintro; exact Hntnn
          isplitl [Hrb]
          · iright
            iexists (TxView.wr D2)
            iframe Hrb Hntw
          iexists _
          iexact Ht
        isimp only [hc, ↓reduceIte] at Hpr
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
        iexists ntx, b2, W64 0, (TxView.wr D2).setBkt e.1 (bk.insert e'.1 e'.2), Tq.cur,
          bk.insert e'.1 e'.2
        rw [show ((TxView.wr D2).setBkt e.1 (bk.insert e'.1 e'.2)).gen = (TxView.wr D2).gen from rfl]
        iframe
        iframe Hntw Htb3
        ipureintro
        exact ⟨hrw2, hb2, Hntnn, dd_put_view _ _ _ _ _ hc2, ddCov_put md bk i e' hcov he'⟩
      · -- no commit
        icases bbolt.txBytes_acc tx γo _ _ k e'.1 $$ [Hk Htx] with ⟨%dk2, Hks, Hkw⟩
        · iframe Hk Htx
        icases ddPool_lend tx γo γt (TxView.ro D) ttx1 v e'.2 $$ [Hv Hpool] with ⟨%dv, Hvs, Hpw⟩
        · iframe Hv Hpool
        wp_apply (hPut ttx1 γt Tq tb1 e.1 bk k v e'.1 e'.2 dk2 dv) $$ [$Htt $Hks $Hvs] as %perr ⟨Hks, Hpr⟩
        · isplitr
          · iexact Htb
          ipureintro
          refine ⟨hrw1, ?_⟩
          rw [hcur1]; exact GMap.lookup_insert _ _ _
        ihave Htx := Hkw $$ Hks
        by_cases hc : e'.1.length = 0 ∨ bbolt.maxKeySize < e'.1.length ∨
            bbolt.bboltEntryMax < e'.1.length + e'.2.length
        · -- `Put` refused the entry: its value back to the pool, the writer rollback-only, the pool's loans back
          isimp only [hc, ↓reduceIte] at Hpr
          icases Hpr with ⟨%Hpe, #Hfmt, Hvs, Htt⟩
          icases Hpw with ⟨-, Hpw⟩
          ihave Hpool := Hpw $$ Hvs
          ihave Hrb := bbolt.boltTx_rb ttx1 γt Tq hrw1 $$ Htt
          icases ddPool_rb tx γo (TxView.ro D) ttx1 γt Tq $$ [Hrb Hpool] with ⟨Hpl, Hrb⟩
          · iframe Hrb Hpool
          obtain ⟨ei, rfl⟩ : ∃ ei, perr = GoInterface.ok ei := by
            cases perr with
            | nil => exact absurd rfl Hpe
            | ok ei => exact ⟨ei, rfl⟩
          try wp_auto
          iapply HΦ
          iframe Htx
          iright
          isplitr
          · ipureintro; exact Hpe
          iframe Hfmt
          iexists ttx1
          iframe tmptx Hcl Hpl
          isplitr
          · ipureintro; exact htnn1
          isplitl [Hrb]
          · iright
            iexists Tq
            iframe Hrb Htw
          iexists _
          iexact Ht
        isimp only [hc, ↓reduceIte] at Hpr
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
        iexists ttx1, tb1, (cnt1 + W64 1), Tq.setBkt e.1 (bk.insert e'.1 e'.2), Dq, bk.insert e'.1 e'.2
        rw [show (Tq.setBkt e.1 (bk.insert e'.1 e'.2)).gen = Tq.gen from rfl]
        iframe
        iframe Htw Htb
        ipureintro
        exact ⟨hrw1, hbase1, htnn1, dd_put_view _ _ _ _ _ hcur1, ddCov_put md bk i e' hcov he'⟩
    icases Hr with (⟨%Hfe, HI3⟩ | ⟨%i, ⟨%Hfe, -⟩, #Hfmt, %ttx1, tmptx, %htnn1, Hend, Hst, Hcl, Hpl⟩)
    rotate_left
    · -- the visitor failed: a `Commit` (the writer closed) or a `Put` (the writer rollback-only)
      obtain ⟨ei, rfl⟩ : ∃ ei, ferr = GoInterface.ok ei := by
        cases ferr with
        | nil => exact absurd rfl Hfe
        | ok ei => exact ⟨ei, rfl⟩
      try wp_auto
      try wp_for_post
      ihave Htx := (dd_tx_split tx γo (TxView.ro D)).2 $$ [Htx Hpl]
      · iframe Htx Hpl
      try wp_auto
      wp_apply hRbF tx γo (TxView.ro D) $$ [$Htx] as %rerr ⟨-, -, Hlvl⟩
      try wp_auto
      try rw [_root_.decide_eq_false htnn1]
      try wp_auto
      icases Hend with (⟨Hclosed, Hwr⟩ | ⟨%Tw, Hrb, #Htw1⟩)
      · wp_apply hRbT ttx1 γt (TxView.wr ∅) $$ [$Hclosed] as %rerr2 -
        try wp_auto
        iapply HΦ
        iframe Hcl
        isplitl [Hlvl HQm]
        · ileft; iframe Hlvl; iright; iexists D; iexact HQm
        iright
        isplitr
        · ipureintro; exact Hfe
        iframe Hfmt
        icases Hst with ⟨%Dx, Hs⟩
        icases (bbolt.boltState_eq_V γt 1 Dx).1 $$ Hs with ⟨%ν, Hs⟩
        iexists Dx, ν, false
        iframe Hs Hwr
      · icases persistent_entails_right (bbolt.boltTxRb_rw ttx1 γt Tw) $$ Hrb with ⟨%hTw, Hrb⟩
        wp_apply hRbR ttx1 γt Tw $$ [$Hrb] as %rerr2 ⟨-, -, Hwb⟩
        isimp only [hTw, ↓reduceIte] at Hwb
        ihave Hwr := dd_wr_back ttx1 γt $$ Htw1 Hwb
        try wp_auto
        iapply HΦ
        iframe Hcl
        isplitl [Hlvl HQm]
        · ileft; iframe Hlvl; iright; iexists D; iexact HQm
        iright
        isplitr
        · ipureintro; exact Hfe
        iframe Hfmt
        icases Hst with ⟨%Dx, Hs⟩
        icases (bbolt.boltState_eq_V γt 1 Dx).1 $$ Hs with ⟨%ν, Hs⟩
        iexists Dx, ν, false
        iframe Hs Hwr
    subst Hfe
    icases HI3 with ⟨%ttx1, %tb1, %cnt1, %Tq, %Dq, %bk, HI3⟩
    iNamed HI3
    obtain ⟨hrw1, hbase1, htnn1, hcur1, hcov⟩ := HTq
    have hbk : bk = md := ddCov_end md bk _ hcov (Nat.le_refl _)
    subst bk
    have hok1 : ddOk D Tq.cur (((rootCurEnts D).take (p + 1)).map Prod.fst) := by
      rw [hcur1, dd_take_succ _ p e he]
      exact ddOk_snoc D Tt.cur _ e.1 md hok hmd
    try wp_auto
    try wp_for_post
    wp_apply hNext $$ [$Htx $Hcur] as %ck2 %cv2 ⟨Htx, Hcur, #Hat3⟩
    iframe
    iexists p + 1, (if p + 1 < (rootCurEnts D).length then p + 1 else p), next_ptr, ck2, cv2,
      ttx1, cnt1, Tq, Dq
    iframe
    iframe Htw
    isplitl []
    · iunfold bbolt.curAt at Hat3; iexact Hat3
    ipureintro
    exact ⟨fun h => by simp [h], hrw1, hbase1, htnn1, hok1⟩

end backend

end proof

end EtcdGrove
end Perennial
