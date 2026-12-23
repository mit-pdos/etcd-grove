/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/defragdbAndTrackLastKeys.lean` (defrag plan step 2,
`notes/defrag-proof/plan.md`, "The bulk copy's proof"). Lean-first (no Rocq counterpart).

As the catch-up (`catchUpDefrag.lean`) and the etcdapi example's `defragdb`: the live read transaction `tx`
split in halves (the root cursor, `Tx.Bucket` and `ForEach` on one; the other the pool `bkPool` the values
`Put` keeps are lent from, given back at each commit of the temporary writer by `putLoan_done`), the
temporary writer at its whole right. The root cursor walks `rootCurEnts D`; the outer invariant: the
writer's contents and the recorded keys satisfy `bulkOk D` (only `key`, each bucket a whole copy, each
recorded key its bucket's largest), and the recorded names are among the names done (so the next is fresh).
A registered bucket's copy (`bkCov`): its entries agree with the live bucket's and every visited entry is
present; `lastKey` is the last visited entry's key, a slice of the live transaction (`txBytes`), cloned once
`ForEach` is done; the last entry of the sorted `bktEnts` is the largest. Every `limit` entries the writer
commits (its whole right comes back with the mapping flag set) and `Begin(true)` reopens it, which then
cannot fail. A `Put` cannot fail (`bulkFits`): its error would return with the writer still holding loans of
the live transaction, which the deferred `tx.Rollback()` needs whole first.
-/
module

public import Proof.AbstractBullets
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.defragdbAndTrackLastKeys
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.isRegisteredSafeRangeBucket
public import Spec.go_etcd_io.bbolt.DB__Begin
public import Spec.go_etcd_io.bbolt.DB__Sync
public import Spec.go_etcd_io.bbolt.Tx__Cursor
public import Spec.go_etcd_io.bbolt.Tx__Bucket
public import Spec.go_etcd_io.bbolt.Tx__CreateBucketIfNotExists
public import Spec.go_etcd_io.bbolt.Tx__Commit
public import Spec.go_etcd_io.bbolt.Tx__Rollback
public import Spec.go_etcd_io.bbolt.Cursor__First
public import Spec.go_etcd_io.bbolt.Cursor__Next
public import Spec.go_etcd_io.bbolt.Bucket__ForEach
public import Spec.go_etcd_io.bbolt.Bucket__Put
public import Perennial.Spec.bytes.Clone

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -9% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs go_etcd_io.etcd.server.v3.storage.backend
open bbolt (Data BktData BoltEnt bktEnts rootCurEnts TxView)

namespace backend

/-! ### Pure lemmas -/

private theorem bk_mem_bktEnts (m : BktData) (e : BoltEnt) : e ∈ bktEnts m ↔ m.lookup e.1 = some e.2 := by
  unfold bktEnts
  rw [(List.mergeSort_perm _ _).mem_iff]
  obtain ⟨k, v⟩ := e
  exact GMap.mem_toList _ _ _

private theorem bk_bktEnts_get (m : BktData) (i : Nat) (e : BoltEnt) (h : (bktEnts m)[i]? = some e) :
    m.lookup e.1 = some e.2 :=
  (bk_mem_bktEnts m e).1 (List.mem_of_getElem? h)

/-- `bktEnts` is strictly sorted by key (a copy of bbolt's internal `Read/Ents.bktEnts_sorted`). -/
private theorem bk_bktEnts_sorted (m : BktData) :
    (bktEnts m).Pairwise (fun a b => go.GoStringLt a.1 b.1) := by
  unfold bktEnts
  have hn : ((m.toList.mergeSort (fun a b => !decide (go.GoStringLt b.1 a.1))).map
      Prod.fst).Nodup :=
    (((List.mergeSort_perm m.toList _).map Prod.fst).nodup_iff).2 (GMap.toList_keys_nodup m)
  have hle : (m.toList.mergeSort (fun a b => !decide (go.GoStringLt b.1 a.1))).Pairwise
      (fun a b => (!decide (go.GoStringLt b.1 a.1)) = true) := by
    apply List.pairwise_mergeSort
    · intro a b c h1 h2
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at *
      intro h3
      rcases Classical.em (go.GoStringLt b.1 a.1) with h | h
      · exact h1 h
      · rcases Classical.em (go.GoStringLt c.1 b.1) with h' | h'
        · exact h2 h'
        · have e1 := Classical.byContradiction fun hne : ¬ (a.1 = b.1 ∨ go.GoStringLt a.1 b.1) => by
            exact hne (by
              rcases Classical.em (go.GoStringLt a.1 b.1) with h4 | h4
              · exact Or.inr h4
              · exact Or.inl (go.goStringLt_eq_of_not_lt h4 h))
          rcases e1 with e1 | e1
          · rw [e1] at h3; exact h2 h3
          · exact h2 (go.goStringLt_trans h3 e1)
    · intro a b
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, Bool.or_eq_true]
      rcases Classical.em (go.GoStringLt b.1 a.1) with h | h
      · right; exact go.goStringLt_asymm h
      · left; exact h
  rw [List.Nodup, List.pairwise_map] at hn
  refine (hle.and hn).imp (fun ⟨h1, h2⟩ => ?_)
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h1
  rcases Classical.em (go.GoStringLt _ _) with h | h
  · exact h
  · exact absurd (go.goStringLt_eq_of_not_lt h h1) h2

/-- The last entry of `bktEnts md` has the largest key. -/
private theorem bk_last_max (md : BktData) (i : Nat) (e : BoltEnt) (he : (bktEnts md)[i]? = some e)
    (hlen : (bktEnts md).length = i + 1) : ∀ kk, md.lookup kk ≠ none → ¬ go.GoStringLt e.1 kk := by
  intro kk hkk hlt
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hkk
  have hmem : (kk, v) ∈ bktEnts md := (bk_mem_bktEnts md (kk, v)).2 hv
  obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem hmem
  have hi : i < (bktEnts md).length := by omega
  have hei : (bktEnts md)[i] = e := (List.getElem?_eq_some_iff.1 he).2
  rcases Nat.lt_or_ge p i with h | h
  · have := List.pairwise_iff_getElem.mp (bk_bktEnts_sorted md) p i hp hi h
    rw [hpe, hei] at this
    exact go.goStringLt_asymm this hlt
  · have hpi : p = i := by omega
    subst hpi
    rw [hpe] at hei
    rw [← hei] at hlt
    exact go.goStringLt_irrefl _ hlt

private theorem bk_mem_rootCurEnts (D : Data) (e : BoltEnt) :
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

private theorem bk_rootCurEnts_nodup (D : Data) : ((rootCurEnts D).map Prod.fst).Nodup := by
  unfold rootCurEnts
  rw [((List.mergeSort_perm _ _).map Prod.fst).nodup_iff, List.map_map]
  exact GMap.toList_keys_nodup D

private theorem bk_take_nmem (l : List BoltEnt) (j : Nat) (e : BoltEnt) (hnd : (l.map Prod.fst).Nodup)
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

private theorem bk_take_succ (l : List BoltEnt) (j : Nat) (e : BoltEnt) (he : l[j]? = some e) :
    (l.take (j + 1)).map Prod.fst = (l.take j).map Prod.fst ++ [e.1] := by
  rw [List.take_add_one, he]
  simp

/-- The names recorded so far are among the names done; one more done. -/
private theorem bk_dom_mono (lks : GMap GoString GoSlice) (ks : List GoString) (x : GoString)
    (h : ∀ n, lks.lookup n ≠ none → n ∈ ks) : ∀ n, lks.lookup n ≠ none → n ∈ ks ++ [x] :=
  fun n hn => List.mem_append_left _ (h n hn)

private theorem bk_dom_insert (lks : GMap GoString GoSlice) (ks : List GoString) (x : GoString) (sl : GoSlice)
    (h : ∀ n, lks.lookup n ≠ none → n ∈ ks) : ∀ n, (lks.insert x sl).lookup n ≠ none → n ∈ ks ++ [x] := by
  intro n hn
  change (if x = n then some sl else lks.lookup n) ≠ none at hn
  by_cases hx : x = n
  · subst hx; simp
  · rw [ite_eq_right hx] at hn
    exact List.mem_append_left _ (h n hn)

private theorem bk_lk_insert (lk : GMap GoString GoString) (lks : GMap GoString GoSlice) (x : GoString)
    (k : GoString) (sl : GoSlice) (h : ∀ n, lk.lookup n ≠ none → lks.lookup n ≠ none) :
    ∀ n, (lk.insert x k).lookup n ≠ none → (lks.insert x sl).lookup n ≠ none := by
  intro n hn
  change (if x = n then some k else lk.lookup n) ≠ none at hn
  change (if x = n then some sl else lks.lookup n) ≠ none
  by_cases hx : x = n
  · rw [ite_eq_left hx]; simp
  · rw [ite_eq_right hx] at hn ⊢; exact h n hn

private theorem bk_bulkOk_nil (D : Data) : bulkOk D ∅ ∅ := by
  unfold bulkOk
  refine ⟨fun _ _ h => ?_, fun _ _ h => ?_⟩
  · simp at h
  · simp at h

/-- A registered bucket copied whole keeps `bulkOk`. -/
private theorem bk_bulkOk_put (D C : Data) (lk : GMap GoString GoString) (n : GoString) (md : BktData)
    (h : bulkOk D C lk) (hn : n = go!"key") (hmd : D.lookup n = some md) : bulkOk D (C.insert n md) lk := by
  unfold bulkOk at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · intro x m hx
    change (if n = x then some md else C.lookup x) = some m at hx
    by_cases hnx : n = x
    · rw [ite_eq_left hnx] at hx; cases hx; subst hnx; exact ⟨hn, hmd⟩
    · rw [ite_eq_right hnx] at hx; exact h1 x m hx
  · intro x k hk
    obtain ⟨m, hm, hmk, hmax⟩ := h2 x k hk
    by_cases hnx : n = x
    · subst hnx
      obtain ⟨-, hDm⟩ := h1 n m hm
      rw [hmd] at hDm; cases hDm
      exact ⟨md, GMap.lookup_insert _ _ _, hmk, hmax⟩
    · refine ⟨m, ?_, hmk, hmax⟩
      change (if n = x then some md else C.lookup x) = some m
      rw [ite_eq_right hnx]; exact hm

/-- A registered bucket copied whole, its largest key recorded. -/
private theorem bk_bulkOk_last (D C : Data) (lk : GMap GoString GoString) (n : GoString) (md : BktData)
    (k : GoString) (h : bulkOk D C lk) (hn : n = go!"key") (hmd : D.lookup n = some md)
    (hk : md.lookup k ≠ none) (hmax : ∀ kk, md.lookup kk ≠ none → ¬ go.GoStringLt k kk) :
    bulkOk D (C.insert n md) (lk.insert n k) := by
  have hp := bk_bulkOk_put D C lk n md h hn hmd
  unfold bulkOk at hp ⊢
  obtain ⟨h1, h2⟩ := hp
  refine ⟨h1, ?_⟩
  intro x k' hk'
  change (if n = x then some k else lk.lookup x) = some k' at hk'
  by_cases hnx : n = x
  · rw [ite_eq_left hnx] at hk'; cases hk'; subst hnx
    refine ⟨md, ?_, hk, hmax⟩
    change (if n = n then some md else C.lookup n) = some md
    simp
  · rw [ite_eq_right hnx] at hk'; exact h2 x k' hk'

/-- A bucket's copy `bk` of the live bucket `md` after the `i`-th entry: its entries are `md`'s and every
entry visited is present (the catch-up's `cuCov` with nothing below a recorded key). -/
private def bkCov (md bk : BktData) (i : Nat) : Prop :=
  (∀ kk v, bk.lookup kk = some v → md.lookup kk = some v) ∧
  (∀ p e, p < i → (bktEnts md)[p]? = some e → bk.lookup e.1 ≠ none)

private theorem bkCov_put (md bk : BktData) (i : Nat) (e : BoltEnt)
    (h : bkCov md bk i) (he : (bktEnts md)[i]? = some e) :
    bkCov md (bk.insert e.1 e.2) (i + 1) := by
  have hme := bk_bktEnts_get md i e he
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

private theorem bkCov_end (md bk : BktData) (i : Nat) (h : bkCov md bk i)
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
    have hmem : (kk, v) ∈ bktEnts md := (bk_mem_bktEnts md (kk, v)).2 hm
    obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem hmem
    have hp' : (bktEnts md)[p]? = some (kk, v) := by rw [List.getElem?_eq_getElem hp, hpe]
    have hne : bk.lookup kk ≠ none := h3 p (kk, v) (Nat.lt_of_lt_of_le hp hi) hp'
    cases hb : bk.lookup kk with
    | none => exact absurd hb hne
    | some w => rw [h1 kk w hb] at hm; exact hm

private theorem bk_setBkt_setBkt (T : TxView) (n : GoString) (a b : BktData) :
    (T.setBkt n a).setBkt n b = T.setBkt n b := by
  cases T
  simp only [TxView.setBkt, GMap.insert_insert]

private theorem bk_setBkt_id (T : TxView) (n : GoString) (m : BktData) (h : T.cur.lookup n = some m) :
    T.setBkt n m = T := by
  cases T
  simp only [TxView.setBkt] at h ⊢
  rw [GMap.insert_id _ _ _ h]

private theorem bk_put_view (T : TxView) (C : Data) (n : GoString) (bk bk' : BktData)
    (h : T.cur = C.insert n bk) : (T.setBkt n bk').cur = C.insert n bk' := by
  show T.cur.insert n bk' = _
  rw [h, GMap.insert_insert]

private theorem bk_create (T : TxView) (n : GoString) :
    (if T.cur.lookup n = none then T.setBkt n ∅ else T) = T.setBkt n ((T.cur.lookup n).getD ∅) := by
  cases h : T.cur.lookup n with
  | none => simp
  | some m => simp only [reduceCtorEq, ↓reduceIte, Option.getD_some]; exact (bk_setBkt_id T n m h).symm

private theorem bk_key_len : (go!"key" : GoString).length = 3 := rfl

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
temporary writer `t` (the catch-up's `cuPool`). -/
private def bkPool [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc) (γ : bbolt.BoltName)
    (T : TxView) (t : Loc) : IProp GF :=
  iprop(∃ p : Qp, bbolt.boltTx tx γ p T ∗
    (bbolt.txDone t -∗ bbolt.boltTx tx γ p T ={⊤}=∗ bbolt.boltTx tx γ (1 : Qp).half T))

private theorem bkPool_new [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc)
    (γ : bbolt.BoltName) (T : TxView) (t : Loc) :
    bbolt.boltTx (GF := GF) tx γ (1 : Qp).half T ⊢ bkPool tx γ T t := by
  iintro H
  unfold bkPool
  iexists (1 : Qp).half
  iframe H
  iintro - H
  imodintro
  iexact H

private theorem bkPool_done [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc)
    (γ : bbolt.BoltName) (T : TxView) (t : Loc) :
    bbolt.txDone (GF := GF) t ∗ bkPool tx γ T t ⊢ |={⊤}=> bbolt.boltTx tx γ (1 : Qp).half T := by
  unfold bkPool
  iintro ⟨#Hd, %p, H, W⟩
  iapply W $$ Hd H

private theorem bkPool_lend [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc)
    (γ γt : bbolt.BoltName) (T : TxView) (t : Loc) (v : GoSlice) (vb : GoString) :
    bbolt.txBytes (GF := GF) tx γ v vb ∗ bkPool tx γ T t ⊢
      ∃ dq : DFrac, v ↦*{dq} vb ∗ ((bbolt.putLoan t γt v dq vb -∗ bkPool tx γ T t) ∧
        (v ↦*{dq} vb -∗ bkPool tx γ T t)) := by
  unfold bkPool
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

private theorem bk_tx_split [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc)
    (γ : bbolt.BoltName) (T : TxView) :
    bbolt.boltTx (GF := GF) tx γ 1 T ⊣⊢ bbolt.boltTx tx γ (1 : Qp).half T ∗ bbolt.boltTx tx γ (1 : Qp).half T := by
  have h := (bbolt.boltTx_fractional (GF := GF) tx γ T).fractional (1 : Qp).half (1 : Qp).half
  rwa [Qp.half_add_half] at h

private theorem bk_wr_backM [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc) (γ : bbolt.BoltName)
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

private theorem bk_wr_back [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc) (γ : bbolt.BoltName) :
    ⊢ bbolt.txWr (GF := GF) tx γ 1 -∗ (∃ q, bbolt.txWr tx γ q ∗ bbolt.boltWr γ q false) -∗ bbolt.boltWr γ 1 false := by
  iintro #Hw ⟨%q, #Hw', Hb⟩
  ihave %hq := bbolt.txWr_agree tx γ 1 q $$ [Hw Hw']
  · iframe Hw Hw'
  subst hq
  iexact Hb

set_option maxRecDepth 100000 in
theorem defragdbAndTrackLastKeys.wp_proof
    (hBegin : bbolt.DB.Begin_storage.spec (GF := GF) (hG := hG))
    (hCursor : bbolt.Tx.Cursor.spec (GF := GF) (hG := hG))
    (hFirst : bbolt.Cursor.First.spec (GF := GF) (hG := hG))
    (hNext : bbolt.Cursor.Next.spec (GF := GF) (hG := hG))
    (hBucket : bbolt.Tx.Bucket.spec (GF := GF) (hG := hG))
    (hIsReg : backend.isRegisteredSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hCreate : bbolt.Tx.CreateBucketIfNotExists.spec (GF := GF) (hG := hG))
    (hFE : bbolt.Bucket.ForEach.spec (GF := GF) (hG := hG))
    (hPut : bbolt.Bucket.Put_storage.spec (GF := GF) (hG := hG))
    (hCommit : bbolt.Tx.Commit_storage.spec (GF := GF) (hG := hG))
    (hRollback : bbolt.Tx.Rollback.spec (GF := GF) (hG := hG))
    (hClone : bytes.Clone.spec (GF := GF) (hG := hG))
    (hSync : bbolt.DB.Sync_storage.spec (GF := GF) (hG := hG)) :
    backend.defragdbAndTrackLastKeys.spec (GF := GF) (hG := hG) := by
  intro _ _ _ odb tmpdb γo γt limit νt st Pd R Rerr Q hfits
  have hRbF := fun tx γ T => hRollback tx γ T false false
  have hRbT := fun tx γ T => hRollback tx γ T true false
  simp only [Bool.false_eq_true, ↓reduceIte] at hRbF hRbT
  wp_start as ⟨Hit, Hwr, Hcl, Ht, HR, HBeg⟩
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  try wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := GoSlice) go.string (go.GoType.SliceType go.byte)) as %lkm Hlkm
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
    try rw [_root_.decide_eq_false Httnn]
    try wp_auto
    wp_apply hRbF tmptx γt (TxView.wr ∅) $$ [$Htt] as %rerr ⟨-, -, Hwb⟩
    ihave Hwr := bk_wr_back tmptx γt $$ Htw Hwb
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
  have hfD := hfits D HPd
  icases (bk_tx_split tx γo (TxView.ro D)).1 $$ Htx with ⟨Htx, Hpl⟩
  ihave Hpool := bkPool_new tx γo (TxView.ro D) tmptx $$ Hpl
  wp_apply hCursor $$ [$Htx] as %c ⟨Htx, Hcur⟩
  try wp_auto
  wp_apply hFirst $$ [$Htx $Hcur] as %k0 %v0 ⟨Htx, Hcur, #Hat⟩
  try wp_auto
  ihave Hlks0 : ([∗map] n ↦ sl ∈ (∅ : GMap GoString GoSlice),
      ∃ b : GoString, ⌜(∅ : GMap GoString GoString).lookup n = some b⌝ ∗ sl ↦*□ b) $$ []
  · iapply BigSepM.bigSepM_empty.2; iempintro
  ihave HI : (∃ (j p : Nat) (np : Loc) (ck cv : GoSlice) (ttx : Loc) (cnt : w64) (Tt : TxView)
      (Dc : Data) (lks : GMap GoString GoSlice) (lk : GMap GoString GoString),
      "Hitn" ∷ «$iter_next_ptr» ↦ np ∗ "next" ∷ np ↦ ck ∗
      "tmptx" ∷ tmptx_ptr ↦ ttx ∗ "count" ∷ count_ptr ↦ cnt ∗
      "Hcur" ∷ bbolt.boltCur tx γo c (TxView.ro D) (rootCurEnts D) (some p) ∗
      "#Hcj" ∷ bbolt.curAt tx γo (rootCurEnts D) j ck cv ∗
      "%Hj" ∷ ⌜j < (rootCurEnts D).length → p = j⌝ ∗
      "Ht" ∷ bbolt.boltState γt 1 Dc ∗ "Htt" ∷ bbolt.boltTx ttx γt 1 Tt ∗ "#Htw" ∷ bbolt.txWr ttx γt 1 ∗
      "%HTt" ∷ ⌜Tt.rw = true ∧ Tt.base = Dc ∧ ttx ≠ Loc.null ∧ bulkOk D Tt.cur lk ∧
        (∀ n, lk.lookup n ≠ none → lks.lookup n ≠ none) ∧
        (∀ n, lks.lookup n ≠ none → n ∈ ((rootCurEnts D).take j).map Prod.fst)⌝ ∗
      "Hpool" ∷ bkPool tx γo (TxView.ro D) ttx ∗
      "Hlkm" ∷ lkm ↦$ lks ∗
      "Hlks" ∷ ([∗map] n ↦ sl ∈ lks, ∃ b : GoString, ⌜lk.lookup n = some b⌝ ∗ sl ↦*□ b) ∗
      "HQm" ∷ Q D : IProp GF)
      $$ [«$iter_next» next tmptx count Hcur Hat Ht Htt Hpool Hlkm Hlks0 HQm]
  · iexists 0, 0, next_ptr, k0, v0, tmptx, W64 0, TxView.wr ∅, ∅, ∅, ∅
    iframe
    iframe #
    ipureintro
    refine ⟨fun _ => rfl, rfl, rfl, Httnn, bk_bulkOk_nil D, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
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
    obtain ⟨hrw, hbase, httnn, hok, hdom, -⟩ := HTt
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
    imod bkPool_done tx γo (TxView.ro D) ttx $$ [Hdone Hpool] with Hpl
    · iframe Hdone Hpool
    ihave Htx := (bk_tx_split tx γo (TxView.ro D)).2 $$ [Htx Hpl]
    · iframe Htx Hpl
    imodintro
    ihave Hwb := bk_wr_backM ttx γt err $$ Htw Hwb
    icases Hwb with ⟨%m, Hwb, -⟩
    ihave Hwr := bbolt.boltWrM_boltWr γt 1 false m $$ Hwb
    icases Hr with (⟨%He, %ν2, HQ, -⟩ | ⟨%He, #Hfmt, Hst⟩)
    · subst He
      try wp_auto
      wp_apply hSync tmpdb γt false $$ [$Hit $Hcl $Hwr] as %serr ⟨Hcl, Hs⟩
      icases Hs with (⟨%Hse, Hwr⟩ | ⟨⟨%Hse, -⟩, #Hfmt, Hwr⟩)
      · subst Hse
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
        iexists D, Tt.cur, lks, lk, ν, true
        iframe HQ Hwr Hlkm Hlks HQm
        ipureintro
        exact ⟨HPd, hok, hdom⟩
      · obtain ⟨ei, rfl⟩ : ∃ ei, serr = GoInterface.ok ei := by
          cases serr with
          | nil => exact absurd rfl Hse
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
        · ipureintro; exact Hse
        iframe Hfmt
        icases (bbolt.boltState_eq_V γt 1 Tt.cur).1 $$ HQ with ⟨%ν, HQ⟩
        iexists Tt.cur, ν, false
        iframe HQ Hwr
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
    obtain ⟨-, md, hmd⟩ := (bk_mem_rootCurEnts D e).1 (List.mem_of_getElem? he)
    have hnin := bk_take_nmem _ j e (bk_rootCurEnts_nodup D) he
    obtain ⟨hrw, hbase, httnn, hok, hdom, hdomj⟩ := HTt
    have hp := Hj hlt
    subst hp
    icases bbolt.txBytes_acc tx γo _ _ ck e.1 $$ [Hek Htx] with ⟨%dq, Hck, Hckw⟩
    · iframe Hek Htx
    wp_apply hIsReg ck e.1 dq $$ [$Hck] as %ok ⟨Hck, %Hok⟩
    ihave Htx := Hckw $$ Hck
    cases ok
    · -- not a registered safe-range bucket: skipped
      try wp_auto
      try wp_for_post
      wp_apply hNext $$ [$Htx $Hcur] as %ck2 %cv2 ⟨Htx, Hcur, #Hat3⟩
      iframe
      iexists p + 1, (if p + 1 < (rootCurEnts D).length then p + 1 else p), next_ptr, ck2, cv2,
        ttx, cnt, Tt, Dc, lks, lk
      iframe
      iframe Htw
      isplitl []
      · iunfold bbolt.curAt at Hat3; iexact Hat3
      ipureintro
      refine ⟨fun h => by simp [h], hrw, hbase, httnn, hok, hdom, ?_⟩
      rw [bk_take_succ _ p e he]
      exact bk_dom_mono lks _ e.1 hdomj
    -- the registered bucket `key`: copied whole
    have hke : e.1 = go!"key" := Hok rfl
    have hfn : e.1.length ≤ bbolt.maxKeySize := by rw [hke, bk_key_len]; decide
    have h0 : ¬ e.1.length = 0 := by rw [hke, bk_key_len]; decide
    try wp_auto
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
    isimp only [h0, ↓reduceIte, bk_create] at Hc
    icases Hc with ⟨%Hce, #Htb, Htt⟩
    subst Hce
    try wp_auto
    have hsub : ∀ kk v, ((Tt.cur.lookup e.1).getD ∅).lookup kk = some v → md.lookup kk = some v := by
      intro kk v hk
      cases hdt : Tt.cur.lookup e.1 with
      | none => rw [hdt] at hk; cases hk
      | some m =>
        rw [hdt] at hk
        have hok1 : ∀ n m, Tt.cur.lookup n = some m → n = go!"key" ∧ D.lookup n = some m := by
          unfold bulkOk at hok; exact hok.1
        obtain ⟨-, hmd'⟩ := hok1 e.1 m hdt
        rw [hmd] at hmd'; cases hmd'
        exact hk
    icases bbolt.boltTx_fill ttx tb γt (Tt.setBkt e.1 ((Tt.cur.lookup e.1).getD ∅)) e.1 _ hrw
      $$ [Htt Htb] with ⟨%f, Hf, Hfw⟩
    · iframe Htt Htb
    try wp_auto
    ispecialize Hfw $$ %_ %(by decide : ¬ bbolt.float64IsNaN (W64 4606281698874543309)) Hf
    try wp_auto
    icases bbolt.txBytes_acc tx γo _ _ ck e.1 $$ [Hek Htx] with ⟨%dq2, Hck, Hckw⟩
    · iframe Hek Htx
    wp_apply wp_bytes_to_string $$ Hck as Hck
    ihave Htx := Hckw $$ Hck
    try wp_auto
    have hTb : (Tt.setBkt e.1 ((Tt.cur.lookup e.1).getD ∅)).gen = Tt.gen := rfl
    wp_apply (hFE tx γo (1 : Qp).half (TxView.ro D) b e.1 md _
      (fun i => iprop(∃ (ttx1 tb1 : Loc) (cnt1 : w64) (Tq : TxView) (Dq : Data) (bk : BktData) (lsl : GoSlice),
        "tmptx" ∷ tmptx_ptr ↦ ttx1 ∗ "tmpb" ∷ tmpb_ptr ↦ tb1 ∗ "count" ∷ count_ptr ↦ cnt1 ∗
        "lastKey" ∷ lastKey_ptr ↦ lsl ∗ "next" ∷ np ↦ ck ∗ "limit" ∷ limit_ptr ↦ limit ∗
        "tmpdb" ∷ tmpdb_ptr ↦ tmpdb ∗ "Hcl" ∷ bbolt.boltCloser γt ∗
        "Ht" ∷ bbolt.boltState γt 1 Dq ∗ "Htt" ∷ bbolt.boltTx ttx1 γt 1 Tq ∗ "#Htw" ∷ bbolt.txWr ttx1 γt 1 ∗
        "#Htb" ∷ bbolt.boltBkt ttx1 γt tb1 e.1 (Tq.gen e.1) ∗
        "%HTq" ∷ ⌜Tq.rw = true ∧ Tq.base = Dq ∧ ttx1 ≠ Loc.null ∧ Tq.cur = Tt.cur.insert e.1 bk ∧
          bkCov md bk i⌝ ∗
        "Hlast" ∷ (⌜i = 0 ∧ lsl = slice.nil⌝ ∨ ∃ e' : BoltEnt,
          ⌜0 < i ∧ (bktEnts md)[i - 1]? = some e' ∧ lsl ≠ slice.nil⌝ ∗ bbolt.txBytes tx γo lsl e'.1) ∗
        "Hpool" ∷ bkPool tx γo (TxView.ro D) ttx1))
      (fun _ err => iprop(storageErr err ∗ ∃ (ttx1 : Loc), tmptx_ptr ↦ ttx1 ∗ ⌜ttx1 ≠ Loc.null⌝ ∗ bbolt.txClosed ttx1 ∗
        bbolt.boltWr γt 1 false ∗ (∃ Dx, bbolt.boltState γt 1 Dx) ∗ bbolt.boltCloser γt ∗
        bbolt.boltTx tx γo (1 : Qp).half (TxView.ro D))))
      $$ [$Htx tmptx tmpb count lastKey next limit tmpdb Hcl Ht Hfw Hpool] as %ferr ⟨Htx, Hr⟩
    · isplitr
      · rw [show (TxView.ro D).gen e.1 = 0 from rfl]; iexact Hb
      isplitr
      · ipureintro; exact hmd
      isplitl
      · iexists ttx, tb, cnt, Tt.setBkt e.1 ((Tt.cur.lookup e.1).getD ∅), Dc, ((Tt.cur.lookup e.1).getD ∅),
          slice.nil
        rw [hTb]
        iframe
        iframe Htw Htb
        isplitr
        · ipureintro
          exact ⟨hrw, hbase, httnn, rfl, hsub, fun _ _ hp _ => absurd hp (Nat.not_lt_zero _)⟩
        ileft
        ipureintro
        exact ⟨rfl, rfl⟩
      iintro !> %i %k %v
      wp_start as ⟨%Hi, HI2, #Hat2, Htx⟩
      icases HI2 with ⟨%ttx1, %tb1, %cnt1, %Tq, %Dq, %bk, %lsl, HI2⟩
      iNamed HI2
      obtain ⟨e', he'⟩ : ∃ e', (bktEnts md)[i]? = some e' := ⟨_, List.getElem?_eq_getElem Hi⟩
      have hme' := bk_bktEnts_get md i e' he'
      have hfe := hfD md (by rw [← hke]; exact hmd) e'.1 e'.2 hme'
      have hc : ¬(e'.1.length = 0 ∨ bbolt.maxKeySize < e'.1.length ∨
          bbolt.bboltEntryMax < e'.1.length + e'.2.length) := by
        rcases hfe with ⟨h1, h2, h3⟩; omega
      unfold bbolt.curAt
      rw [he']
      icases Hat2 with ⟨%Hknn, #Hk, #Hv⟩
      iclear Hlast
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
        imod bkPool_done tx γo (TxView.ro D) ttx1 $$ [Hdone Hpool] with Hpl
        · iframe Hdone Hpool
        ihave Hwb := bk_wr_backM ttx1 γt cerr $$ Htw Hwb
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
          iframe tmptx Hclosed Hwr Hcl Hpl
          isplitr
          · ipureintro; exact htnn1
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
        ihave Hpool := bkPool_new tx γo (TxView.ro D) ntx $$ Hpl
        have hrw2 : (TxView.wr D2).rw = true := rfl
        have hb2 : (TxView.wr D2).base = Tq.cur := hD2
        have hc2 : (TxView.wr D2).cur = Tt.cur.insert e.1 bk := by
          show D2 = _
          rw [hD2, hcur1]
        ihave #Htb3 : bbolt.boltBkt ntx γt b2 e.1 ((TxView.wr D2).gen e.1) $$ []
        · rw [show (TxView.wr D2).gen e.1 = 0 from rfl]; iexact Hbk2
        icases bbolt.txBytes_acc tx γo _ _ k e'.1 $$ [Hk Htx] with ⟨%dk2, Hks, Hkw⟩
        · iframe Hk Htx
        icases bkPool_lend tx γo γt (TxView.ro D) ntx v e'.2 $$ [Hv Hpool] with ⟨%dv, Hvs, Hpw⟩
        · iframe Hv Hpool
        wp_apply (hPut ntx γt (TxView.wr D2) b2 e.1 bk k v e'.1 e'.2 dk2 dv) $$ [$Hfw2 $Hks $Hvs] as %perr ⟨Hks, Hpr⟩
        · isplitr
          · iexact Htb3
          ipureintro
          refine ⟨hrw2, ?_⟩
          rw [hc2]; exact GMap.lookup_insert _ _ _
        ihave Htx := Hkw $$ Hks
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
          bk.insert e'.1 e'.2, k
        rw [show ((TxView.wr D2).setBkt e.1 (bk.insert e'.1 e'.2)).gen = (TxView.wr D2).gen from rfl]
        iframe
        iframe Hntw Htb3
        isplitr
        · ipureintro
          exact ⟨hrw2, hb2, Hntnn, bk_put_view _ _ _ _ _ hc2, bkCov_put md bk i e' hcov he'⟩
        iright
        iexists e'
        iframe Hk
        ipureintro
        exact ⟨Nat.succ_pos _, by simpa using he', Hknn⟩
      · -- no commit
        icases bbolt.txBytes_acc tx γo _ _ k e'.1 $$ [Hk Htx] with ⟨%dk2, Hks, Hkw⟩
        · iframe Hk Htx
        icases bkPool_lend tx γo γt (TxView.ro D) ttx1 v e'.2 $$ [Hv Hpool] with ⟨%dv, Hvs, Hpw⟩
        · iframe Hv Hpool
        wp_apply (hPut ttx1 γt Tq tb1 e.1 bk k v e'.1 e'.2 dk2 dv) $$ [$Htt $Hks $Hvs] as %perr ⟨Hks, Hpr⟩
        · isplitr
          · iexact Htb
          ipureintro
          refine ⟨hrw1, ?_⟩
          rw [hcur1]; exact GMap.lookup_insert _ _ _
        ihave Htx := Hkw $$ Hks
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
        iexists ttx1, tb1, (cnt1 + W64 1), Tq.setBkt e.1 (bk.insert e'.1 e'.2), Dq, bk.insert e'.1 e'.2, k
        rw [show (Tq.setBkt e.1 (bk.insert e'.1 e'.2)).gen = Tq.gen from rfl]
        iframe
        iframe Htw Htb
        isplitr
        · ipureintro
          exact ⟨hrw1, hbase1, htnn1, bk_put_view _ _ _ _ _ hcur1, bkCov_put md bk i e' hcov he'⟩
        iright
        iexists e'
        iframe Hk
        ipureintro
        exact ⟨Nat.succ_pos _, by simpa using he', Hknn⟩
    icases Hr with (⟨%Hfe, HI3⟩ | ⟨%i, ⟨%Hfe, -⟩, #Hfmt, %ttx1, tmptx, %htnn1, Hclosed, Hwr, Hst, Hcl, Hpl⟩)
    rotate_left
    · -- a `Commit` in the visitor failed
      obtain ⟨ei, rfl⟩ : ∃ ei, ferr = GoInterface.ok ei := by
        cases ferr with
        | nil => exact absurd rfl Hfe
        | ok ei => exact ⟨ei, rfl⟩
      try wp_auto
      try wp_for_post
      ihave Htx := (bk_tx_split tx γo (TxView.ro D)).2 $$ [Htx Hpl]
      · iframe Htx Hpl
      try wp_auto
      wp_apply hRbF tx γo (TxView.ro D) $$ [$Htx] as %rerr ⟨-, -, Hlvl⟩
      try wp_auto
      try rw [_root_.decide_eq_false htnn1]
      try wp_auto
      wp_apply hRbT ttx1 γt (TxView.wr ∅) $$ [$Hclosed] as %rerr2 -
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
    icases HI3 with ⟨%ttx1, %tb1, %cnt1, %Tq, %Dq, %bk, %lsl, HI3⟩
    iNamed HI3
    obtain ⟨hrw1, hbase1, htnn1, hcur1, hcov⟩ := HTq
    have hbk : bk = md := bkCov_end md bk _ hcov (Nat.le_refl _)
    subst bk
    have hok1 : bulkOk D Tq.cur lk := by
      rw [hcur1]; exact bk_bulkOk_put D Tt.cur lk e.1 md hok hke hmd
    have hlksn : lks.lookup e.1 = none := by
      cases h : lks.lookup e.1 with
      | none => rfl
      | some _ => exact absurd (hdomj e.1 (by rw [h]; simp)) hnin
    try wp_auto
    icases Hlast with (⟨%Hl0, %Hlnil⟩ | ⟨%e', ⟨%Hlpos, %Hle', %Hlnn⟩, #Hlk⟩)
    · -- an empty bucket: no key recorded
      subst Hlnil
      try wp_auto
      try wp_for_post
      wp_apply hNext $$ [$Htx $Hcur] as %ck2 %cv2 ⟨Htx, Hcur, #Hat3⟩
      iframe
      iexists p + 1, (if p + 1 < (rootCurEnts D).length then p + 1 else p), next_ptr, ck2, cv2,
        ttx1, cnt1, Tq, Dq, lks, lk
      iframe
      iframe Htw
      isplitl []
      · iunfold bbolt.curAt at Hat3; iexact Hat3
      ipureintro
      refine ⟨fun h => by simp [h], hrw1, hbase1, htnn1, hok1, hdom, ?_⟩
      rw [bk_take_succ _ p e he]
      exact bk_dom_mono lks _ e.1 hdomj
    · -- the last key recorded: `lastKeys[bucketName] = bytes.Clone(lastKey)`
      rw [_root_.decide_eq_false Hlnn]
      try wp_auto
      ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.bytes $$ []
      · iPkgInit
      icases bbolt.txBytes_acc tx γo _ _ lsl e'.1 $$ [Hlk Htx] with ⟨%dl, Hls, Hlw⟩
      · iframe Hlk Htx
      wp_apply hClone lsl dl e'.1 $$ [$Hls] as %sl' Hcl'
      iNamed Hcl'
      ihave Htx := Hlw $$ Hsl_b
      ipersist Hsl_b'
      try wp_auto
      wp_apply (wp_mapInsert go.string lkm lks e.1 sl') $$ [$Hlkm] as Hlkm
      try wp_auto
      try wp_for_post
      wp_apply hNext $$ [$Htx $Hcur] as %ck2 %cv2 ⟨Htx, Hcur, #Hat3⟩
      have hmax := bk_last_max md _ e' Hle' (by omega)
      have hk' : md.lookup e'.1 ≠ none := by rw [bk_bktEnts_get md _ e' Hle']; simp
      have hok2 : bulkOk D Tq.cur (lk.insert e.1 e'.1) := by
        rw [hcur1]
        exact bk_bulkOk_last D Tt.cur lk e.1 md e'.1 hok hke hmd hk' hmax
      ihave Hlks2 : ([∗map] n ↦ sl ∈ lks.insert e.1 sl',
          ∃ b : GoString, ⌜(lk.insert e.1 e'.1).lookup n = some b⌝ ∗ sl ↦*□ b) $$ [Hlks]
      · iapply (BigSepM.bigSepM_insert hlksn).2
        isplitr
        · iexists e'.1
          iframe Hsl_b'
          ipureintro
          exact GMap.lookup_insert _ _ _
        iapply BigSepM.bigSepM_mono ?_ $$ Hlks
        intro n sl hn
        iintro ⟨%b0, %hb0, Hs⟩
        iexists b0
        iframe Hs
        ipureintro
        have hne : e.1 ≠ n := by
          intro h; subst h
          have hn' : lks.lookup e.1 = some sl := hn
          rw [hlksn] at hn'; cases hn'
        change (if e.1 = n then some e'.1 else lk.lookup n) = some b0
        rw [ite_eq_right hne]; exact hb0
      iframe
      iexists p + 1, (if p + 1 < (rootCurEnts D).length then p + 1 else p), next_ptr, ck2, cv2,
        ttx1, cnt1, Tq, Dq, lks.insert e.1 sl', lk.insert e.1 e'.1
      iframe
      iframe Htw
      isplitl []
      · iunfold bbolt.curAt at Hat3; iexact Hat3
      ipureintro
      refine ⟨fun h => by simp [h], hrw1, hbase1, htnn1, hok2, bk_lk_insert lk lks e.1 e'.1 sl' hdom, ?_⟩
      rw [bk_take_succ _ p e he]
      exact bk_dom_insert lks _ e.1 sl' hdomj

end backend

end proof

end EtcdGrove
end Perennial
