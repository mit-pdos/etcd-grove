/-
**`RequestOp`/`TxnRequest`: the witnesses' bookkeeping shared by their method proofs** (#37 S4.3 batch E,
2026-12-03): new empty messages (`*DecSt_zero`); a sub-message's witness out of its parent's (`reqOpSz_get_*`, `txnSz_sub_*`), after its call
(`reqOpSz_fresh_of`), collected over a loop (`txnSz_acc_step`); the running sums over a list. Defs tier (no
`wp_proof`): the `PbModelSize` and `PbModelAppend` group proofs both use them.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestOwn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ## Freshness bookkeeping -/

instance reqOpSz_ite_persistent (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- **A sub-message's witness after its call**: under the parent's (`fr`), or from its uncached call. -/
theorem reqOpSz_fresh_of (fr cached : Bool) (hcf : cached = true → fr = true) (P : IProp GF) [Persistent P]
    (S : Nat) (hS : S < 2 ^ 63) :
    (if fr then P else True) ∗ (⌜cached = false ∧ S < 2 ^ 63⌝ -∗ P) ⊢ P := by
  cases cached
  · iintro ⟨-, H⟩; iapply H; ipureintro; exact ⟨rfl, hS⟩
  · obtain rfl := hcf rfl
    simp only [↓reduceIte]
    iintro ⟨#H, -⟩; iexact H

/-- **A sub-message's witness after its call, at every size**: under the parent's (`fr`), or from its uncached call. -/
theorem witF_of (fr cached : Bool) (hcf : cached = true → fr = true) (P : IProp GF) [Persistent P] :
    (if fr then P else True) ∗ (⌜cached = false⌝ -∗ P) ⊢ P := by
  cases cached
  · iintro ⟨-, H⟩; iapply H; ipureintro; rfl
  · obtain rfl := hcf rfl
    simp only [↓reduceIte]
    iintro ⟨#H, -⟩; iexact H

theorem guardFr {fr : Bool} (h : fr = true) {n : Nat} (hn : n < 2 ^ 63) : (fr && decide (n < 2 ^ 63)) = true := by
  simp [h, hn]

/-- A guarded witness, as the size call of the level takes it. -/
theorem guardF_ite (fr : Bool) (n : Nat) (P : IProp GF) :
    (if fr then guardF n P else True) ⊢ (if (fr && decide (n < 2 ^ 63)) then P else True) := by
  by_cases h : n < 2 ^ 63
  · cases fr
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact .rfl
    · simp only [h, _root_.decide_true, Bool.and_self, ↓reduceIte]; exact guardF_elim n P h
  · simp only [h, _root_.decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    iintro -; itrivial

/-- The parent's witness split: its own flag and its member's witness. -/
theorem reqOpSz_fresh_split (l : Loc) (c : ReqOpC) (iv : GoInterface) (fr : Bool) :
    (l.[etcdserverpb.RequestOp, go!"Request"] ↦□ iv : IProp GF) -∗ (if fr then reqOpFresh l c else True) -∗
      (if fr then guardF (reqOpSize c) (pbFresh etcdserverpb.RequestOp l c.uf (reqOpSize c)) else True) ∗
      (if fr then reqOpUFresh iv c.req else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    iintro #HR #Hf
    ihave ⟨#A, #B⟩ := reqOpFresh_member l c iv $$ HR Hf
    iframe A B

theorem reqOpSz_get_range (iv : GoInterface) (r : RangeReqC) (w q : Loc) (hiv : iv = interface.mkOk reqOpTyR #w)
    (fr : Bool) :
    (w.[etcdserverpb.RequestOp_RequestRange, go!"RequestRange"] ↦□ q : IProp GF) -∗
      (if fr then reqOpUFresh iv (some (.range r)) else True) -∗ (if fr then guardF (rangeReqSize r) (rangeReqFresh q r) else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro - -; itrivial
  · simp only [↓reduceIte, reqOpUFresh]
    iintro #HW ⟨%w', %q', %h', #HW', #HF⟩
    obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (hiv.symm.trans h')
    subst e
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst e
    iexact HF

theorem reqOpSz_get_put (iv : GoInterface) (r : PutReqC) (w q : Loc) (hiv : iv = interface.mkOk reqOpTyP #w)
    (fr : Bool) :
    (w.[etcdserverpb.RequestOp_RequestPut, go!"RequestPut"] ↦□ q : IProp GF) -∗
      (if fr then reqOpUFresh iv (some (.put r)) else True) -∗ (if fr then guardF (putReqSize r) (putReqFresh q r) else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro - -; itrivial
  · simp only [↓reduceIte, reqOpUFresh]
    iintro #HW ⟨%w', %q', %h', #HW', #HF⟩
    obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (hiv.symm.trans h')
    subst e
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst e
    iexact HF

theorem reqOpSz_get_delRange (iv : GoInterface) (r : DelRangeReqC) (w q : Loc)
    (hiv : iv = interface.mkOk reqOpTyD #w) (fr : Bool) :
    (w.[etcdserverpb.RequestOp_RequestDeleteRange, go!"RequestDeleteRange"] ↦□ q : IProp GF) -∗
      (if fr then reqOpUFresh iv (some (.delRange r)) else True) -∗
      (if fr then guardF (delRangeReqSize r) (delRangeReqFresh q r) else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro - -; itrivial
  · simp only [↓reduceIte, reqOpUFresh]
    iintro #HW ⟨%w', %q', %h', #HW', #HF⟩
    obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (hiv.symm.trans h')
    subst e
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst e
    iexact HF

theorem reqOpSz_get_txn (iv : GoInterface) (t : TxnReqC) (w q : Loc) (hiv : iv = interface.mkOk reqOpTyT #w)
    (fr : Bool) :
    (w.[etcdserverpb.RequestOp_RequestTxn, go!"RequestTxn"] ↦□ q : IProp GF) -∗
      (if fr then reqOpUFresh iv (some (.txn t)) else True) -∗ (if fr then txnReqFresh q t else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro - -; itrivial
  · simp only [↓reduceIte, reqOpUFresh]
    iintro #HW ⟨%w', %q', %h', #HW', #HF⟩
    obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (hiv.symm.trans h')
    subst e
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst e
    iexact HF

theorem txnSz_sum_take_succ {α : Type} (f : α → Nat) (xs : List α) (j : Nat) (x : α) (hx : xs[j]? = some x) :
    ((xs.take (j + 1)).map f).sum = ((xs.take j).map f).sum + f x := by
  rw [List.take_add_one, hx]
  simp

theorem txnSz_sum_take_le {α : Type} (f : α → Nat) (xs : List α) (j : Nat) :
    ((xs.take j).map f).sum ≤ (xs.map f).sum := by
  conv => rhs; rw [← List.take_append_drop j xs]
  rw [List.map_append, List.sum_append]; omega

theorem txnSz_sum_take_length {α : Type} (f : α → Nat) (xs : List α) :
    ((xs.take xs.length).map f).sum = (xs.map f).sum := by
  rw [List.take_length]

/-- An element's witness after its call, under the size bound. -/
theorem txnSz_fresh_of (fr cached : Bool) (hcf : cached = true → fr = true) (P : IProp GF) [Persistent P]
    (S T : Nat) (hST : T < 2 ^ 63 → S < 2 ^ 63) :
    (if fr then P else True) ∗ (⌜cached = false ∧ S < 2 ^ 63⌝ -∗ P) ⊢ ⌜T < 2 ^ 63⌝ -∗ P := by
  iintro H %hT
  iapply (reqOpSz_fresh_of fr cached hcf P S (hST hT)) $$ H

/-- The parent's witness split: its own flag and its elements' witnesses. -/
theorem txnSz_fresh_split (l : Loc) (t : TxnReqC) (s1 s2 s3 : GoSlice) (ps1 ps2 ps3 : List Loc) (fr : Bool) :
    (l.[etcdserverpb.TxnRequest, go!"Compare"] ↦□ s1 : IProp GF) -∗ s1 ↦*□ ps1 -∗
      l.[etcdserverpb.TxnRequest, go!"Success"] ↦□ s2 -∗ s2 ↦*□ ps2 -∗
      l.[etcdserverpb.TxnRequest, go!"Failure"] ↦□ s3 -∗ s3 ↦*□ ps3 -∗ (if fr then txnReqFresh l t else True) -∗
      (if fr then guardF (txnReqSize t) (pbFresh etcdserverpb.TxnRequest l t.uf (txnReqSize t)) else True) ∗
      (if fr then txnReqSubFresh ps1 ps2 ps3 t else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - - - - - - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    iintro #A1 #A2 #B1 #B2 #C1 #C2 #Hf
    ihave ⟨#A, #B⟩ := txnReqFresh_elems l t s1 s2 s3 ps1 ps2 ps3 $$ A1 A2 B1 B2 C1 C2 Hf
    iframe A B

theorem txnSz_sub_cmp (ps1 ps2 ps3 : List Loc) (t : TxnReqC) (j : Nat) (p : Loc) (e : CmpC)
    (hp : ps1[j]? = some p) (he : t.compare[j]? = some e) (fr : Bool) :
    (if fr then txnReqSubFresh (GF := GF) ps1 ps2 ps3 t else True) ⊢ (if fr then guardF (cmpSize e) (cmpFresh p e) else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold txnReqSubFresh
    iintro ⟨#H, -⟩
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => guardF (cmpSize b) (cmpFresh (GF := GF) a b)) hp he)
    iexact H

theorem txnSz_sub_succ (ps1 ps2 ps3 : List Loc) (t : TxnReqC) (j : Nat) (p : Loc) (e : ReqOpC)
    (hp : ps2[j]? = some p) (he : t.success[j]? = some e) (fr : Bool) :
    (if fr then txnReqSubFresh (GF := GF) ps1 ps2 ps3 t else True) ⊢ (if fr then reqOpFresh p e else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold txnReqSubFresh
    iintro ⟨-, #H, -⟩
    ihave #H' := reqOpsFresh_to ps2 t.success $$ H
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => reqOpFresh (GF := GF) a b) hp he)
    iexact H'

theorem txnSz_sub_fail (ps1 ps2 ps3 : List Loc) (t : TxnReqC) (j : Nat) (p : Loc) (e : ReqOpC)
    (hp : ps3[j]? = some p) (he : t.failure[j]? = some e) (fr : Bool) :
    (if fr then txnReqSubFresh (GF := GF) ps1 ps2 ps3 t else True) ⊢ (if fr then reqOpFresh p e else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold txnReqSubFresh
    iintro ⟨-, -, #H⟩
    ihave #H' := reqOpsFresh_to ps3 t.failure $$ H
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => reqOpFresh (GF := GF) a b) hp he)
    iexact H'

/-- The collected witnesses, one element more. -/
theorem txnSz_acc_step {α : Type} (Fr : Loc → α → IProp GF) (ps : List Loc) (xs : List α) (j : Nat) (p : Loc)
    (x : α) (P : Prop) (hp : ps[j]? = some p) (hx : xs[j]? = some x) :
    (⌜P⌝ -∗ [∗list] q;e ∈ ps.take j;xs.take j, Fr q e) -∗ (⌜P⌝ -∗ Fr p x) -∗
      (⌜P⌝ -∗ [∗list] q;e ∈ ps.take (j + 1);xs.take (j + 1), Fr q e) := by
  iintro Hacc Hel %h
  ihave A := Hacc $$ %h
  ihave B := Hel $$ %h
  rw [List.take_add_one, List.take_add_one, hp, hx]
  simp only [Option.toList_some]
  iapply BigSepL2.bigSepL2_snoc.2
  iframe

/-- The collected witnesses, one element more, at every size. -/
theorem accF_step {α : Type} (Fr : Loc → α → IProp GF) (ps : List Loc) (xs : List α) (j : Nat) (p : Loc)
    (x : α) (hp : ps[j]? = some p) (hx : xs[j]? = some x) :
    ([∗list] q;e ∈ ps.take j;xs.take j, Fr q e) -∗ Fr p x -∗
      [∗list] q;e ∈ ps.take (j + 1);xs.take (j + 1), Fr q e := by
  iintro A B
  rw [List.take_add_one, List.take_add_one, hp, hx]
  simp only [Option.toList_some]
  iapply BigSepL2.bigSepL2_snoc.2
  iframe

theorem txnSz_elem_lt (xs : List ReqOpC) (j : Nat) (x : ReqOpC) (hx : xs[j]? = some x) (T N : Nat)
    (hT : reqOpsSize xs ≤ T) (hN : T < N + 1) : reqOpSize x < N := by
  have h1 := reqOpsSize_mem_le (List.mem_of_getElem? hx)
  have h2 := msgLen_gt (reqOpSize x)
  omega

/-! ## New empty messages -/

theorem rangeReqDecSt_zero (p : Loc) :
    p ↦ (zero_val etcdserverpb.RangeRequest) ⊢ rangeReqDecSt (GF := GF) p rangeReqEmpty := by
  iintro H
  unfold rangeReqDecSt
  iexists _
  iframe H
  simp only [rangeReqEmpty]
  isplitr
  · iapply bytesNilOwn_nil
  isplitr
  · iapply bytesNilOwn_nil
  isplitr
  · ipureintro; and_intros <;> rfl
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

theorem putReqDecSt_zero (p : Loc) :
    p ↦ (zero_val etcdserverpb.PutRequest) ⊢ putReqDecSt (GF := GF) p putReqEmpty := by
  iintro H
  unfold putReqDecSt
  iexists _
  iframe H
  simp only [putReqEmpty]
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSlice_nil
  isplitr
  · ipureintro; and_intros <;> rfl
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

theorem delRangeReqDecSt_zero (p : Loc) :
    p ↦ (zero_val etcdserverpb.DeleteRangeRequest) ⊢ delRangeReqDecSt (GF := GF) p delRangeReqEmpty := by
  iintro H
  unfold delRangeReqDecSt
  iexists _
  iframe H
  simp only [delRangeReqEmpty]
  isplitr
  · iapply bytesNilOwn_nil
  isplitr
  · iapply bytesNilOwn_nil
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

theorem cmpDecSt_zero (p : Loc) :
    p ↦ (zero_val etcdserverpb.Compare) ⊢ cmpDecSt (GF := GF) p cmpEmpty := by
  iintro H
  unfold cmpDecSt
  iexists _
  iframe H
  simp only [cmpEmpty, cmpTUAt]
  isplitr
  · iapply bytesNilOwn_nil
  isplitr
  · iapply bytesNilOwn_nil
  isplitr
  · ipureintro; and_intros <;> rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

theorem reqOpDecSt_zero (p : Loc) :
    p ↦ (zero_val etcdserverpb.RequestOp) ⊢ reqOpDecSt (GF := GF) p reqOpEmpty := by
  iintro H
  simp only [reqOpEmpty, reqOpDecSt, reqOpUDec]
  iexists _
  iframe H
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

theorem txnReqDecSt_zero (p : Loc) :
    p ↦ (zero_val etcdserverpb.TxnRequest) ⊢ txnReqDecSt (GF := GF) p txnReqEmpty := by
  iintro H
  simp only [txnReqEmpty, txnReqDecSt, reqOpsDecSt]
  iexists _
  iframe H
  isplitr
  · iexists []
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
    · iapply BigSepL2.bigSepL2_nil.2; itrivial
  isplitr
  · iexists []
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
    · iapply reqOpsDecSt_of; iapply BigSepL2.bigSepL2_nil.2; itrivial
  isplitr
  · iexists []
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
    · iapply reqOpsDecSt_of; iapply BigSepL2.bigSepL2_nil.2; itrivial
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

/-! ## The member while decoded or merged -/

theorem reqOpUDec_range_elim (iv : GoInterface) (r : RangeReqC) :
    reqOpUDec (GF := GF) iv (some (.range r)) ⊢ ∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyR #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestRange, go!"RequestRange"] ↦ q ∗ rangeReqDecSt q r := by
  simp only [reqOpUDec]; exact .rfl

theorem reqOpUDec_range_field (w q : Loc) (r : RangeReqC) (hw : w ≠ null) :
    w.[etcdserverpb.RequestOp_RequestRange, go!"RequestRange"] ↦ q ∗ rangeReqDecSt (GF := GF) q r ⊢
      reqOpUDec (interface.mkOk reqOpTyR #w) (some (.range r)) := by
  simp only [reqOpUDec]
  iintro ⟨HW, HQ⟩
  iexists w, q
  iframe HW HQ
  ipureintro; exact ⟨rfl, hw⟩

theorem reqOpUDec_range_intro (w q : Loc) (r : RangeReqC) :
    w ↦ (etcdserverpb.RequestOp_RequestRange.mk q) ∗ rangeReqDecSt (GF := GF) q r ⊢
      reqOpUDec (interface.mkOk reqOpTyR #w) (some (.range r)) := by
  iintro ⟨HW, HQ⟩
  icases typedPointsto_not_null_dup _ _ _ $$ HW with ⟨HW, %hw⟩
  iStructNamed HW
  iapply reqOpUDec_range_field w q r hw
  iframe

theorem rangeReqDecSt_nn (p : Loc) (r : RangeReqC) : rangeReqDecSt (GF := GF) p r ⊢ ⌜p ≠ null⌝ ∗ rangeReqDecSt p r := by
  unfold rangeReqDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

theorem reqOpUDec_put_elim (iv : GoInterface) (r : PutReqC) :
    reqOpUDec (GF := GF) iv (some (.put r)) ⊢ ∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyP #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestPut, go!"RequestPut"] ↦ q ∗ putReqDecSt q r := by
  simp only [reqOpUDec]; exact .rfl

theorem reqOpUDec_put_field (w q : Loc) (r : PutReqC) (hw : w ≠ null) :
    w.[etcdserverpb.RequestOp_RequestPut, go!"RequestPut"] ↦ q ∗ putReqDecSt (GF := GF) q r ⊢
      reqOpUDec (interface.mkOk reqOpTyP #w) (some (.put r)) := by
  simp only [reqOpUDec]
  iintro ⟨HW, HQ⟩
  iexists w, q
  iframe HW HQ
  ipureintro; exact ⟨rfl, hw⟩

theorem reqOpUDec_put_intro (w q : Loc) (r : PutReqC) :
    w ↦ (etcdserverpb.RequestOp_RequestPut.mk q) ∗ putReqDecSt (GF := GF) q r ⊢
      reqOpUDec (interface.mkOk reqOpTyP #w) (some (.put r)) := by
  iintro ⟨HW, HQ⟩
  icases typedPointsto_not_null_dup _ _ _ $$ HW with ⟨HW, %hw⟩
  iStructNamed HW
  iapply reqOpUDec_put_field w q r hw
  iframe

theorem putReqDecSt_nn (p : Loc) (r : PutReqC) : putReqDecSt (GF := GF) p r ⊢ ⌜p ≠ null⌝ ∗ putReqDecSt p r := by
  unfold putReqDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

theorem reqOpUDec_delRange_elim (iv : GoInterface) (r : DelRangeReqC) :
    reqOpUDec (GF := GF) iv (some (.delRange r)) ⊢ ∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyD #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestDeleteRange, go!"RequestDeleteRange"] ↦ q ∗ delRangeReqDecSt q r := by
  simp only [reqOpUDec]; exact .rfl

theorem reqOpUDec_delRange_field (w q : Loc) (r : DelRangeReqC) (hw : w ≠ null) :
    w.[etcdserverpb.RequestOp_RequestDeleteRange, go!"RequestDeleteRange"] ↦ q ∗ delRangeReqDecSt (GF := GF) q r ⊢
      reqOpUDec (interface.mkOk reqOpTyD #w) (some (.delRange r)) := by
  simp only [reqOpUDec]
  iintro ⟨HW, HQ⟩
  iexists w, q
  iframe HW HQ
  ipureintro; exact ⟨rfl, hw⟩

theorem reqOpUDec_delRange_intro (w q : Loc) (r : DelRangeReqC) :
    w ↦ (etcdserverpb.RequestOp_RequestDeleteRange.mk q) ∗ delRangeReqDecSt (GF := GF) q r ⊢
      reqOpUDec (interface.mkOk reqOpTyD #w) (some (.delRange r)) := by
  iintro ⟨HW, HQ⟩
  icases typedPointsto_not_null_dup _ _ _ $$ HW with ⟨HW, %hw⟩
  iStructNamed HW
  iapply reqOpUDec_delRange_field w q r hw
  iframe

theorem delRangeReqDecSt_nn (p : Loc) (r : DelRangeReqC) : delRangeReqDecSt (GF := GF) p r ⊢ ⌜p ≠ null⌝ ∗ delRangeReqDecSt p r := by
  unfold delRangeReqDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

theorem reqOpUDec_txn_elim (iv : GoInterface) (t : TxnReqC) :
    reqOpUDec (GF := GF) iv (some (.txn t)) ⊢ ∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyT #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestTxn, go!"RequestTxn"] ↦ q ∗ txnReqDecSt q t := by
  simp only [reqOpUDec]; exact .rfl

theorem reqOpUDec_txn_field (w q : Loc) (t : TxnReqC) (hw : w ≠ null) :
    w.[etcdserverpb.RequestOp_RequestTxn, go!"RequestTxn"] ↦ q ∗ txnReqDecSt (GF := GF) q t ⊢
      reqOpUDec (interface.mkOk reqOpTyT #w) (some (.txn t)) := by
  simp only [reqOpUDec]
  iintro ⟨HW, HQ⟩
  iexists w, q
  iframe HW HQ
  ipureintro; exact ⟨rfl, hw⟩

theorem reqOpUDec_txn_intro (w q : Loc) (t : TxnReqC) :
    w ↦ (etcdserverpb.RequestOp_RequestTxn.mk q) ∗ txnReqDecSt (GF := GF) q t ⊢
      reqOpUDec (interface.mkOk reqOpTyT #w) (some (.txn t)) := by
  iintro ⟨HW, HQ⟩
  icases typedPointsto_not_null_dup _ _ _ $$ HW with ⟨HW, %hw⟩
  iStructNamed HW
  iapply reqOpUDec_txn_field w q t hw
  iframe

theorem txnReqDecSt_nn (p : Loc) (t : TxnReqC) : txnReqDecSt (GF := GF) p t ⊢ ⌜p ≠ null⌝ ∗ txnReqDecSt p t := by
  rw [txnReqDecSt_eq]
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

theorem reqOpUDec_none_elim (iv : GoInterface) : reqOpUDec (GF := GF) iv none ⊢ ⌜iv = interface.nil⌝ := by
  simp only [reqOpUDec]; exact .rfl

end lemmas

end EtcdGrove
end Perennial
