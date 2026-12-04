/-
**`ResponseOp`/`TxnResponse`: the witnesses' bookkeeping shared by their method proofs** (#37 S4.3 batch E,
2026-12-03), as the request side's (`PbTxnRequestFresh.lean`, whose list lemmas `txnSz_*` this file uses): new
empty messages (`*DecSt_zero`); a sub-message's witness out of its parent's (`respOpSz_get_*`, `txnRespSz_sub_*`),
after its call (`respOpSz_fresh_of`). Defs tier (no `wp_proof`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseOwn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestFresh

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

/-- **A sub-message's witness after its call**: under the parent's (`fr`), or from its uncached call. -/
theorem respOpSz_fresh_of (fr cached : Bool) (hcf : cached = true → fr = true) (P : IProp GF) [Persistent P]
    (S : Nat) (hS : S < 2 ^ 63) :
    (if fr then P else True) ∗ (⌜cached = false ∧ S < 2 ^ 63⌝ -∗ P) ⊢ P := by
  cases cached
  · iintro ⟨-, H⟩; iapply H; ipureintro; exact ⟨rfl, hS⟩
  · obtain rfl := hcf rfl
    simp only [↓reduceIte]
    iintro ⟨#H, -⟩; iexact H

/-- The parent's witness split: its own flag and its member's witness. -/
theorem respOpSz_fresh_split (l : Loc) (c : RespOpC) (iv : GoInterface) (fr : Bool) :
    (l.[etcdserverpb.ResponseOp, go!"Response"] ↦□ iv : IProp GF) -∗ (if fr then respOpFresh l c else True) -∗
      (if fr then pbFresh etcdserverpb.ResponseOp l c.uf (respOpSize c) else True) ∗
      (if fr then respOpUFresh iv c.resp else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    iintro #HR #Hf
    ihave ⟨#A, #B⟩ := respOpFresh_member l c iv $$ HR Hf
    iframe A B

theorem respOpSz_get_range (iv : GoInterface) (r : RangeRespC) (w q : Loc) (hiv : iv = interface.mkOk respOpTyR #w)
    (fr : Bool) :
    (w.[etcdserverpb.ResponseOp_ResponseRange, go!"ResponseRange"] ↦□ q : IProp GF) -∗
      (if fr then respOpUFresh iv (some (.range r)) else True) -∗ (if fr then rangeRespFresh q r else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro - -; itrivial
  · simp only [↓reduceIte, respOpUFresh]
    iintro #HW ⟨%w', %q', %h', #HW', #HF⟩
    obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (hiv.symm.trans h')
    subst e
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst e
    iexact HF

theorem respOpSz_get_put (iv : GoInterface) (r : PutRespC) (w q : Loc) (hiv : iv = interface.mkOk respOpTyP #w)
    (fr : Bool) :
    (w.[etcdserverpb.ResponseOp_ResponsePut, go!"ResponsePut"] ↦□ q : IProp GF) -∗
      (if fr then respOpUFresh iv (some (.put r)) else True) -∗ (if fr then putRespFresh q r else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro - -; itrivial
  · simp only [↓reduceIte, respOpUFresh]
    iintro #HW ⟨%w', %q', %h', #HW', #HF⟩
    obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (hiv.symm.trans h')
    subst e
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst e
    iexact HF

theorem respOpSz_get_delRange (iv : GoInterface) (r : DelRangeRespC) (w q : Loc)
    (hiv : iv = interface.mkOk respOpTyD #w) (fr : Bool) :
    (w.[etcdserverpb.ResponseOp_ResponseDeleteRange, go!"ResponseDeleteRange"] ↦□ q : IProp GF) -∗
      (if fr then respOpUFresh iv (some (.delRange r)) else True) -∗
      (if fr then delRangeRespFresh q r else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro - -; itrivial
  · simp only [↓reduceIte, respOpUFresh]
    iintro #HW ⟨%w', %q', %h', #HW', #HF⟩
    obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (hiv.symm.trans h')
    subst e
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst e
    iexact HF

theorem respOpSz_get_txn (iv : GoInterface) (t : TxnRespC) (w q : Loc) (hiv : iv = interface.mkOk respOpTyT #w)
    (fr : Bool) :
    (w.[etcdserverpb.ResponseOp_ResponseTxn, go!"ResponseTxn"] ↦□ q : IProp GF) -∗
      (if fr then respOpUFresh iv (some (.txn t)) else True) -∗ (if fr then txnRespFresh q t else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro - -; itrivial
  · simp only [↓reduceIte, respOpUFresh]
    iintro #HW ⟨%w', %q', %h', #HW', #HF⟩
    obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (hiv.symm.trans h')
    subst e
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst e
    iexact HF

/-- The parent's witness split: its own flag and its header's and elements' witnesses. -/
theorem txnRespSz_fresh_split (l : Loc) (t : TxnRespC) (ph : Loc) (s3 : GoSlice) (ps3 : List Loc) (fr : Bool) :
    (l.[etcdserverpb.TxnResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      l.[etcdserverpb.TxnResponse, go!"Responses"] ↦□ s3 -∗ s3 ↦*□ ps3 -∗ (if fr then txnRespFresh l t else True) -∗
      (if fr then pbFresh etcdserverpb.TxnResponse l t.uf (txnRespSize t) else True) ∗
      (if fr then txnRespSubFresh ph ps3 t else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - - - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    iintro #A1 #C1 #C2 #Hf
    ihave ⟨#A, #B⟩ := txnRespFresh_elems l t ph s3 ps3 $$ A1 C1 C2 Hf
    iframe A B

theorem txnRespSz_sub_hdr (ph : Loc) (ps3 : List Loc) (t : TxnRespC) (h : HdrC) (hh : t.header = some h)
    (fr : Bool) :
    (if fr then txnRespSubFresh (GF := GF) ph ps3 t else True) ⊢ (if fr then hdrFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold txnRespSubFresh
    rw [hh]; simp only [hdrOptFresh]
    iintro ⟨#H, -⟩
    iexact H

theorem txnRespSz_sub_resp (ph : Loc) (ps3 : List Loc) (t : TxnRespC) (j : Nat) (p : Loc) (e : RespOpC)
    (hp : ps3[j]? = some p) (he : t.responses[j]? = some e) (fr : Bool) :
    (if fr then txnRespSubFresh (GF := GF) ph ps3 t else True) ⊢ (if fr then respOpFresh p e else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold txnRespSubFresh
    iintro ⟨-, #H⟩
    ihave #H' := respOpsFresh_to ps3 t.responses $$ H
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => respOpFresh (GF := GF) a b) hp he)
    iexact H'

theorem txnRespSz_elem_lt (xs : List RespOpC) (j : Nat) (x : RespOpC) (hx : xs[j]? = some x) (T N : Nat)
    (hT : respOpsSize xs ≤ T) (hN : T < N + 1) : respOpSize x < N := by
  have h1 := respOpsSize_mem_le (List.mem_of_getElem? hx)
  have h2 := msgLen_gt (respOpSize x)
  omega

/-! ## New empty messages -/

theorem rangeRespDecSt_zero (p : Loc) :
    p ↦ (zero_val etcdserverpb.RangeResponse) ⊢ rangeRespDecSt (GF := GF) p rangeRespEmpty := by
  iintro H
  unfold rangeRespDecSt
  iexists _
  iframe H
  simp only [rangeRespEmpty, optHdrDec]
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  isplitr
  · iexists []
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
    iapply BigSepL2.bigSepL2_nil.2; itrivial
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

theorem putRespDecSt_zero (p : Loc) :
    p ↦ (zero_val etcdserverpb.PutResponse) ⊢ putRespDecSt (GF := GF) p putRespEmpty := by
  iintro H
  unfold putRespDecSt
  iexists _
  iframe H
  simp only [putRespEmpty, optHdrDec, optKvDec]
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

theorem delRangeRespDecSt_zero (p : Loc) :
    p ↦ (zero_val etcdserverpb.DeleteRangeResponse) ⊢ delRangeRespDecSt (GF := GF) p delRangeRespEmpty := by
  iintro H
  unfold delRangeRespDecSt
  iexists _
  iframe H
  simp only [delRangeRespEmpty, optHdrDec]
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · iexists []
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
    iapply BigSepL2.bigSepL2_nil.2; itrivial
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

theorem respOpDecSt_zero (p : Loc) :
    p ↦ (zero_val etcdserverpb.ResponseOp) ⊢ respOpDecSt (GF := GF) p respOpEmpty := by
  iintro H
  simp only [respOpEmpty, respOpDecSt, respOpUDec]
  iexists _
  iframe H
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

theorem txnRespDecSt_zero (p : Loc) :
    p ↦ (zero_val etcdserverpb.TxnResponse) ⊢ txnRespDecSt (GF := GF) p txnRespEmpty := by
  iintro H
  simp only [txnRespEmpty, txnRespDecSt, optHdrDec]
  iexists _
  iframe H
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · iexists []
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
    · iapply respOpsDecSt_of; iapply BigSepL2.bigSepL2_nil.2; itrivial
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

/-- A `ResponseHeader` being decoded is non-nil. -/
theorem hdrDecSt_nn' (p : Loc) (h : HdrC) : hdrDecSt (GF := GF) p h ⊢ ⌜p ≠ null⌝ ∗ hdrDecSt p h := by
  unfold hdrDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

/-! ## A leaf's sub-messages' witnesses out of its witness (at any `HasLC`) -/

theorem rangeRespFresh_subG (l : Loc) (c : RangeRespC) (ph : Loc) (ss : GoSlice) (ps : List Loc) :
    (l.[etcdserverpb.RangeResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      l.[etcdserverpb.RangeResponse, go!"Kvs"] ↦□ ss -∗ ss ↦*□ ps -∗ rangeRespFresh l c -∗
      rangeRespSubFresh ph ps c := by
  unfold rangeRespFresh
  iintro #HH #HP #HS ⟨-, %ph', %ss', %ps', #HH', #HP', #HS', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e1 e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
  subst e3
  iexact Hsf

theorem putRespFresh_subG (l : Loc) (c : PutRespC) (ph pk : Loc) :
    (l.[etcdserverpb.PutResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      l.[etcdserverpb.PutResponse, go!"PrevKv"] ↦□ pk -∗ putRespFresh l c -∗
      putRespSubFresh ph pk c := by
  unfold putRespFresh
  iintro #HH #HP ⟨-, %ph', %pk', #HH', #HP', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e1 e2
  iexact Hsf

theorem delRangeRespFresh_subG (l : Loc) (c : DelRangeRespC) (ph : Loc) (ss : GoSlice) (ps : List Loc) :
    (l.[etcdserverpb.DeleteRangeResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      l.[etcdserverpb.DeleteRangeResponse, go!"PrevKvs"] ↦□ ss -∗ ss ↦*□ ps -∗ delRangeRespFresh l c -∗
      delRangeRespSubFresh ph ps c := by
  unfold delRangeRespFresh
  iintro #HH #HP #HS ⟨-, %ph', %ss', %ps', #HH', #HP', #HS', #Hsf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
  subst e1 e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
  subst e3
  iexact Hsf

/-! ## The member while decoded or merged -/

theorem respOpUDec_range_elim (iv : GoInterface) (r : RangeRespC) :
    respOpUDec (GF := GF) iv (some (.range r)) ⊢ ∃ w q : Loc, ⌜iv = interface.mkOk respOpTyR #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.ResponseOp_ResponseRange, go!"ResponseRange"] ↦ q ∗ rangeRespDecSt q r := by
  simp only [respOpUDec]; exact .rfl

theorem respOpUDec_range_field (w q : Loc) (r : RangeRespC) (hw : w ≠ null) :
    w.[etcdserverpb.ResponseOp_ResponseRange, go!"ResponseRange"] ↦ q ∗ rangeRespDecSt (GF := GF) q r ⊢
      respOpUDec (interface.mkOk respOpTyR #w) (some (.range r)) := by
  simp only [respOpUDec]
  iintro ⟨HW, HQ⟩
  iexists w, q
  iframe HW HQ
  ipureintro; exact ⟨rfl, hw⟩

theorem respOpUDec_range_intro (w q : Loc) (r : RangeRespC) :
    w ↦ (etcdserverpb.ResponseOp_ResponseRange.mk q) ∗ rangeRespDecSt (GF := GF) q r ⊢
      respOpUDec (interface.mkOk respOpTyR #w) (some (.range r)) := by
  iintro ⟨HW, HQ⟩
  icases typedPointsto_not_null_dup _ _ _ $$ HW with ⟨HW, %hw⟩
  iStructNamed HW
  iapply respOpUDec_range_field w q r hw
  iframe

theorem rangeRespDecSt_nn (p : Loc) (r : RangeRespC) : rangeRespDecSt (GF := GF) p r ⊢ ⌜p ≠ null⌝ ∗ rangeRespDecSt p r := by
  unfold rangeRespDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

theorem respOpUDec_put_elim (iv : GoInterface) (r : PutRespC) :
    respOpUDec (GF := GF) iv (some (.put r)) ⊢ ∃ w q : Loc, ⌜iv = interface.mkOk respOpTyP #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.ResponseOp_ResponsePut, go!"ResponsePut"] ↦ q ∗ putRespDecSt q r := by
  simp only [respOpUDec]; exact .rfl

theorem respOpUDec_put_field (w q : Loc) (r : PutRespC) (hw : w ≠ null) :
    w.[etcdserverpb.ResponseOp_ResponsePut, go!"ResponsePut"] ↦ q ∗ putRespDecSt (GF := GF) q r ⊢
      respOpUDec (interface.mkOk respOpTyP #w) (some (.put r)) := by
  simp only [respOpUDec]
  iintro ⟨HW, HQ⟩
  iexists w, q
  iframe HW HQ
  ipureintro; exact ⟨rfl, hw⟩

theorem respOpUDec_put_intro (w q : Loc) (r : PutRespC) :
    w ↦ (etcdserverpb.ResponseOp_ResponsePut.mk q) ∗ putRespDecSt (GF := GF) q r ⊢
      respOpUDec (interface.mkOk respOpTyP #w) (some (.put r)) := by
  iintro ⟨HW, HQ⟩
  icases typedPointsto_not_null_dup _ _ _ $$ HW with ⟨HW, %hw⟩
  iStructNamed HW
  iapply respOpUDec_put_field w q r hw
  iframe

theorem putRespDecSt_nn (p : Loc) (r : PutRespC) : putRespDecSt (GF := GF) p r ⊢ ⌜p ≠ null⌝ ∗ putRespDecSt p r := by
  unfold putRespDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

theorem respOpUDec_delRange_elim (iv : GoInterface) (r : DelRangeRespC) :
    respOpUDec (GF := GF) iv (some (.delRange r)) ⊢ ∃ w q : Loc, ⌜iv = interface.mkOk respOpTyD #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.ResponseOp_ResponseDeleteRange, go!"ResponseDeleteRange"] ↦ q ∗ delRangeRespDecSt q r := by
  simp only [respOpUDec]; exact .rfl

theorem respOpUDec_delRange_field (w q : Loc) (r : DelRangeRespC) (hw : w ≠ null) :
    w.[etcdserverpb.ResponseOp_ResponseDeleteRange, go!"ResponseDeleteRange"] ↦ q ∗ delRangeRespDecSt (GF := GF) q r ⊢
      respOpUDec (interface.mkOk respOpTyD #w) (some (.delRange r)) := by
  simp only [respOpUDec]
  iintro ⟨HW, HQ⟩
  iexists w, q
  iframe HW HQ
  ipureintro; exact ⟨rfl, hw⟩

theorem respOpUDec_delRange_intro (w q : Loc) (r : DelRangeRespC) :
    w ↦ (etcdserverpb.ResponseOp_ResponseDeleteRange.mk q) ∗ delRangeRespDecSt (GF := GF) q r ⊢
      respOpUDec (interface.mkOk respOpTyD #w) (some (.delRange r)) := by
  iintro ⟨HW, HQ⟩
  icases typedPointsto_not_null_dup _ _ _ $$ HW with ⟨HW, %hw⟩
  iStructNamed HW
  iapply respOpUDec_delRange_field w q r hw
  iframe

theorem delRangeRespDecSt_nn (p : Loc) (r : DelRangeRespC) : delRangeRespDecSt (GF := GF) p r ⊢ ⌜p ≠ null⌝ ∗ delRangeRespDecSt p r := by
  unfold delRangeRespDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

theorem respOpUDec_txn_elim (iv : GoInterface) (t : TxnRespC) :
    respOpUDec (GF := GF) iv (some (.txn t)) ⊢ ∃ w q : Loc, ⌜iv = interface.mkOk respOpTyT #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.ResponseOp_ResponseTxn, go!"ResponseTxn"] ↦ q ∗ txnRespDecSt q t := by
  simp only [respOpUDec]; exact .rfl

theorem respOpUDec_txn_field (w q : Loc) (t : TxnRespC) (hw : w ≠ null) :
    w.[etcdserverpb.ResponseOp_ResponseTxn, go!"ResponseTxn"] ↦ q ∗ txnRespDecSt (GF := GF) q t ⊢
      respOpUDec (interface.mkOk respOpTyT #w) (some (.txn t)) := by
  simp only [respOpUDec]
  iintro ⟨HW, HQ⟩
  iexists w, q
  iframe HW HQ
  ipureintro; exact ⟨rfl, hw⟩

theorem respOpUDec_txn_intro (w q : Loc) (t : TxnRespC) :
    w ↦ (etcdserverpb.ResponseOp_ResponseTxn.mk q) ∗ txnRespDecSt (GF := GF) q t ⊢
      respOpUDec (interface.mkOk respOpTyT #w) (some (.txn t)) := by
  iintro ⟨HW, HQ⟩
  icases typedPointsto_not_null_dup _ _ _ $$ HW with ⟨HW, %hw⟩
  iStructNamed HW
  iapply respOpUDec_txn_field w q t hw
  iframe

theorem txnRespDecSt_nn (p : Loc) (t : TxnRespC) : txnRespDecSt (GF := GF) p t ⊢ ⌜p ≠ null⌝ ∗ txnRespDecSt p t := by
  rw [txnRespDecSt_eq]
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

theorem respOpUDec_none_elim (iv : GoInterface) : respOpUDec (GF := GF) iv none ⊢ ⌜iv = interface.nil⌝ := by
  simp only [respOpUDec]; exact .rfl

end lemmas

end EtcdGrove
end Perennial
