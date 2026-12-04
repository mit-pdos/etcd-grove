/-
The proofs of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RequestOp__PbModelMergeFrom.lean` and
`TxnRequest__PbModelMergeFrom.lean`, together (a recursive group, `etc/recursive-groups.txt`): `RequestOp`'s
member is merged by its type's `PbModelMergeFrom` (a transaction's by `TxnRequest.PbModelMergeFrom`), in place
when the destination holds the same member, else into a new wrapper and an empty message (as `Compare`'s
oneof); `TxnRequest`'s elements are cloned (merged into a new empty message, `RequestOp.PbModelMergeFrom` for
the operations) and appended, as `RangeResponse`'s. Both triples for sources of size below `N`, by induction on
`N` (`merge_joint`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestFresh
public import Proof.go_etcd_io.raft.v3.PbEncLoop

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-! ## New empty messages -/

theorem rangeReqDecSt_zero (p : Loc) :
    p ↦ (zero_val etcdserverpb.RangeRequest) ⊢ rangeReqDecSt (GF := GF) p rangeReqEmpty := by
  iintro H
  unfold rangeReqDecSt
  iexists _
  iframe H
  simp only [rangeReqEmpty]
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSlice_nil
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
  · iapply ownSlice_nil
  isplitr
  · iapply ownSlice_nil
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
  · iapply ownSlice_nil
  isplitr
  · iapply ownSlice_nil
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

/-! ## The member while merged -/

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

/-- `RequestOp.PbModelMergeFrom.spec` at one source content. -/
abbrev reqOpMergeT (cs : ReqOpC) : Prop :=
  ∀ (l : Loc) (c : ReqOpC) (src : Loc),
  {{ reqOpDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ reqOpRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestOp.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); reqOpDecSt l (if src = null then c else reqOpMergeC c cs) }}

/-- `TxnRequest.PbModelMergeFrom.spec` at one source content. -/
abbrev txnReqMergeT (ts : TxnReqC) : Prop :=
  ∀ (l : Loc) (t : TxnReqC) (src : Loc),
  {{ txnReqDecSt (GF := GF) l t ∗ (⌜src = null⌝ ∨ txnReqRoC src ts) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); txnReqDecSt l (if src = null then t else txnReqMergeC t ts) }}

set_option goose.wp.extras true

/-! ## `RequestOp` below `N + 1`, over `TxnRequest`'s below `N` -/

set_option maxHeartbeats 400000000 in
theorem reqOpMerge_step
    (wp_RangeMerge : RangeRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (wp_PutMerge : PutRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (wp_DelRangeMerge : DeleteRangeRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (N : Nat) (IH : ∀ ts : TxnReqC, txnReqSize ts < N → txnReqMergeT (GF := GF) (hG := hG) ts) :
    ∀ cs : ReqOpC, reqOpSize cs < N + 1 → reqOpMergeT (GF := GF) (hG := hG) cs := by
  intro cs hN l c src
  rcases c with ⟨o, u⟩
  rcases cs with ⟨so, su⟩
  wp_start as ⟨Hst, Hsrc⟩
  iunfold reqOpDecSt at Hst
  icases Hst with ⟨%v, Hl, HO, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    iunfold reqOpDecSt
    iexists v
    iframe
  iunfold reqOpRoC at Hro
  icases Hro with ⟨%Hsnn, ⟨%siv, #HsR, #HsO⟩, #Hpb, %Huf⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  simp only [decide_eq_false Hsnn]
  wp_auto
  -- the member: the type switch on `src`'s member, then on `m`'s
  wp_join iprop(∃ v1 : etcdserverpb.RequestOp, "Hl" ∷ l ↦ v1 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
      "HO" ∷ reqOpUDec v1.Request' (reqOpMergeC ⟨o, u⟩ ⟨so, su⟩).req ∗
      "Hu" ∷ v1.unknownFields' ↦* u ∗ "Hucap" ∷ ownSliceCap w8 v1.unknownFields' (DFrac.own 1)) at next
    with [Hl m src HO Hu Hucap] as ⟨%v1, Hl, m, src, HO, Hu, Hucap⟩
  rcases so with _ | (r' | r' | r' | t')
  · iunfold reqOpURo at HsO
    icases HsO with %hs
    subst hs
    wp_auto
    first | wp_join_done | skip
    iexists _
    iframe Hl
    simp only [reqOpMergeC]
    iframe
  · iunfold reqOpURo at HsO
    icases HsO with ⟨%sw, %sq, %hs, #HsW, #HsQ⟩
    rcases hs with ⟨hs, hsw⟩
    subst hs
    ihave %hsq : ⌜sq ≠ null⌝ $$ [HsQ]
    · iunfold rangeReqRoC at HsQ
      icases HsQ with ⟨%H, -⟩
      ipureintro; exact H
    wp_auto
    simp only [decide_eq_false hsw]
    wp_auto
    rcases o with _ | (r0 | r0 | r0 | t0)
    · ihave %hiv := reqOpUDec_none_elim _ $$ HO
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.RangeRequest) : IProp GF) => HZ
      ihave HQ := rangeReqDecSt_zero _ $$ HZ
      wp_apply (wp_RangeMerge _ rangeReqEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := reqOpUDec_range_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [reqOpMergeC, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, HW, HQ⟩ := reqOpUDec_range_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      ihave ⟨%hq, HQ⟩ := rangeReqDecSt_nn _ _ $$ HQ
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      simp only [decide_eq_false hq]
      wp_auto
      wp_apply (wp_RangeMerge q r0 sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      ihave HO := reqOpUDec_range_field w q _ hw $$ [$HW $HQ]
      first | wp_join_done | skip
      iexists _
      iframe Hl
      simp only [reqOpMergeC, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
      rw [hiv]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := reqOpUDec_put_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.RangeRequest) : IProp GF) => HZ
      ihave HQ := rangeReqDecSt_zero _ $$ HZ
      wp_apply (wp_RangeMerge _ rangeReqEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := reqOpUDec_range_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [reqOpMergeC, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := reqOpUDec_delRange_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.RangeRequest) : IProp GF) => HZ
      ihave HQ := rangeReqDecSt_zero _ $$ HZ
      wp_apply (wp_RangeMerge _ rangeReqEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := reqOpUDec_range_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [reqOpMergeC, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := reqOpUDec_txn_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.RangeRequest) : IProp GF) => HZ
      ihave HQ := rangeReqDecSt_zero _ $$ HZ
      wp_apply (wp_RangeMerge _ rangeReqEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := reqOpUDec_range_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [reqOpMergeC, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
      iframe
  · iunfold reqOpURo at HsO
    icases HsO with ⟨%sw, %sq, %hs, #HsW, #HsQ⟩
    rcases hs with ⟨hs, hsw⟩
    subst hs
    ihave %hsq : ⌜sq ≠ null⌝ $$ [HsQ]
    · iunfold putReqRoC at HsQ
      icases HsQ with ⟨%H, -⟩
      ipureintro; exact H
    wp_auto
    simp only [decide_eq_false hsw]
    wp_auto
    rcases o with _ | (r0 | r0 | r0 | t0)
    · ihave %hiv := reqOpUDec_none_elim _ $$ HO
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.PutRequest) : IProp GF) => HZ
      ihave HQ := putReqDecSt_zero _ $$ HZ
      wp_apply (wp_PutMerge _ putReqEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := reqOpUDec_put_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [reqOpMergeC, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := reqOpUDec_range_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.PutRequest) : IProp GF) => HZ
      ihave HQ := putReqDecSt_zero _ $$ HZ
      wp_apply (wp_PutMerge _ putReqEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := reqOpUDec_put_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [reqOpMergeC, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, HW, HQ⟩ := reqOpUDec_put_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      ihave ⟨%hq, HQ⟩ := putReqDecSt_nn _ _ $$ HQ
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      simp only [decide_eq_false hq]
      wp_auto
      wp_apply (wp_PutMerge q r0 sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      ihave HO := reqOpUDec_put_field w q _ hw $$ [$HW $HQ]
      first | wp_join_done | skip
      iexists _
      iframe Hl
      simp only [reqOpMergeC, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
      rw [hiv]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := reqOpUDec_delRange_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.PutRequest) : IProp GF) => HZ
      ihave HQ := putReqDecSt_zero _ $$ HZ
      wp_apply (wp_PutMerge _ putReqEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := reqOpUDec_put_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [reqOpMergeC, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := reqOpUDec_txn_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.PutRequest) : IProp GF) => HZ
      ihave HQ := putReqDecSt_zero _ $$ HZ
      wp_apply (wp_PutMerge _ putReqEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := reqOpUDec_put_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [reqOpMergeC, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
      iframe
  · iunfold reqOpURo at HsO
    icases HsO with ⟨%sw, %sq, %hs, #HsW, #HsQ⟩
    rcases hs with ⟨hs, hsw⟩
    subst hs
    ihave %hsq : ⌜sq ≠ null⌝ $$ [HsQ]
    · iunfold delRangeReqRoC at HsQ
      icases HsQ with ⟨%H, -⟩
      ipureintro; exact H
    wp_auto
    simp only [decide_eq_false hsw]
    wp_auto
    rcases o with _ | (r0 | r0 | r0 | t0)
    · ihave %hiv := reqOpUDec_none_elim _ $$ HO
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.DeleteRangeRequest) : IProp GF) => HZ
      ihave HQ := delRangeReqDecSt_zero _ $$ HZ
      wp_apply (wp_DelRangeMerge _ delRangeReqEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := reqOpUDec_delRange_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [reqOpMergeC, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := reqOpUDec_range_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.DeleteRangeRequest) : IProp GF) => HZ
      ihave HQ := delRangeReqDecSt_zero _ $$ HZ
      wp_apply (wp_DelRangeMerge _ delRangeReqEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := reqOpUDec_delRange_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [reqOpMergeC, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := reqOpUDec_put_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.DeleteRangeRequest) : IProp GF) => HZ
      ihave HQ := delRangeReqDecSt_zero _ $$ HZ
      wp_apply (wp_DelRangeMerge _ delRangeReqEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := reqOpUDec_delRange_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [reqOpMergeC, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, HW, HQ⟩ := reqOpUDec_delRange_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      ihave ⟨%hq, HQ⟩ := delRangeReqDecSt_nn _ _ $$ HQ
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      simp only [decide_eq_false hq]
      wp_auto
      wp_apply (wp_DelRangeMerge q r0 sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      ihave HO := reqOpUDec_delRange_field w q _ hw $$ [$HW $HQ]
      first | wp_join_done | skip
      iexists _
      iframe Hl
      simp only [reqOpMergeC, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
      rw [hiv]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := reqOpUDec_txn_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.DeleteRangeRequest) : IProp GF) => HZ
      ihave HQ := delRangeReqDecSt_zero _ $$ HZ
      wp_apply (wp_DelRangeMerge _ delRangeReqEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := reqOpUDec_delRange_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [reqOpMergeC, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
      iframe
  · iunfold reqOpURo at HsO
    icases HsO with ⟨%sw, %sq, %hs, #HsW, #HsQ⟩
    rcases hs with ⟨hs, hsw⟩
    subst hs
    ihave %hsq : ⌜sq ≠ null⌝ $$ [HsQ]
    · rw [txnReqRoC_eq]
      icases HsQ with ⟨%H, -⟩
      ipureintro; exact H
    have hlt : txnReqSize t' < N := by
      have := msgLen_gt (txnReqSize t'); simp only [reqOpSize] at hN; omega
    wp_auto
    simp only [decide_eq_false hsw]
    wp_auto
    rcases o with _ | (r0 | r0 | r0 | t0)
    · ihave %hiv := reqOpUDec_none_elim _ $$ HO
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.TxnRequest) : IProp GF) => HZ
      ihave HQ := txnReqDecSt_zero _ $$ HZ
      wp_apply (IH t' hlt _ txnReqEmpty sq) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := reqOpUDec_txn_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [reqOpMergeC, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := reqOpUDec_range_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.TxnRequest) : IProp GF) => HZ
      ihave HQ := txnReqDecSt_zero _ $$ HZ
      wp_apply (IH t' hlt _ txnReqEmpty sq) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := reqOpUDec_txn_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [reqOpMergeC, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := reqOpUDec_put_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.TxnRequest) : IProp GF) => HZ
      ihave HQ := txnReqDecSt_zero _ $$ HZ
      wp_apply (IH t' hlt _ txnReqEmpty sq) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := reqOpUDec_txn_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [reqOpMergeC, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := reqOpUDec_delRange_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.TxnRequest) : IProp GF) => HZ
      ihave HQ := txnReqDecSt_zero _ $$ HZ
      wp_apply (IH t' hlt _ txnReqEmpty sq) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := reqOpUDec_txn_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [reqOpMergeC, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, HW, HQ⟩ := reqOpUDec_txn_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      ihave ⟨%hq, HQ⟩ := txnReqDecSt_nn _ _ $$ HQ
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      simp only [decide_eq_false hq]
      wp_auto
      wp_apply (IH t' hlt q t0 sq) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      ihave HO := reqOpUDec_txn_field w q _ hw $$ [$HW $HQ]
      first | wp_join_done | skip
      iexists _
      iframe Hl
      simp only [reqOpMergeC, ReqOpN.rangeOr, ReqOpN.putOr, ReqOpN.delRangeOr, ReqOpN.txnOr]
      rw [hiv]
      iframe
  -- the unknown fields
  all_goals wp_if_destruct
  all_goals first
    | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
    | (have hu0 : su = [] := by
         apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
       subst hu0)
  all_goals
    iapply HΦ
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn), reqOpDecSt_eq]
    iexists _
    iframe Hl HO
    simp only [reqOpMergeC, List.append_nil]
    iframe

/-! ## `TxnRequest` below `N + 1`, over `RequestOp`'s below `N` -/

set_option maxHeartbeats 400000000 in
theorem txnReqMerge_step
    (wp_CmpMerge : Compare.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (N : Nat) (IH : ∀ cs : ReqOpC, reqOpSize cs < N → reqOpMergeT (GF := GF) (hG := hG) cs) :
    ∀ ts : TxnReqC, txnReqSize ts < N + 1 → txnReqMergeT (GF := GF) (hG := hG) ts := by
  intro ts hN l t src
  rcases t with ⟨tc, tsu, tf, tu⟩
  wp_start as ⟨Hst, Hsrc⟩
  ihave %Hlnn : ⌜l ≠ null⌝ $$ [Hst]
  · iunfold txnReqDecSt at Hst
    icases Hst with ⟨%v, Hl, -⟩
    iapply typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    iexact Hst
  rw [txnReqRoC_eq]
  iunfold txnReqSubs at Hro
  icases Hro with ⟨%Hsnn, ⟨⟨%ss1, %sps1, #HsF1, #HsS1, #Hs1⟩, ⟨%ss2, %sps2, #HsF2, #HsS2, #Hs20⟩,
    ⟨%ss3, %sps3, #HsF3, #HsS3, #Hs30⟩⟩, #Hpb, %Huf⟩
  ihave #Hs2 := reqOpsRoC_to sps2 ts.success $$ Hs20
  ihave #Hs3 := reqOpsRoC_to sps3 ts.failure $$ Hs30
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hssl1 := ownSlice_len _ _ _ $$ HsS1
  ihave %Hssl2 := ownSlice_len _ _ _ $$ HsS2
  ihave %Hssl3 := ownSlice_len _ _ _ $$ HsS3
  ihave %Hsll1 := BigSepL2.bigSepL2_length $$ Hs1
  ihave %Hsll2 := BigSepL2.bigSepL2_length $$ Hs2
  ihave %Hsll3 := BigSepL2.bigSepL2_length $$ Hs3
  simp only [decide_eq_false Hsnn]
  wp_auto
  -- `Compare`
  ihave HI : (∃ (j : Nat) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "e" ∷ e_ptr ↦ ev ∗
      "Hst" ∷ txnReqDecSt (GF := GF) l (.mk (tc ++ ts.compare.take j) tsu tf tu) ∗ "%Hj" ∷ ⌜j ≤ ts.compare.length⌝ : IProp GF) $$ [i e Hst]
  · iexists 0, _
    simp only [List.take_zero, List.append_nil]
    iframe
    ipureintro; omega
  wp_for HI
  by_cases hj : j < ts.compare.length
  · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss1.len Hssl1.2 (by omega)
    try simp only [decide_eq_true hc, ↓reduceIte]
    try simp only [_root_.decide_true, ↓reduceIte]
    wp_auto
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    obtain ⟨p, hp⟩ : ∃ p, sps1[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨en, hen⟩ : ∃ en, ts.compare[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
    ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => cmpRoC (GF := GF) a b) hp hen $$ Hs1
    ihave %Hpn : ⌜p ≠ null⌝ $$ [Hx]
    · iunfold cmpRoC at Hx
      icases Hx with ⟨%H, -⟩; ipureintro; exact H
    wp_apply (wp_load_slice_index (V := Loc) ss1 (sint.Z (W64 (j : Int))) sps1 DFrac.discard p h0) as -
    · isplitr
      · iexact HsS1
      ipureintro; rw [hsj]; exact hp
    try wp_auto
    irename : («$r0_ptr» ↦ (zero_val etcdserverpb.Compare) : IProp GF) => HZ
    ihave Hcs := cmpDecSt_zero _ $$ HZ
    try wp_auto
    wp_apply (wp_CmpMerge «$r0_ptr» cmpEmpty p _) $$ [Hcs] as Hcs
    · iframe Hcs; iright; iexact Hx
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hpn), cmpMergeC_empty]
    try wp_auto
    iunfold txnReqDecSt at Hst
    icases Hst with ⟨%v1, Hl, ⟨%ps1, Hps, Hpscap, Hbig⟩, H2, H3, Hu, Hucap⟩
    try wp_auto
    wp_apply (wp_slice_literal_nonnull (V := Loc) [«$r0_ptr»])
    isplitr
    · ipureintro; rfl
    iintro %pl %Hpl ⟨Hsl, Hslc⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hps $Hpscap $Hsl] as %ns ⟨Hps, Hpscap, -⟩
    try wp_auto
    wp_for_post
    iframe
    iexists (j + 1), p
    rw [hw]
    iframe
    isplitl
    · iunfold txnReqDecSt
      iexists _
      iframe Hl Hu Hucap
      try iframe H1
      try iframe H2
      try iframe H3
      iexists (ps1 ++ [«$r0_ptr»])
      iframe Hps Hpscap
      rw [List.take_add_one, hen]
      simp only [Option.toList_some, ← List.append_assoc]
      iapply BigSepL2.bigSepL2_snoc.2
      iframe
    ipureintro; omega
  have hc := rangeIdx_end j ss1.len Hssl1.2 (by omega) (by omega)
  simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
  have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
  try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
  have hjl : j = ts.compare.length := by omega
  subst hjl
  rw [List.take_length]
  iclear i e
  try wp_auto
  -- `Success`
  ihave HI : (∃ (j : Nat) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "e" ∷ e_ptr ↦ ev ∗
      "Hst" ∷ txnReqDecSt (GF := GF) l (.mk (tc ++ ts.compare) (tsu ++ ts.success.take j) tf tu) ∗ "%Hj" ∷ ⌜j ≤ ts.success.length⌝ : IProp GF) $$ [i e Hst]
  · iexists 0, _
    simp only [List.take_zero, List.append_nil]
    iframe
    ipureintro; omega
  wp_for HI
  by_cases hj : j < ts.success.length
  · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss2.len Hssl2.2 (by omega)
    try simp only [decide_eq_true hc, ↓reduceIte]
    try simp only [_root_.decide_true, ↓reduceIte]
    wp_auto
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    obtain ⟨p, hp⟩ : ∃ p, sps2[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨en, hen⟩ : ∃ en, ts.success[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
    ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => reqOpRoC (GF := GF) a b) hp hen $$ Hs2
    ihave %Hpn : ⌜p ≠ null⌝ $$ [Hx]
    · rw [reqOpRoC_eq]
      icases Hx with ⟨%H, -⟩; ipureintro; exact H
    have hlt : reqOpSize en < N := txnSz_elem_lt ts.success j en hen (txnReqSize ts) N (by rw [txnReqSize_eq]; omega) hN
    wp_apply (wp_load_slice_index (V := Loc) ss2 (sint.Z (W64 (j : Int))) sps2 DFrac.discard p h0) as -
    · isplitr
      · iexact HsS2
      ipureintro; rw [hsj]; exact hp
    try wp_auto
    irename : («$r0_ptr» ↦ (zero_val etcdserverpb.RequestOp) : IProp GF) => HZ
    ihave Hcs := reqOpDecSt_zero _ $$ HZ
    try wp_auto
    wp_apply (IH en hlt «$r0_ptr» reqOpEmpty p) $$ [Hcs] as Hcs
    · iframe Hcs; iright; iexact Hx
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hpn), reqOpMergeC_empty]
    try wp_auto
    iunfold txnReqDecSt at Hst
    icases Hst with ⟨%v1, Hl, H1, ⟨%ps2, Hps, Hpscap, Hbig⟩, H3, Hu, Hucap⟩
    try wp_auto
    wp_apply (wp_slice_literal_nonnull (V := Loc) [«$r0_ptr»])
    isplitr
    · ipureintro; rfl
    iintro %pl %Hpl ⟨Hsl, Hslc⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hps $Hpscap $Hsl] as %ns ⟨Hps, Hpscap, -⟩
    try wp_auto
    wp_for_post
    iframe
    iexists (j + 1), p
    rw [hw]
    iframe
    isplitl
    · iunfold txnReqDecSt
      iexists _
      iframe Hl Hu Hucap
      try iframe H1
      try iframe H2
      try iframe H3
      iexists (ps2 ++ [«$r0_ptr»])
      iframe Hps Hpscap
      iapply reqOpsDecSt_of
      ihave Hbig := reqOpsDecSt_to _ _ $$ Hbig
      rw [List.take_add_one, hen]
      simp only [Option.toList_some, ← List.append_assoc]
      iapply BigSepL2.bigSepL2_snoc.2
      iframe
    ipureintro; omega
  have hc := rangeIdx_end j ss2.len Hssl2.2 (by omega) (by omega)
  simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
  have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
  try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
  have hjl : j = ts.success.length := by omega
  subst hjl
  rw [List.take_length]
  iclear i e
  try wp_auto
  -- `Failure`
  ihave HI : (∃ (j : Nat) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "e" ∷ e_ptr ↦ ev ∗
      "Hst" ∷ txnReqDecSt (GF := GF) l (.mk (tc ++ ts.compare) (tsu ++ ts.success) (tf ++ ts.failure.take j) tu) ∗ "%Hj" ∷ ⌜j ≤ ts.failure.length⌝ : IProp GF) $$ [i e Hst]
  · iexists 0, _
    simp only [List.take_zero, List.append_nil]
    iframe
    ipureintro; omega
  wp_for HI
  by_cases hj : j < ts.failure.length
  · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss3.len Hssl3.2 (by omega)
    try simp only [decide_eq_true hc, ↓reduceIte]
    try simp only [_root_.decide_true, ↓reduceIte]
    wp_auto
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    obtain ⟨p, hp⟩ : ∃ p, sps3[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨en, hen⟩ : ∃ en, ts.failure[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
    ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => reqOpRoC (GF := GF) a b) hp hen $$ Hs3
    ihave %Hpn : ⌜p ≠ null⌝ $$ [Hx]
    · rw [reqOpRoC_eq]
      icases Hx with ⟨%H, -⟩; ipureintro; exact H
    have hlt : reqOpSize en < N := txnSz_elem_lt ts.failure j en hen (txnReqSize ts) N (by rw [txnReqSize_eq]; omega) hN
    wp_apply (wp_load_slice_index (V := Loc) ss3 (sint.Z (W64 (j : Int))) sps3 DFrac.discard p h0) as -
    · isplitr
      · iexact HsS3
      ipureintro; rw [hsj]; exact hp
    try wp_auto
    irename : («$r0_ptr» ↦ (zero_val etcdserverpb.RequestOp) : IProp GF) => HZ
    ihave Hcs := reqOpDecSt_zero _ $$ HZ
    try wp_auto
    wp_apply (IH en hlt «$r0_ptr» reqOpEmpty p) $$ [Hcs] as Hcs
    · iframe Hcs; iright; iexact Hx
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hpn), reqOpMergeC_empty]
    try wp_auto
    iunfold txnReqDecSt at Hst
    icases Hst with ⟨%v1, Hl, H1, H2, ⟨%ps3, Hps, Hpscap, Hbig⟩, Hu, Hucap⟩
    try wp_auto
    wp_apply (wp_slice_literal_nonnull (V := Loc) [«$r0_ptr»])
    isplitr
    · ipureintro; rfl
    iintro %pl %Hpl ⟨Hsl, Hslc⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hps $Hpscap $Hsl] as %ns ⟨Hps, Hpscap, -⟩
    try wp_auto
    wp_for_post
    iframe
    iexists (j + 1), p
    rw [hw]
    iframe
    isplitl
    · iunfold txnReqDecSt
      iexists _
      iframe Hl Hu Hucap
      try iframe H1
      try iframe H2
      try iframe H3
      iexists (ps3 ++ [«$r0_ptr»])
      iframe Hps Hpscap
      iapply reqOpsDecSt_of
      ihave Hbig := reqOpsDecSt_to _ _ $$ Hbig
      rw [List.take_add_one, hen]
      simp only [Option.toList_some, ← List.append_assoc]
      iapply BigSepL2.bigSepL2_snoc.2
      iframe
    ipureintro; omega
  have hc := rangeIdx_end j ss3.len Hssl3.2 (by omega) (by omega)
  simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
  have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
  try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
  have hjl : j = ts.failure.length := by omega
  subst hjl
  rw [List.take_length]
  iclear i e
  try wp_auto
  -- the unknown fields
  iunfold txnReqDecSt at Hst
  icases Hst with ⟨%v1, Hl, H1, H2, H3, Hu, Hucap⟩
  try wp_auto
  wp_if_destruct
  all_goals first
    | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
    | (have hu0 : ts.uf = [] := by
         apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word)
  all_goals
    try wp_auto
    iapply HΦ
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
    simp only [txnReqMergeC, TxnReqC.compare_mk, TxnReqC.success_mk, TxnReqC.failure_mk, TxnReqC.uf_mk,
      List.append_nil]
    try rw [hu0, List.append_nil]
    iunfold txnReqDecSt
    iexists _
    iframe

/-! ## The group, by induction on the source's size -/

section joint
variable
    (wp_RangeMerge : RangeRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (wp_PutMerge : PutRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (wp_DelRangeMerge : DeleteRangeRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (wp_CmpMerge : Compare.PbModelMergeFrom.spec (GF := GF) (hG := hG))

include wp_RangeMerge wp_PutMerge wp_DelRangeMerge wp_CmpMerge in
/-- **Both triples, for sources of size below `N`** (by induction on `N`). -/
private theorem merge_joint : ∀ N : Nat,
    (∀ cs : ReqOpC, reqOpSize cs < N → reqOpMergeT (GF := GF) (hG := hG) cs) ∧
    (∀ ts : TxnReqC, txnReqSize ts < N → txnReqMergeT (GF := GF) (hG := hG) ts)
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | N + 1 =>
    ⟨reqOpMerge_step wp_RangeMerge wp_PutMerge wp_DelRangeMerge N (merge_joint N).2,
     txnReqMerge_step wp_CmpMerge N (merge_joint N).1⟩

include wp_RangeMerge wp_PutMerge wp_DelRangeMerge wp_CmpMerge in
theorem RequestOp.PbModelMergeFrom.wp_proof : RequestOp.PbModelMergeFrom.spec (GF := GF) (hG := hG) :=
  fun l c src cs =>
    (merge_joint wp_RangeMerge wp_PutMerge wp_DelRangeMerge wp_CmpMerge (reqOpSize cs + 1)).1 cs
      (Nat.lt_succ_self _) l c src

include wp_RangeMerge wp_PutMerge wp_DelRangeMerge wp_CmpMerge in
theorem TxnRequest.PbModelMergeFrom.wp_proof : TxnRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG) :=
  fun l t src ts =>
    (merge_joint wp_RangeMerge wp_PutMerge wp_DelRangeMerge wp_CmpMerge (txnReqSize ts + 1)).2 ts
      (Nat.lt_succ_self _) l t src

end joint

end proof

end EtcdGrove
end Perennial
