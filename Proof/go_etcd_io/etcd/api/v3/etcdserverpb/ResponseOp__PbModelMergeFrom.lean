/-
The proofs of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/ResponseOp__PbModelMergeFrom.lean` and
`TxnResponse__PbModelMergeFrom.lean`, together (a recursive group, `etc/recursive-groups.txt`): `ResponseOp`'s
member is merged by its type's `PbModelMergeFrom` (a transaction's by `TxnResponse.PbModelMergeFrom`), in place
when the destination holds the same member, else into a new wrapper and an empty message (as `Compare`'s
oneof); `TxnResponse`'s header is merged (into a new empty one if nil) and its flag set, as `RangeResponse`'s,
each joined, and its operations cloned (merged into a new empty message by `ResponseOp.PbModelMergeFrom`) and
appended, as the request side's (`RequestOp__PbModelMergeFrom.lean`). Both triples for sources of size below `N`, by induction on
`N` (`merge_joint`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseFresh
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

/-- `ResponseOp.PbModelMergeFrom.spec` at one source content. -/
abbrev respOpMergeT (cs : RespOpC) : Prop :=
  ∀ (l : Loc) (c : RespOpC) (src : Loc),
  {{ respOpDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ respOpRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.ResponseOp.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); respOpDecSt l (if src = null then c else respOpMergeC c cs) }}

/-- `TxnResponse.PbModelMergeFrom.spec` at one source content. -/
abbrev txnRespMergeT (ts : TxnRespC) : Prop :=
  ∀ (l : Loc) (t : TxnRespC) (src : Loc),
  {{ txnRespDecSt (GF := GF) l t ∗ (⌜src = null⌝ ∨ txnRespRoC src ts) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); txnRespDecSt l (if src = null then t else txnRespMergeC t ts) }}

set_option goose.wp.extras true

/-! ## `ResponseOp` below `N + 1`, over `TxnResponse`'s below `N` -/

set_option maxHeartbeats 400000000 in
theorem respOpMerge_step
    (wp_RangeMerge : RangeResponse.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (wp_PutMerge : PutResponse.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (wp_DelRangeMerge : DeleteRangeResponse.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (N : Nat) (IH : ∀ ts : TxnRespC, txnRespSize ts < N → txnRespMergeT (GF := GF) (hG := hG) ts) :
    ∀ cs : RespOpC, respOpSize cs < N + 1 → respOpMergeT (GF := GF) (hG := hG) cs := by
  intro cs hN l c src
  rcases c with ⟨o, u⟩
  rcases cs with ⟨so, su⟩
  wp_start as ⟨Hst, Hsrc⟩
  iunfold respOpDecSt at Hst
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
    iunfold respOpDecSt
    iexists v
    iframe
  iunfold respOpRoC at Hro
  icases Hro with ⟨%Hsnn, ⟨%siv, #HsR, #HsO⟩, #Hpb, %Huf⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  simp only [decide_eq_false Hsnn]
  wp_auto
  -- the member: the type switch on `src`'s member, then on `m`'s
  wp_join iprop(∃ v1 : etcdserverpb.ResponseOp, "Hl" ∷ l ↦ v1 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
      "HO" ∷ respOpUDec v1.Response' (respOpMergeC ⟨o, u⟩ ⟨so, su⟩).resp ∗
      "Hu" ∷ v1.unknownFields' ↦* u ∗ "Hucap" ∷ ownSliceCap w8 v1.unknownFields' (DFrac.own 1)) at next
    with [Hl m src HO Hu Hucap] as ⟨%v1, Hl, m, src, HO, Hu, Hucap⟩
  rcases so with _ | (r' | r' | r' | t')
  · iunfold respOpURo at HsO
    icases HsO with %hs
    subst hs
    wp_auto
    first | wp_join_done | skip
    iexists _
    iframe Hl
    simp only [respOpMergeC]
    iframe
  · iunfold respOpURo at HsO
    icases HsO with ⟨%sw, %sq, %hs, #HsW, #HsQ⟩
    rcases hs with ⟨hs, hsw⟩
    subst hs
    ihave %hsq : ⌜sq ≠ null⌝ $$ [HsQ]
    · iunfold rangeRespRoC at HsQ
      icases HsQ with ⟨%H, -⟩
      ipureintro; exact H
    wp_auto
    simp only [decide_eq_false hsw]
    wp_auto
    rcases o with _ | (r0 | r0 | r0 | t0)
    · ihave %hiv := respOpUDec_none_elim _ $$ HO
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.RangeResponse) : IProp GF) => HZ
      ihave HQ := rangeRespDecSt_zero _ $$ HZ
      wp_apply (wp_RangeMerge _ rangeRespEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := respOpUDec_range_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [respOpMergeC, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, HW, HQ⟩ := respOpUDec_range_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      ihave ⟨%hq, HQ⟩ := rangeRespDecSt_nn _ _ $$ HQ
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      simp only [decide_eq_false hq]
      wp_auto
      wp_apply (wp_RangeMerge q r0 sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      ihave HO := respOpUDec_range_field w q _ hw $$ [$HW $HQ]
      first | wp_join_done | skip
      iexists _
      iframe Hl
      simp only [respOpMergeC, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
      rw [hiv]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := respOpUDec_put_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.RangeResponse) : IProp GF) => HZ
      ihave HQ := rangeRespDecSt_zero _ $$ HZ
      wp_apply (wp_RangeMerge _ rangeRespEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := respOpUDec_range_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [respOpMergeC, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := respOpUDec_delRange_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.RangeResponse) : IProp GF) => HZ
      ihave HQ := rangeRespDecSt_zero _ $$ HZ
      wp_apply (wp_RangeMerge _ rangeRespEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := respOpUDec_range_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [respOpMergeC, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := respOpUDec_txn_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.RangeResponse) : IProp GF) => HZ
      ihave HQ := rangeRespDecSt_zero _ $$ HZ
      wp_apply (wp_RangeMerge _ rangeRespEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := respOpUDec_range_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [respOpMergeC, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
      iframe
  · iunfold respOpURo at HsO
    icases HsO with ⟨%sw, %sq, %hs, #HsW, #HsQ⟩
    rcases hs with ⟨hs, hsw⟩
    subst hs
    ihave %hsq : ⌜sq ≠ null⌝ $$ [HsQ]
    · iunfold putRespRoC at HsQ
      icases HsQ with ⟨%H, -⟩
      ipureintro; exact H
    wp_auto
    simp only [decide_eq_false hsw]
    wp_auto
    rcases o with _ | (r0 | r0 | r0 | t0)
    · ihave %hiv := respOpUDec_none_elim _ $$ HO
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.PutResponse) : IProp GF) => HZ
      ihave HQ := putRespDecSt_zero _ $$ HZ
      wp_apply (wp_PutMerge _ putRespEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := respOpUDec_put_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [respOpMergeC, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := respOpUDec_range_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.PutResponse) : IProp GF) => HZ
      ihave HQ := putRespDecSt_zero _ $$ HZ
      wp_apply (wp_PutMerge _ putRespEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := respOpUDec_put_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [respOpMergeC, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, HW, HQ⟩ := respOpUDec_put_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      ihave ⟨%hq, HQ⟩ := putRespDecSt_nn _ _ $$ HQ
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      simp only [decide_eq_false hq]
      wp_auto
      wp_apply (wp_PutMerge q r0 sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      ihave HO := respOpUDec_put_field w q _ hw $$ [$HW $HQ]
      first | wp_join_done | skip
      iexists _
      iframe Hl
      simp only [respOpMergeC, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
      rw [hiv]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := respOpUDec_delRange_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.PutResponse) : IProp GF) => HZ
      ihave HQ := putRespDecSt_zero _ $$ HZ
      wp_apply (wp_PutMerge _ putRespEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := respOpUDec_put_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [respOpMergeC, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := respOpUDec_txn_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.PutResponse) : IProp GF) => HZ
      ihave HQ := putRespDecSt_zero _ $$ HZ
      wp_apply (wp_PutMerge _ putRespEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := respOpUDec_put_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [respOpMergeC, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
      iframe
  · iunfold respOpURo at HsO
    icases HsO with ⟨%sw, %sq, %hs, #HsW, #HsQ⟩
    rcases hs with ⟨hs, hsw⟩
    subst hs
    ihave %hsq : ⌜sq ≠ null⌝ $$ [HsQ]
    · iunfold delRangeRespRoC at HsQ
      icases HsQ with ⟨%H, -⟩
      ipureintro; exact H
    wp_auto
    simp only [decide_eq_false hsw]
    wp_auto
    rcases o with _ | (r0 | r0 | r0 | t0)
    · ihave %hiv := respOpUDec_none_elim _ $$ HO
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.DeleteRangeResponse) : IProp GF) => HZ
      ihave HQ := delRangeRespDecSt_zero _ $$ HZ
      wp_apply (wp_DelRangeMerge _ delRangeRespEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := respOpUDec_delRange_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [respOpMergeC, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := respOpUDec_range_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.DeleteRangeResponse) : IProp GF) => HZ
      ihave HQ := delRangeRespDecSt_zero _ $$ HZ
      wp_apply (wp_DelRangeMerge _ delRangeRespEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := respOpUDec_delRange_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [respOpMergeC, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := respOpUDec_put_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.DeleteRangeResponse) : IProp GF) => HZ
      ihave HQ := delRangeRespDecSt_zero _ $$ HZ
      wp_apply (wp_DelRangeMerge _ delRangeRespEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := respOpUDec_delRange_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [respOpMergeC, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, HW, HQ⟩ := respOpUDec_delRange_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      ihave ⟨%hq, HQ⟩ := delRangeRespDecSt_nn _ _ $$ HQ
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      simp only [decide_eq_false hq]
      wp_auto
      wp_apply (wp_DelRangeMerge q r0 sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      ihave HO := respOpUDec_delRange_field w q _ hw $$ [$HW $HQ]
      first | wp_join_done | skip
      iexists _
      iframe Hl
      simp only [respOpMergeC, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
      rw [hiv]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := respOpUDec_txn_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.DeleteRangeResponse) : IProp GF) => HZ
      ihave HQ := delRangeRespDecSt_zero _ $$ HZ
      wp_apply (wp_DelRangeMerge _ delRangeRespEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := respOpUDec_delRange_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [respOpMergeC, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
      iframe
  · iunfold respOpURo at HsO
    icases HsO with ⟨%sw, %sq, %hs, #HsW, #HsQ⟩
    rcases hs with ⟨hs, hsw⟩
    subst hs
    ihave %hsq : ⌜sq ≠ null⌝ $$ [HsQ]
    · rw [txnRespRoC_eq]
      icases HsQ with ⟨%H, -⟩
      ipureintro; exact H
    have hlt : txnRespSize t' < N := by
      have := msgLen_gt (txnRespSize t'); simp only [respOpSize] at hN; omega
    wp_auto
    simp only [decide_eq_false hsw]
    wp_auto
    rcases o with _ | (r0 | r0 | r0 | t0)
    · ihave %hiv := respOpUDec_none_elim _ $$ HO
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.TxnResponse) : IProp GF) => HZ
      ihave HQ := txnRespDecSt_zero _ $$ HZ
      wp_apply (IH t' hlt _ txnRespEmpty sq) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := respOpUDec_txn_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [respOpMergeC, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := respOpUDec_range_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.TxnResponse) : IProp GF) => HZ
      ihave HQ := txnRespDecSt_zero _ $$ HZ
      wp_apply (IH t' hlt _ txnRespEmpty sq) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := respOpUDec_txn_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [respOpMergeC, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := respOpUDec_put_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.TxnResponse) : IProp GF) => HZ
      ihave HQ := txnRespDecSt_zero _ $$ HZ
      wp_apply (IH t' hlt _ txnRespEmpty sq) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := respOpUDec_txn_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [respOpMergeC, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := respOpUDec_delRange_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.TxnResponse) : IProp GF) => HZ
      ihave HQ := txnRespDecSt_zero _ $$ HZ
      wp_apply (IH t' hlt _ txnRespEmpty sq) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := respOpUDec_txn_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [respOpMergeC, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
      iframe
    · ihave ⟨%w, %q, %hiv, HW, HQ⟩ := respOpUDec_txn_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      ihave ⟨%hq, HQ⟩ := txnRespDecSt_nn _ _ $$ HQ
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      simp only [decide_eq_false hq]
      wp_auto
      wp_apply (IH t' hlt q t0 sq) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      ihave HO := respOpUDec_txn_field w q _ hw $$ [$HW $HQ]
      first | wp_join_done | skip
      iexists _
      iframe Hl
      simp only [respOpMergeC, RespOpN.rangeOr, RespOpN.putOr, RespOpN.delRangeOr, RespOpN.txnOr]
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
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn), respOpDecSt_eq]
    iexists _
    iframe Hl HO
    simp only [respOpMergeC, List.append_nil]
    iframe

/-! ## `TxnResponse` below `N + 1`, over `ResponseOp`'s below `N` -/

theorem txnRespMergeC_succ (t ts : TxnRespC) : (txnRespMergeC t ts).succeeded = (ts.succeeded || t.succeeded) :=
  rfl
theorem txnRespMergeC_resps (t ts : TxnRespC) :
    (txnRespMergeC t ts).responses = t.responses ++ ts.responses := rfl
theorem txnRespMergeC_uf (t ts : TxnRespC) : (txnRespMergeC t ts).uf = t.uf ++ ts.uf := rfl

set_option maxHeartbeats 400000000 in
theorem txnRespMerge_step
    (wp_HdrMerge : ResponseHeader.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (N : Nat) (IH : ∀ cs : RespOpC, respOpSize cs < N → respOpMergeT (GF := GF) (hG := hG) cs) :
    ∀ ts : TxnRespC, txnRespSize ts < N + 1 → txnRespMergeT (GF := GF) (hG := hG) ts := by
  intro ts hN l t src
  wp_start as ⟨Hst, Hsrc⟩
  rw [txnRespDecSt_eq l t]
  icases Hst with ⟨%v, Hl, Hh, %Hs, Hrs, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    rw [txnRespDecSt_eq]
    iexists v
    iframe
    ipureintro; exact Hs
  rw [txnRespRoC_eq]
  iunfold txnRespSubs at Hro
  icases Hro with ⟨%Hsnn, ⟨%sph, %ss3, %sps3, #HsF1, #Hsh, #HsF2, #HsF3, #HsS3, #Hs30⟩, #Hpb, %Huf⟩
  ihave #Hs3 := respOpsRoC_to sps3 ts.responses $$ Hs30
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hssl3 := ownSlice_len _ _ _ $$ HsS3
  ihave %Hsll3 := BigSepL2.bigSepL2_length $$ Hs3
  simp only [decide_eq_false Hsnn]
  wp_auto
  -- `Header`, joined
  wp_join iprop("Hst" ∷ txnRespDecSt (GF := GF) l (.mk (txnRespMergeC t ts).header t.succeeded t.responses t.uf) ∗
      "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src) at next
    with [Hl m src Hh Hrs Hu Hucap] as ⟨Hst, m, src⟩
  · cases hsh : ts.header with
    | none =>
      simp only [optHdr]
      icases Hsh with %Hsn0
      subst Hsn0
      try wp_auto
      first | wp_join_done | skip
      iframe
      rw [txnRespDecSt_eq]
      iexists v
      simp only [txnRespMergeC, hsh, TxnRespC.header_mk, TxnRespC.succeeded_mk, TxnRespC.responses_mk,
        TxnRespC.uf_mk]
      iframe
      ipureintro; exact Hs
    | some sh =>
      simp only [optHdr]
      ihave %Hsnn0 : ⌜sph ≠ null⌝ $$ [Hsh]
      · iunfold hdrRoC at Hsh; icases Hsh with ⟨%H, -⟩; ipureintro; exact H
      try wp_auto
      try simp only [decide_eq_false Hsnn0, Bool.not_false]
      try wp_auto
      cases hh : t.header with
      | none =>
        simp only [optHdrDec]
        icases Hh with %Hdn
        try wp_auto
        rw [Hdn]
        try wp_auto
        ihave Hh : hdrDecSt (GF := GF) «$r0_ptr» hdrEmpty $$ [«$r0»]
        · unfold hdrDecSt
          iexists _
          iframe «$r0»
          simp only [hdrEmpty]
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          isplitr
          · iapply ownSlice_nil
          · iapply ownSliceCap_nil
        try wp_auto
        wp_apply (wp_HdrMerge «$r0_ptr» hdrEmpty sph _) $$ [Hh] as Hh
        · iframe Hh; iright; iexact Hsh
        rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
        try wp_auto
        first | wp_join_done | skip
        iframe
        rw [txnRespDecSt_eq]
        iexists _
        iframe Hl
        simp only [txnRespMergeC, hsh, hh, optHdrDec, Option.getD_none, TxnRespC.header_mk,
          TxnRespC.succeeded_mk, TxnRespC.responses_mk, TxnRespC.uf_mk]
        iframe
        try (ipureintro; first | rfl | exact Hs | simp_all)
      | some h0 =>
        simp only [optHdrDec]
        ihave ⟨%Hdnn, Hh⟩ := hdrDecSt_nn' _ _ $$ Hh
        try wp_auto
        try simp only [decide_eq_false Hdnn]
        try wp_auto
        wp_apply (wp_HdrMerge _ _ sph _) $$ [Hh] as Hh
        · iframe Hh; iright; iexact Hsh
        rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
        try wp_auto
        first | wp_join_done | skip
        iframe
        rw [txnRespDecSt_eq]
        iexists _
        iframe Hl
        simp only [txnRespMergeC, hsh, hh, optHdrDec, Option.getD_some, TxnRespC.header_mk,
          TxnRespC.succeeded_mk, TxnRespC.responses_mk, TxnRespC.uf_mk]
        iframe
        try (ipureintro; first | rfl | exact Hs | simp_all)
  -- `Succeeded`, joined
  wp_join iprop("Hst" ∷ txnRespDecSt (GF := GF) l
        (.mk (txnRespMergeC t ts).header (txnRespMergeC t ts).succeeded t.responses t.uf) ∗
      "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src) at next
    with [Hst m src] as ⟨Hst, m, src⟩
  · rw [txnRespMergeC_succ]
    cases hsb : ts.succeeded
    · try wp_auto
      first | wp_join_done | skip
      all_goals (simp only [Bool.false_or]; iframe)
    · iunfold txnRespDecSt at Hst
      icases Hst with ⟨%v2, Hl, Hh, %Hs2, Hrs, Hu, Hucap⟩
      try wp_auto
      first | wp_join_done | skip
      iframe
      simp only [Bool.true_or]
      iunfold txnRespDecSt
      iexists _
      iframe
      try (ipureintro; first | rfl | simp_all)
  -- `Responses`
  ihave HI : (∃ (j : Nat) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "e" ∷ e_ptr ↦ ev ∗
      "Hst" ∷ txnRespDecSt (GF := GF) l (.mk (txnRespMergeC t ts).header (txnRespMergeC t ts).succeeded
        (t.responses ++ ts.responses.take j) t.uf) ∗ "%Hj" ∷ ⌜j ≤ ts.responses.length⌝ : IProp GF) $$ [i e Hst]
  · iexists 0, _
    simp only [List.take_zero, List.append_nil]
    iframe
    ipureintro; omega
  wp_for HI
  by_cases hj : j < ts.responses.length
  · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss3.len Hssl3.2 (by omega)
    try simp only [decide_eq_true hc, ↓reduceIte]
    try simp only [_root_.decide_true, ↓reduceIte]
    wp_auto
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    obtain ⟨p, hp⟩ : ∃ p, sps3[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨en, hen⟩ : ∃ en, ts.responses[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
    ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => respOpRoC (GF := GF) a b) hp hen $$ Hs3
    ihave %Hpn : ⌜p ≠ null⌝ $$ [Hx]
    · rw [respOpRoC_eq]
      icases Hx with ⟨%H, -⟩; ipureintro; exact H
    have hlt : respOpSize en < N :=
      txnRespSz_elem_lt ts.responses j en hen (txnRespSize ts) N (by rw [txnRespSize_eq]; omega) hN
    wp_apply (wp_load_slice_index (V := Loc) ss3 (sint.Z (W64 (j : Int))) sps3 DFrac.discard p h0) as -
    · isplitr
      · iexact HsS3
      ipureintro; rw [hsj]; exact hp
    try wp_auto
    irename : («$r0_ptr» ↦ (zero_val etcdserverpb.ResponseOp) : IProp GF) => HZ
    ihave Hcs := respOpDecSt_zero _ $$ HZ
    try wp_auto
    wp_apply (IH en hlt «$r0_ptr» respOpEmpty p) $$ [Hcs] as Hcs
    · iframe Hcs; iright; iexact Hx
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hpn), respOpMergeC_empty]
    try wp_auto
    iunfold txnRespDecSt at Hst
    icases Hst with ⟨%v1, Hl, Hh, %Hs1, ⟨%ps3, Hps, Hpscap, Hbig⟩, Hu, Hucap⟩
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
    · iunfold txnRespDecSt
      iexists _
      iframe Hl Hu Hucap Hh
      isplitr
      · ipureintro; exact Hs1
      iexists (ps3 ++ [«$r0_ptr»])
      iframe Hps Hpscap
      iapply respOpsDecSt_of
      ihave Hbig := respOpsDecSt_to _ _ $$ Hbig
      rw [List.take_add_one, hen]
      simp only [Option.toList_some, ← List.append_assoc]
      iapply BigSepL2.bigSepL2_snoc.2
      iframe
    ipureintro; omega
  have hc := rangeIdx_end j ss3.len Hssl3.2 (by omega) (by omega)
  simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
  have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
  try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
  have hjl : j = ts.responses.length := by omega
  subst hjl
  rw [List.take_length]
  iclear i e
  try wp_auto
  -- the unknown fields
  iunfold txnRespDecSt at Hst
  icases Hst with ⟨%v1, Hl, Hh, %Hs1, Hrs, Hu, Hucap⟩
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
    rw [txnRespDecSt_eq l (txnRespMergeC t ts)]
    simp only [txnRespMergeC_resps, txnRespMergeC_uf]
    try rw [hu0, List.append_nil]
    iexists _
    iframe
    try (ipureintro; first | rfl | exact Hs1 | simp_all)

/-! ## The group, by induction on the source's size -/

section joint
variable
    (wp_RangeMerge : RangeResponse.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (wp_PutMerge : PutResponse.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (wp_DelRangeMerge : DeleteRangeResponse.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (wp_HdrMerge : ResponseHeader.PbModelMergeFrom.spec (GF := GF) (hG := hG))

include wp_RangeMerge wp_PutMerge wp_DelRangeMerge wp_HdrMerge in
/-- **Both triples, for sources of size below `N`** (by induction on `N`). -/
private theorem merge_joint : ∀ N : Nat,
    (∀ cs : RespOpC, respOpSize cs < N → respOpMergeT (GF := GF) (hG := hG) cs) ∧
    (∀ ts : TxnRespC, txnRespSize ts < N → txnRespMergeT (GF := GF) (hG := hG) ts)
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | N + 1 =>
    ⟨respOpMerge_step wp_RangeMerge wp_PutMerge wp_DelRangeMerge N (merge_joint N).2,
     txnRespMerge_step wp_HdrMerge N (merge_joint N).1⟩

include wp_RangeMerge wp_PutMerge wp_DelRangeMerge wp_HdrMerge in
theorem ResponseOp.PbModelMergeFrom.wp_proof : ResponseOp.PbModelMergeFrom.spec (GF := GF) (hG := hG) :=
  fun l c src cs =>
    (merge_joint wp_RangeMerge wp_PutMerge wp_DelRangeMerge wp_HdrMerge (respOpSize cs + 1)).1 cs
      (Nat.lt_succ_self _) l c src

include wp_RangeMerge wp_PutMerge wp_DelRangeMerge wp_HdrMerge in
theorem TxnResponse.PbModelMergeFrom.wp_proof : TxnResponse.PbModelMergeFrom.spec (GF := GF) (hG := hG) :=
  fun l t src ts =>
    (merge_joint wp_RangeMerge wp_PutMerge wp_DelRangeMerge wp_HdrMerge (txnRespSize ts + 1)).2 ts
      (Nat.lt_succ_self _) l t src

end joint

end proof

end EtcdGrove
end Perennial
