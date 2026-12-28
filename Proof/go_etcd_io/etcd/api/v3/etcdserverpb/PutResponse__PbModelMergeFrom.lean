/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/PutResponse__PbModelMergeFrom.lean`: each present
sub-message of the frozen `src` merged into the destination's (allocated empty if nil) by its
`PbModelMergeFrom`, then `src`'s unknown fields appended; `putRespMergeC`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelMergeFrom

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
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]

theorem hdrDecSt_nn2 (p : Loc) (h : HdrC) : hdrDecSt (GF := GF) p h ⊢ ⌜p ≠ null⌝ ∗ hdrDecSt p h := by
  unfold hdrDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

theorem kvDecSt_nn2 (p : Loc) (k : KvC) : kvDecSt (GF := GF) p k ⊢ ⌜p ≠ null⌝ ∗ kvDecSt p k := by
  unfold kvDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem PutResponse.PbModelMergeFrom.wp_proof
    (wp_HdrMerge : ResponseHeader.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (wp_KvMerge : mvccpb.KeyValue.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    PutResponse.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold putRespDecSt at Hst
  icases Hst with ⟨%v, Hl, Hh, Hk, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold putRespDecSt
    iexists v
    iframe
  iunfold putRespRoC at Hro
  icases Hro with ⟨%Hsnn, #Hsubs, #Hpb, %Huf⟩
  iunfold putRespSubs at Hsubs
  icases Hsubs with ⟨%sph, %spk, #HsH, #HsP, #Hsh, #Hsk⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨_ | sh, _ | sk, u⟩
  all_goals rcases c with ⟨_ | h0, _ | k0, cu⟩
  all_goals simp only [optHdr, optKv, optHdrDec, optKvDec] at Hul Huf ⊢
  -- `Header`
  all_goals first
    | (icases Hsh with %Hsn0
       subst Hsn0
       try wp_auto)
    | (ihave %Hsnn0 : ⌜sph ≠ null⌝ $$ [Hsh]
       · iunfold hdrRoC at Hsh; icases Hsh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hsnn0, Bool.not_false]
       try wp_auto
       first
         | (icases Hh with %Hdn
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
            try wp_auto)
         | (ihave ⟨%Hdnn, Hh⟩ := hdrDecSt_nn2 _ _ $$ Hh
            try wp_auto
            try simp only [decide_eq_false Hdnn]
            try wp_auto
            wp_apply (wp_HdrMerge _ _ sph _) $$ [Hh] as Hh
            · iframe Hh; iright; iexact Hsh
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
            try wp_auto))
  -- `PrevKv`
  all_goals first
    | (icases Hsk with %Hsn0
       subst Hsn0
       try wp_auto)
    | (ihave %Hsnn0 : ⌜spk ≠ null⌝ $$ [Hsk]
       · iunfold kvRoC at Hsk; icases Hsk with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hsnn0, Bool.not_false]
       try wp_auto
       first
         | (icases Hk with %Hdn
            try wp_auto
            rw [Hdn]
            try wp_auto
            ihave Hk : kvDecSt (GF := GF) «$r0_ptr» kvEmpty $$ [«$r0»]
            · unfold kvDecSt
              iexists _
              iframe «$r0»
              simp only [kvEmpty]
              isplitr
              · iapply ownSlice_nil
              isplitr
              · iapply ownSlice_nil
              isplitr
              · ipureintro; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
              isplitr
              · iapply ownSlice_nil
              isplitr
              · iapply ownSliceCap_nil
              · iapply ownSliceCap_nil
            try wp_auto
            wp_apply (wp_KvMerge «$r0_ptr» kvEmpty spk _) $$ [Hk] as Hk
            · iframe Hk; iright; iexact Hsk
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
            try wp_auto)
         | (ihave ⟨%Hdnn, Hk⟩ := kvDecSt_nn2 _ _ $$ Hk
            try wp_auto
            try simp only [decide_eq_false Hdnn]
            try wp_auto
            wp_apply (wp_KvMerge _ _ spk _) $$ [Hk] as Hk
            · iframe Hk; iright; iexact Hsk
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
            try wp_auto))
  -- the unknown fields
  all_goals wp_if_destruct
  all_goals first
    | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
    | (have hu0 : u = [] := by
         apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
       subst hu0)
  -- the merged message
  all_goals
    iapply HΦ
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
    unfold putRespDecSt putRespMergeC
    iexists _
    iframe Hl
    simp only [optHdrDec, optKvDec, Option.getD_none, Option.getD_some, List.append_nil]
    iframe

end proof

end EtcdGrove
end Perennial
