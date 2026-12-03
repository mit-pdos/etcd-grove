/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/ResponseHeader__PbModelMergeFrom.lean`: each non-zero
field of the frozen `src` stored, then `src`'s unknown fields appended; `hdrMergeC`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelMergeFrom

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
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 20000000 in
theorem ResponseHeader.PbModelMergeFrom.wp_proof :
    ResponseHeader.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold hdrDecSt at Hst
  icases Hst with ⟨%v, Hl, %Hs, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold hdrDecSt
    iexists v
    iframe
    ipureintro; exact Hs
  iunfold hdrRoC at Hro
  icases Hro with ⟨%Hsnn, #Hc, #Hpb, %Huf⟩
  iunfold hdrCells at Hc
  iunfold hdrFields at Hc
  icases Hc with ⟨#H1, #H2, #H3, #H4, #H5⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨x1, x2, x3, x4, x5, u⟩
  simp only at Hul Huf ⊢
  all_goals wp_if_destruct
  all_goals wp_if_destruct
  all_goals wp_if_destruct
  all_goals wp_if_destruct
  all_goals wp_if_destruct
  all_goals wp_if_destruct
  all_goals first
    | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
    | (have hu0 : u = [] := by
         apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
       subst hu0)
  all_goals
    iapply HΦ
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
    unfold hdrDecSt hdrMergeC
    iexists _
    iframe Hl
    simp only [List.append_nil, List.nil_append]
    try (have hx1 : ¬ x1 = 0 := by assumption
         rw [if_neg hx1])
    try (have hx2 : ¬ x2 = 0 := by assumption
         rw [if_neg hx2])
    try (have hx3 : ¬ x3 = 0 := by assumption
         rw [if_neg hx3])
    try (have hx4 : ¬ x4 = 0 := by assumption
         rw [if_neg hx4])
    try (have hx5 : ¬ x5 = 0 := by assumption
         rw [if_neg hx5])
    try simp only [show (W64 0 : w64) = 0 from rfl, ite_true]
    iframe
    ipureintro
    simp_all

end proof

end EtcdGrove
end Perennial
