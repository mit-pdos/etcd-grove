/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/WatchProgressRequest__PbModelMergeFrom.lean`: `src`'s unknown fields appended (the type has no
field); `watchProgressReqMergeC`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchProgressRequest__PbModelMergeFrom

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

theorem WatchProgressRequest.PbModelMergeFrom.wp_proof :
    WatchProgressRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold watchProgressReqDecSt at Hst
  icases Hst with ⟨%v, Hl, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold watchProgressReqDecSt
    iexists v
    iframe
  iunfold watchProgressReqRoC at Hro
  icases Hro with ⟨%Hsnn, #Hc, #Hpb, %Huf⟩
  iunfold watchProgressReqCells at Hc
  icases Hc with #Hf
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨u⟩
  simp only at  Hul Huf ⊢
  -- the unknown fields
  wp_if_destruct
  all_goals first
    | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
    | (have hu0 : u = [] := by
         apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
       subst hu0)
  -- the merged message
  all_goals
    iapply HΦ
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
    unfold watchProgressReqDecSt watchProgressReqMergeC
    iexists _
    iframe Hl
    simp only [List.append_nil, List.nil_append]
    iframe
    try (ipureintro; simp_all)

end proof

end EtcdGrove
end Perennial
