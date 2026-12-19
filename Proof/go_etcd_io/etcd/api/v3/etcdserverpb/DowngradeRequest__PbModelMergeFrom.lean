/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/DowngradeRequest__PbModelMergeFrom.lean`: the non-zero enum (`Action`) and the non-empty string (`Version`) of the frozen `src` stored,
then `src`'s unknown fields appended; `downgradeReqMergeC`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest__PbModelMergeFrom
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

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

theorem DowngradeRequest.PbModelMergeFrom.wp_proof :
    DowngradeRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold downgradeReqDecSt at Hst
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
    unfold downgradeReqDecSt
    iexists v
    iframe
    ipureintro; exact Hs
  iunfold downgradeReqRoC at Hro
  icases Hro with ⟨%Hsnn, #Hc, #Hpb, %Huf⟩
  iunfold downgradeReqCells at Hc
  icases Hc with #Hf
  iunfold downgradeReqFields at Hf
  icases Hf with ⟨#HF1, #HF2⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨se, sw, u⟩
  simp only at  Hul Huf ⊢
  -- `Action`
  wp_if_destruct
  all_goals try wp_auto
  -- `Version`
  all_goals wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl1
  all_goals wp_if_destruct
  all_goals try wp_auto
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
    unfold downgradeReqDecSt downgradeReqMergeC
    iexists _
    iframe Hl
    simp only [List.append_nil, List.nil_append]
    first
      | (have hne : ¬ se = 0 := by assumption
         simp only [hne, ↓reduceIte])
      | (simp only [show (W32 0 : w32) = 0 from rfl, ↓reduceIte])
      | (have he : se = 0 := by assumption
         simp only [he, ↓reduceIte])
      | skip
    first
      | (have hne : ¬ sw = [] := by
           have : sw.length ≠ 0 := by have := ‹sint.Z (W64 0) < sint.Z (W64 ↑sw.length)›; word
           intro h; rw [h] at this; exact this rfl
         simp only [hne, ↓reduceIte])
      | (have he : sw = [] := by
           have : sw.length = 0 := by have := ‹¬sint.Z (W64 0) < sint.Z (W64 ↑sw.length)›; word
           exact List.eq_nil_of_length_eq_zero this
         simp only [he, ↓reduceIte])
    iframe
    try (ipureintro; simp_all)

end proof

end EtcdGrove
end Perennial
