/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/Member__PbModelMergeFrom.lean`: the frozen `src`'s non-zero
`ID`, non-empty `Name` (as `AuthRoleAddRequest`'s) and true `IsLearner` stored, its `PeerURLs` and `ClientURLs`
appended (unless nil: `wp_slice_append`, the strings shared), then `src`'s unknown fields appended;
`memberMergeC`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelMergeFrom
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

set_option maxHeartbeats 40000000 in
theorem Member.PbModelMergeFrom.wp_proof :
    Member.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold memberDecSt at Hst
  icases Hst with ⟨%v, Hl, %Hs, HB1, HB1c, HB2, HB2c, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold memberDecSt
    iexists v
    iframe
    ipureintro; exact Hs
  iunfold memberRoC at Hro
  icases Hro with ⟨%Hsnn, #Hc, #Hpb, %Huf⟩
  iunfold memberCells at Hc
  icases Hc with ⟨%s1, %s2, #Hf, #HS1, #HS2⟩
  iunfold memberFields at Hf
  icases Hf with ⟨#HF1, #HF2, #HF3, #HF4, #HF5⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS1
  ihave %Hsl2 := ownSlice_len _ _ _ $$ HS2
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨x, e, se, se2, bl, u⟩
  simp only at Hul Huf Hsl Hsl2 ⊢
  -- `ID`
  wp_if_destruct
  all_goals try wp_auto
  -- `Name`
  all_goals wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
  all_goals wp_if_destruct
  all_goals try wp_auto
  -- `PeerURLs`: appended unless nil
  all_goals wp_if_destruct
  all_goals try wp_auto
  all_goals first
    | (wp_apply wp_slice_append $$ [$HB1 $HB1c $HS1] as %i' ⟨HB1, HB1c, -⟩)
    | (have hs0 : se = [] := by
         apply List.eq_nil_of_length_eq_zero
         rw [Hsl.1]
         first | rfl | simp | word | simp_all
       subst hs0)
  all_goals try wp_auto
  -- `ClientURLs`: appended unless nil
  all_goals wp_if_destruct
  all_goals try wp_auto
  all_goals first
    | (wp_apply wp_slice_append $$ [$HB2 $HB2c $HS2] as %i' ⟨HB2, HB2c, -⟩)
    | (have hs0 : se2 = [] := by
         apply List.eq_nil_of_length_eq_zero
         rw [Hsl2.1]
         first | rfl | simp | word | simp_all
       subst hs0)
  all_goals try wp_auto
  -- `IsLearner`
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
    unfold memberDecSt memberMergeC
    iexists _
    iframe Hl
    simp only [List.append_nil, List.nil_append]
    first
      | (have hne : ¬ e = [] := by
           have : e.length ≠ 0 := by have := ‹sint.Z (W64 0) < sint.Z (W64 ↑e.length)›; word
           intro h; rw [h] at this; exact this rfl
         simp only [hne, ↓reduceIte])
      | (have he : e = [] := by
           have : e.length = 0 := by have := ‹¬sint.Z (W64 0) < sint.Z (W64 ↑e.length)›; word
           exact List.eq_nil_of_length_eq_zero this
         simp only [he, ↓reduceIte])
    iframe
    try (ipureintro; simp_all)

end proof

end EtcdGrove
end Perennial
