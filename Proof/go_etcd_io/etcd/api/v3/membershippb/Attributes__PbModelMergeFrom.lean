/-
The proof of `Spec/go_etcd_io/etcd/api/v3/membershippb/Attributes__PbModelMergeFrom.lean`: the frozen `src`'s non-empty
`Name` stored, its `ClientUrls` appended unless nil, then its unknown fields appended; `attrsMergeC`.
(`etcdserverpb.Member`'s proof without the `ID`, `ClientURLs` and `IsLearner` blocks.)
-/
module

public import Spec.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelMergeFrom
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
variable [package_sem : go_etcd_io.etcd.api.v3.membershippb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 40000000 in
theorem Attributes.PbModelMergeFrom.wp_proof :
    Attributes.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold attrsDecSt at Hst
  icases Hst with ⟨%v, Hl, %Hs, HB1, HB1c, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold attrsDecSt
    iexists v
    iframe
    ipureintro; exact Hs
  iunfold attrsRoC at Hro
  icases Hro with ⟨%Hsnn, #Hc, #Hpb, %Huf⟩
  iunfold attrsCells at Hc
  icases Hc with ⟨%s1, #Hf, #HS1⟩
  iunfold attrsFields at Hf
  icases Hf with ⟨#HF2, #HF3⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS1
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨e, se, u⟩
  simp only at Hul Huf Hsl ⊢
  -- `Name`
  all_goals wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
  all_goals wp_if_destruct
  all_goals try wp_auto
  -- `ClientUrls`: appended unless nil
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
    unfold attrsDecSt attrsMergeC
    iexists _
    iframe Hl
    simp only [List.append_nil]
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
