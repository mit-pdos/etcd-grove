/-
The proof of `jsoncodec.AppendInt` (`Net/Spec/models_lab/jsoncodec/AppendInt.lean`), over
`AppendUint`'s spec. #85, 2026-12-04.
-/
module

public import Net.Spec.models_lab.jsoncodec.AppendInt
public import Net.Spec.models_lab.jsoncodec.AppendUint

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.jsoncodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

set_option goose.wp.extras true

theorem AppendInt.wp_proof (wp_AppendUint : AppendUint.spec (GF := GF) (hG := hG)) :
    AppendInt.spec (GF := GF) (hG := hG) := by
  intro b bs x
  wp_start as ⟨Hb, Hcap⟩
  wp_auto
  wp_if_destruct
  · wp_apply wp_AppendUint $$ [$Hb $Hcap] as %b' ⟨Hb, Hcap⟩
    try wp_auto
    iapply HΦ
    iframe Hcap
    iapply (slice_pts_eq _ _ _ ?_) $$ Hb
    unfold decI64
    have h : ¬ sint.Z x < 0 := by word
    simp [h]
  · wp_apply wp_slice_literal (V := w8)
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hlsl, -⟩
    wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hb $Hcap $Hlsl] as %b2 ⟨Hb, Hcap, -⟩
    try wp_auto
    wp_apply wp_AppendUint $$ [$Hb $Hcap] as %b' ⟨Hb, Hcap⟩
    try wp_auto
    iapply HΦ
    iframe Hcap
    iapply (slice_pts_eq _ _ _ ?_) $$ Hb
    unfold decI64
    have h : sint.Z x < 0 := by word
    simp only [h, ↓reduceIte, List.append_assoc]
    first | rfl | (congr 2; bv_omega) | (simp; congr 1; bv_omega)

end proof

end models_lab.jsoncodec
end Perennial
