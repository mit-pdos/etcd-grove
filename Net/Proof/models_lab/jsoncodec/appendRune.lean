/-
The proof of `jsoncodec.appendRune` (`Net/Spec/models_lab/jsoncodec/appendRune.lean`).
-/
module

public import Net.Spec.models_lab.jsoncodec.appendRune
public import Net.Proof.models_lab.jsoncodec.DecBase
public import Net.Proof.models_lab.jsoncodec.ScanString

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.jsoncodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

set_option goose.wp.extras true

set_option hygiene false in
/-- Append the slice literal the Go code builds, then return it. -/
local macro "app_lit" : tactic => `(tactic| (
  wp_apply wp_slice_literal (V := w8)
  isplitr
  · ipureintro; rfl
  iintro %lsl ⟨Hlsl, -⟩
  wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hb $Hcap $Hlsl] as %o' ⟨Hb, Hcap, -⟩
  try wp_auto
  iapply HΦ
  iframe Hcap
  iapply (slice_pts_eq _ _ _ ?_) $$ Hb))

theorem appendRune.wp_proof : appendRune.spec (GF := GF) (hG := hG) := by
  intro out os r
  wp_start as ⟨Hb, Hcap⟩
  wp_auto
  wp_if_destruct
  · app_lit
    unfold encR; simp only [Hif, ↓reduceIte]
  wp_if_destruct
  · app_lit
    unfold encR; simp only [Hif, ↓reduceIte]
  wp_if_destruct
  · app_lit
    unfold encR; simp only [Hif, ↓reduceIte]
  · app_lit
    unfold encR; simp only [Hif, ↓reduceIte]

end proof

end models_lab.jsoncodec
end Perennial
