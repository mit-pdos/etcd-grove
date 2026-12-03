/-
The proof of `Net/Spec/models_lab/pbcodec/ValidString.lean`: the string converted to a slice, then `ValidUTF8`.
-/
module

public import Net.Spec.models_lab.pbcodec.ValidString
public import Net.Spec.models_lab.pbcodec.ValidUTF8

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.pbcodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

theorem ValidString.wp_proof (wp_ValidUTF8 : ValidUTF8.spec (GF := GF) (hG := hG)) :
    ValidString.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start
  wp_auto
  wp_apply wp_string_to_bytes as %sl ⟨Hsl, -⟩
  wp_apply wp_ValidUTF8 $$ Hsl as Hsl
  (try wp_auto)
  iapply HΦ
  iframe

end proof

end models_lab.pbcodec
end Perennial
