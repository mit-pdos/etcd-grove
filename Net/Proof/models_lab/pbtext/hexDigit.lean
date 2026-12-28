/-
The proof of `Net/Spec/models_lab/pbtext/hexDigit.lean`.
-/
module

public import Net.Spec.models_lab.pbtext.hexDigit

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.pbtext

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.pbtext.Assumptions]

set_option goose.wp.extras true

theorem hexDigit.wp_proof :
    hexDigit.spec (GF := GF) (hG := hG) := by
  intro d
  wp_start
  wp_auto
  wp_if_destruct
  · iapply HΦ; itrivial
  · iapply HΦ; itrivial

end proof

end models_lab.pbtext
end Perennial
