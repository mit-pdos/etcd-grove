/-
The proof of `jsoncodec.FoldEq` (`Net/Spec/models_lab/jsoncodec/FoldEq.lean`), over Perennial's
`strings.EqualFold.spec`.
-/
module

public import Net.Spec.models_lab.jsoncodec.FoldEq

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.jsoncodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

set_option goose.wp.extras true

theorem FoldEq.wp_proof (wp_EqualFold : strings.EqualFold.spec (GF := GF) (hG := hG)) :
    FoldEq.spec (GF := GF) (hG := hG) := by
  intro k name
  wp_start as #Hs
  try wp_auto
  wp_apply wp_EqualFold with %r %Hr
  try wp_auto
  iapply HΦ
  ipureintro
  exact Hr
end proof

end models_lab.jsoncodec
end Perennial
