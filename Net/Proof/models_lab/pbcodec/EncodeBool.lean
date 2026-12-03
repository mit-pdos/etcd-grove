/-
The proof of `Net/Spec/models_lab/pbcodec/EncodeBool.lean`: the branch on `v`.
-/
module

public import Net.Spec.models_lab.pbcodec.EncodeBool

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

theorem EncodeBool.wp_proof : EncodeBool.spec (GF := GF) (hG := hG) := by
  intro v
  wp_start
  wp_auto
  cases v
  all_goals (wp_auto; simp only [Bool.false_eq_true, ↓reduceIte]; iapply HΦ; itrivial)

end proof

end models_lab.pbcodec
end Perennial
