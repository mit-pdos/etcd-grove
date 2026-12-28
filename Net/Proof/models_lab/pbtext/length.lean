/-
The proof of `Net/Spec/models_lab/pbtext/length.lean`.
-/
module

public import Net.Spec.models_lab.pbtext.length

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

theorem length.wp_proof :
    length.spec (GF := GF) (hG := hG) := by
  intro n ok
  wp_start
  wp_auto
  cases ok
  all_goals
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    itrivial

end proof

end models_lab.pbtext
end Perennial
