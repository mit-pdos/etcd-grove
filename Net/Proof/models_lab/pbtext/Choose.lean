/-
The proof of `Net/Spec/models_lab/pbtext/Choose.lean`: the trusted model is Perennial's `internal/gomodel.Choose`; as its proof.
-/
module

public import Net.Spec.models_lab.pbtext.Choose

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

theorem Choose.wp_proof :
    Choose.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_apply wp_ArbitraryInt as %x -
  wp_end

end proof

end models_lab.pbtext
end Perennial
