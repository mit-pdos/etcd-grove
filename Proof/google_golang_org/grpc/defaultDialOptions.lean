/-
The proof of `grpc.defaultDialOptions` (`Spec/google_golang_org/grpc/defaultDialOptions.lean`).
-/
module

public import Spec.google_golang_org.grpc.defaultDialOptions

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.defaultDialOptions.wp_proof :
    grpc.defaultDialOptions.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_auto
  iapply HΦ
  ipureintro
  unfold dialOptsDefault
  simp <;> rfl

end proof

end EtcdGrove
end Perennial
