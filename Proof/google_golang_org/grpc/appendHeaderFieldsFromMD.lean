/-
The proof of `grpc.appendHeaderFieldsFromMD` (`Spec/google_golang_org/grpc/appendHeaderFieldsFromMD.lean`):
the range over the nil map runs no iteration.
-/
module

public import Spec.google_golang_org.grpc.appendHeaderFieldsFromMD

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.appendHeaderFieldsFromMD.wp_proof :
    grpc.appendHeaderFieldsFromMD.spec (GF := GF) (hG := hG) := by
  intro hf
  wp_start
  wp_auto
  wp_func_lits
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
