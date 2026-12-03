/-
The proof of `grpc.serverTransportStream.Method`
(`Spec/google_golang_org/grpc/serverTransportStream__Method.lean`): a read of the field `method`.
-/
module

public import Spec.google_golang_org.grpc.serverTransportStream__Method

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

theorem grpc.serverTransportStream.Method.wp_proof :
    grpc.serverTransportStream.Method.spec (GF := GF) (hG := hG) := by
  intro s v dq
  wp_start as Hf
  wp_auto
  iapply HΦ
  iexact Hf

end proof

end EtcdGrove
end Perennial
