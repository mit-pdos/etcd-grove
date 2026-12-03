/-
The proof of `grpc.serverTransportStream.RecvCompress`
(`Spec/google_golang_org/grpc/serverTransportStream__RecvCompress.lean`): a read of the field `recvCompress`.
-/
module

public import Spec.google_golang_org.grpc.serverTransportStream__RecvCompress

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

theorem grpc.serverTransportStream.RecvCompress.wp_proof :
    grpc.serverTransportStream.RecvCompress.spec (GF := GF) (hG := hG) := by
  intro s v dq
  wp_start as Hf
  wp_auto
  iapply HΦ
  iexact Hf

end proof

end EtcdGrove
end Perennial
