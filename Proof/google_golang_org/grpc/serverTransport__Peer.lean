/-
The proof of `grpc.serverTransport.Peer` (`Spec/google_golang_org/grpc/serverTransport__Peer.lean`):
a read of the read-only field `peer`.
-/
module

public import Spec.google_golang_org.grpc.serverTransport__Peer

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

theorem grpc.serverTransport.Peer.wp_proof :
    grpc.serverTransport.Peer.spec (GF := GF) (hG := hG) := by
  intro t Svc Ps sc γ
  wp_start as #Ht
  iunfold srvTransIs at Ht
  icases Ht with ⟨%dch, %γd, -, -, -, #Hpeer, -⟩
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
