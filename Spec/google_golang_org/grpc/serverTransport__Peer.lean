/-
`t.Peer()` (the grpc model's `model_transport.go`): the served connection's peer, `sc.peer`
(`srvTransIs`, `InvGrpcSrvConn.lean`).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcSrvConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]

/-- See the file header. -/
abbrev grpc.serverTransport.Peer.spec : Prop :=
  ∀ (t : Loc) (Svc : GrpcSvc GF) (Ps : Proto GF) (sc : SrvConn) (γ : SrvConnNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ srvTransIs t Svc Ps sc γ }}
    (App (Val (t @!! go.GoType.PointerType google_golang_org.grpc.serverTransport.ty @!! go!"Peer"))
      (Val #()))
  {{ RET #sc.peer; True }}

end spec

end EtcdGrove
end Perennial
