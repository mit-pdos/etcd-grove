/-
`t.Drain(debugData)` (the grpc model's `model_transport.go`, GracefulStop's GOAWAY): sets the served
connection `t`'s `draining` under `t.mu` (`srvTransIs`, `InvGrpcSrvConn.lean`), so that a stream not
yet dispatched is refused.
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
abbrev grpc.serverTransport.Drain.spec : Prop :=
  ∀ (t : Loc) (Svc : GrpcSvc GF) (Ps : Proto GF) (sc : SrvConn) (γ : SrvConnNames) (dd : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ srvTransIs t Svc Ps sc γ }}
    (App (Val (t @!! go.GoType.PointerType google_golang_org.grpc.serverTransport.ty @!! go!"Drain"))
      (Val #dd))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
