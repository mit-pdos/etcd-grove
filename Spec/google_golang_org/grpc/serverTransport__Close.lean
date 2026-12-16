/-
`t.Close(err)` (the grpc model's `model_transport.go`, `ServerTransport.Close`): the first call marks
the served connection `t` closed and closes its `done` channel under `t.mu` (`srvTransIs`,
`InvGrpcSrvConn.lean`), closes the connection, and ends the dispatched stream, if any, canceled
(`contextErr(context.Canceled)`, `closeStream`, as grpc-go's `http2Server.Close` cancels its streams;
until 2026-12-16 with `connectionError{Desc: err.Error()}`); a later call does nothing. `err` is a non-nil
error whose `Error()` returns some string (`fmt.stringMethodSpec`), as `serveStreams`' `errors.New`
(no longer called: grpc-go only logs it; the premise is kept for the statement's sake).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcSrvConn
public import Perennial.Proof.fmt.Args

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
abbrev grpc.serverTransport.Close.spec : Prop :=
  ∀ (t : Loc) (Svc : GrpcSvc GF) (Ps : Proto GF) (sc : SrvConn) (γ : SrvConnNames)
    (ei : GoInterfaceOk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ srvTransIs t Svc Ps sc γ ∗
      _root_.Perennial.fmt.stringMethodSpec ei go!"Error" }}
    (App (Val (t @!! go.GoType.PointerType google_golang_org.grpc.serverTransport.ty @!! go!"Close"))
      (Val #(interface.ok ei)))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
