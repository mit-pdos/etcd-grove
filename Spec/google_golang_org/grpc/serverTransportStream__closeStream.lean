/-
`s.closeStream(err)` (the grpc model's `model_transport.go`): ends the dispatched stream `s`
(`srvStreamH`, `InvGrpcSrvConn.lean`) with the end error `err` (`srvEndErr`: a `connectionError` or a
`*status.Error`): under `s.mu`, unless the stream is already done, its state becomes `streamDone`
and `recvMsg{err: err}` is queued (the handle's law); then its context is canceled.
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
abbrev grpc.serverTransportStream.closeStream.spec : Prop :=
  ∀ (s : Loc) (err : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ srvStreamH s ∗ ⌜srvEndErr err⌝ }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.serverTransportStream.ty @!!
      go!"closeStream")) (Val #err))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
