/-
`s.getState()` (the grpc model's `model_transport.go`): the dispatched stream `s`'s state
(`srvStreamH`, `InvGrpcSrvConn.lean`), read under `s.mu`; what it means is the stream's.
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
abbrev grpc.serverTransportStream.getState.spec : Prop :=
  ∀ (s : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ srvStreamH s }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.serverTransportStream.ty @!!
      go!"getState")) (Val #()))
  {{ (st : w32), RET #st; True }}

end spec

end EtcdGrove
end Perennial
