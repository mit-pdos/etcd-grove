/-
`s.SetContext(ctx)` (the grpc model's `model_transport.go`): a write of the stream `s`'s field `ctx`,
which the caller owns (the handler's goroutine, before the stream's other goroutines start).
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
abbrev grpc.serverTransportStream.SetContext.spec : Prop :=
  ∀ (s : Loc) (c0 c : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"ctx" s ↦ c0 }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.serverTransportStream.ty @!!
      go!"SetContext")) (Val #c))
  {{ RET #(); structFieldRef google_golang_org.grpc.serverTransportStream go!"ctx" s ↦ c }}

end spec

end EtcdGrove
end Perennial
