/-
`s.ContentSubtype()` (the grpc model's `model_transport.go`): a read of the stream `s`'s field `contentSubtype`,
the content subtype of the request's `content-type`, at whatever fraction the caller holds.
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
abbrev grpc.serverTransportStream.ContentSubtype.spec : Prop :=
  ∀ (s : Loc) (v : GoString) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"contentSubtype" s ↦{dq} v }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.serverTransportStream.ty @!!
      go!"ContentSubtype")) (Val #()))
  {{ RET #v; structFieldRef google_golang_org.grpc.serverTransportStream go!"contentSubtype" s ↦{dq} v }}

end spec

end EtcdGrove
end Perennial
