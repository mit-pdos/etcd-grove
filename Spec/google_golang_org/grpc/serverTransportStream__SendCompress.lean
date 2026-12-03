/-
`s.SendCompress()` (the grpc model's `model_transport.go`): a read of the stream `s`'s field `sendCompress`,
the compression of the responses, at whatever fraction the caller holds.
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
abbrev grpc.serverTransportStream.SendCompress.spec : Prop :=
  ∀ (s : Loc) (v : GoString) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"sendCompress" s ↦{dq} v }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.serverTransportStream.ty @!!
      go!"SendCompress")) (Val #()))
  {{ RET #v; structFieldRef google_golang_org.grpc.serverTransportStream go!"sendCompress" s ↦{dq} v }}

end spec

end EtcdGrove
end Perennial
