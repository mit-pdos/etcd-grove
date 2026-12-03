/-
`s.HeaderWireLength()` (the grpc model's `model_transport.go`): a read of the stream `s`'s field `headerWireLength`,
the header block's wire length (the model's choice), at whatever fraction the caller holds.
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
abbrev grpc.serverTransportStream.HeaderWireLength.spec : Prop :=
  ∀ (s : Loc) (v : w64) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"headerWireLength" s ↦{dq} v }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.serverTransportStream.ty @!!
      go!"HeaderWireLength")) (Val #()))
  {{ RET #v; structFieldRef google_golang_org.grpc.serverTransportStream go!"headerWireLength" s ↦{dq} v }}

end spec

end EtcdGrove
end Perennial
