/-
**grpc may use `StringValue`'s models** (K-a2, 2026-12-28): each is protobuf's codec, over the instance's linked
contracts (`PbStringValueCodecOkLinked.lean`) and the models' bridges. Until then four registration axioms. A
linking module: gRPC's robustness driver's `Link` passes `pbStringValueUnaryOk_holds` and
`pbStringValueStreamOk_holds` to its proofs.
-/
module

public import Proof.google_golang_org.grpc.PbgenTys
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.StringValueCodec
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.StringValueReplyCodec
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.PbStringValueCodecOkLinked

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.protobuf.types.known EtcdPb WrappersPb

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.protobuf.types.known.wrapperspb.Assumptions]
variable [proto_sem : google_golang_org.protobuf.proto.Assumptions]
variable [models_lab.pbcodec.Assumptions]

/-- **grpc may use `pbStringValueT` for a `StringValue`** request: it is protobuf's codec. -/
theorem pbStringValueT_reqOk : grpcReqOk (pbStringValueT (GF := GF)) :=
  .of_exact pbStrValC pbStrValO (pbgen_wrapperspb_StringValue wrapperspb.StringValue.ty.eq_1) pbStringValueT_reqSat.1
    pbStrValC_codecOk_linked pbStrValC_ownedOk_linked pbStrValC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE pbStringValue_codecAt)

/-- **grpc may use `pbStringValueRT` for a `StringValue`** reply: it is protobuf's codec. -/
theorem pbStringValueRT_repOk : grpcRepOk (pbStringValueRT (GF := GF)) :=
  .of_exact pbStrValC pbStrValO (pbgen_wrapperspb_StringValue wrapperspb.StringValue.ty.eq_1) pbStringValueRT_repSat.1
    pbStrValC_codecOk_linked pbStrValC_ownedOk_linked pbStrValC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE pbStringValueR_codecAt)

/-- **grpc may use `pbStringValueST` for a `StringValue`** a stream carries to the server: it is protobuf's codec. -/
theorem pbStringValueST_reqOk : streamReqOk (pbStringValueST (GF := GF)) :=
  .of_exact pbStrValC pbStrValO (pbgen_wrapperspb_StringValue wrapperspb.StringValue.ty.eq_1) pbStringValueST_reqSat.1
    pbStrValC_codecOk_linked pbStrValC_ownedOk_linked pbStrValC_exactOk_linked
    (StreamMsg.codecAtW_of_codecAtE pbStringValueS_codecAt)

/-- **grpc may use `pbStringValueST` for a `StringValue`** a stream carries to the client: it is protobuf's codec. -/
theorem pbStringValueST_repOk : streamRepOk (pbStringValueST (GF := GF)) :=
  .of_exact pbStrValC pbStrValO (pbgen_wrapperspb_StringValue wrapperspb.StringValue.ty.eq_1) pbStringValueST_repSat.1
    pbStrValC_codecOk_linked pbStrValC_ownedOk_linked pbStrValC_exactOk_linked
    (StreamMsg.codecAtW_of_codecAtE pbStringValueS_codecAt)

theorem pbStringValueUnaryOk_holds : pbStringValueUnaryOk (GF := GF) :=
  ⟨pbStringValueT_reqOk, pbStringValueRT_repOk⟩

theorem pbStringValueStreamOk_holds : pbStringValueStreamOk (GF := GF) :=
  ⟨pbStringValueST_reqOk, pbStringValueST_repOk⟩

end linked

-- the axioms of the checks: Lean's only
#print axioms pbStringValueUnaryOk_holds
#print axioms pbStringValueStreamOk_holds

end EtcdGrove
end Perennial
