/-
**`StringValue`'s grpc request model restated over the instance, is protobuf's codec, closed but for the instance's freeze law** (#81 K-a2,
step S5, 2026-12-04): `pbStringValueU_codecAt` (`StringValueCodec.lean`) with the instance's linked
contracts (`PbStringValueCodecOkLinked.lean`). A linking module; nothing imports it.
-/
module

public import Proof.google_golang_org.protobuf.types.known.wrapperspb.PbOwnFreeze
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

/-- **The unary `StringValue` request model, restated, is protobuf's codec** (given the instance's freeze
law, #37's, to come). -/
theorem pbStringValueU_codecOkE :
    (pbStringValueU (GF := GF)).CodecOkE stringValueReqEnc :=
  ProtoMsg.codecOkE_of pbStrValC_codecOk_linked pbStrValC_ownedOk_linked (pbStringValueU_codecAt (fun l c => strValOwnC_freeze l c ⊤))

/-- **The unary `StringValue` reply model, restated, is protobuf's codec** (S6; given the instance's freeze
law). -/
theorem pbStringValueRU_codecOkE :
    (pbStringValueRU (GF := GF)).CodecOkE stringValueRepEnc :=
  ProtoMsg.codecOkE_of pbStrValC_codecOk_linked pbStrValC_ownedOk_linked (pbStringValueRU_codecAt (fun l c => strValOwnC_freeze l c ⊤))

/-- **The `StringValue` stream model, restated, is protobuf's codec** (S6; no freeze law: its received
message is owned). -/
theorem pbStringValueSU_codecOkE : (pbStringValueSU (GF := GF)).CodecOkE stringValueRepEnc :=
  StreamMsg.codecOkE_of pbStrValC_codecOk_linked pbStrValC_ownedOk_linked pbStringValueSU_codecAt

end linked

-- the axioms of the check: Lean's only
#print axioms pbStringValueU_codecOkE
#print axioms pbStringValueRU_codecOkE
#print axioms pbStringValueSU_codecOkE

end EtcdGrove
end Perennial
