/-
**`StringValue`'s grpc request model (with the switch's `send`) is protobuf's codec, closed** (#81 K-a2,
step S5, 2026-12-04): `pbStringValueU_codecAt` (`StringValueCodec.lean`) with the instance's linked
contracts (`PbStringValueCodecOkLinked.lean`). A linking module; nothing imports it.
-/
module

public import Proof.google_golang_org.protobuf.types.known.wrapperspb.StringValueCodec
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

/-- **The unary `StringValue` request model (with the switch's `send`) is protobuf's codec.** -/
theorem pbStringValueU_codecOkE : (pbStringValueU (GF := GF)).CodecOkE stringValueReqEnc :=
  ProtoMsg.codecOkE_of pbStrValC_codecOk_linked pbStrValC_ownedOk_linked pbStringValueU_codecAt

end linked

-- the axioms of the check: Lean's only
#print axioms pbStringValueU_codecOkE

end EtcdGrove
end Perennial
