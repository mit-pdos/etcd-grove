/-
**`PbCodecOk` and `PbOwnedOk` at `wrapperspb.StringValue`, closed** (#37 S4.3, 2026-12-04, pb37-h-s43p: QuePaxa's `DecideResponse.ClientBatch.SingleMessage` files renamed, themselves `etcdserverpb.AuthRoleAddRequest`'s):
`pbStrValC_codecOk` and `pbStrValC_ownedOk` (`PbStringValueCodecOk.lean`) applied to the proofs of
`StringValue`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`StringValue`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.PbStringValueCodecOk
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.PbStringValueMarshalFailOk
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelSize
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelAppend
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelIsInit
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelIsNil
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelDecodeField
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelDecode
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelUnmarshal
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelMergeFrom
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelClone
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelReset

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
-- (unlike etcd's message packages, `wrapperspb` imports neither grpc nor `proto`: `PbCodecOk`'s
-- `typeSetContains` clauses need `proto`'s interface types' assumptions directly)
variable [proto_sem : google_golang_org.protobuf.proto.Assumptions]
variable [models_lab.pbcodec.Assumptions]

theorem StringValue.wp_PbModelSize : StringValue.PbModelSize.spec (GF := GF) (hG := hG) :=
  StringValue.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem StringValue.wp_PbModelSizeOwned : StringValue.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  StringValue.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem StringValue.wp_PbModelAppend : StringValue.PbModelAppend.spec (GF := GF) (hG := hG) :=
  StringValue.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

theorem StringValue.wp_PbModelDecodeField : StringValue.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  StringValue.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp

theorem StringValue.wp_PbModelDecode : StringValue.PbModelDecode.spec (GF := GF) (hG := hG) :=
  StringValue.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp StringValue.wp_PbModelDecodeField

theorem StringValue.wp_PbModelUnmarshal : StringValue.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  StringValue.PbModelUnmarshal.wp_proof StringValue.wp_PbModelDecode

theorem StringValue.wp_PbModelClone : StringValue.PbModelClone.spec (GF := GF) (hG := hG) :=
  StringValue.PbModelClone.wp_proof StringValue.PbModelMergeFrom.wp_proof

/-- **`wrapperspb.StringValue`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbStrValC_codecOk_linked : PbCodecOk (pbStrValC (GF := GF)) :=
  pbStrValC_codecOk StringValue.wp_PbModelSize StringValue.wp_PbModelAppend
    StringValue.PbModelIsInit.wp_proof StringValue.PbModelIsNil.wp_proof StringValue.wp_PbModelUnmarshal
    StringValue.wp_PbModelClone

/-- **`wrapperspb.StringValue`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbStrValC_ownedOk_linked : PbOwnedOk (pbStrValC (GF := GF)) pbStrValO :=
  pbStrValC_ownedOk StringValue.wp_PbModelSizeOwned StringValue.wp_PbModelAppend
    StringValue.PbModelIsInit.wp_proof StringValue.PbModelIsNil.wp_proof StringValue.wp_PbModelUnmarshal
    StringValue.PbModelReset.wp_proof

theorem StringValue.wp_PbModelAppendFail : StringValue.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  StringValue.PbModelAppend.wp_proofFail models_lab.pbcodec.AppendTag.wp
    models_lab.pbcodec.AppendString.wp models_lab.pbcodec.ValidString.wp

/-- **`wrapperspb.StringValue`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`), over its methods' linked proofs. -/
theorem pbStrValC_marshalFailOk_linked : PbMarshalFailOk (pbStrValC (GF := GF)) pbStrValO :=
  pbStrValC_marshalFailOk StringValue.wp_PbModelSize StringValue.wp_PbModelAppendFail
    StringValue.PbModelIsInit.wp_proof

/-- **`wrapperspb.StringValue`'s generated marshal writes the content's encoding at every size** (`PbExactOk`),
over the linked proofs. -/
theorem pbStrValC_exactOk_linked : PbExactOk (pbStrValC (GF := GF)) pbStrValO
    (fun c => (pbStrValC (GF := GF)).data.marshals ((pbStrValC (GF := GF)).data.modelOf c)) :=
  pbStrValC_exactOk StringValue.wp_PbModelSize StringValue.wp_PbModelSizeOwned StringValue.wp_PbModelAppend
    StringValue.wp_PbModelAppendFail

end linked

-- the axioms of the checks: Lean's only
#print axioms pbStrValC_codecOk_linked
#print axioms pbStrValC_ownedOk_linked
#print axioms pbStrValC_exactOk_linked
#print axioms pbStrValC_marshalFailOk_linked

end EtcdGrove
end Perennial
