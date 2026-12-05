/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.MemberListRequest`, closed** (#37 S4.3 batch H, 2026-12-04):
`pbMemberListReqC_codecOk` and `pbMemberListReqC_ownedOk` (`PbMemberListRequestCodecOk.lean`) applied to the proofs of
`MemberListRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`MemberListRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberListRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberListRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberListRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberListRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberListRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberListRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberListRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberListRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberListRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberListRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberListRequest__PbModelReset
public import Proof.google_golang_org.protobuf.proto.PbMarshalFailTotal

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

theorem MemberListRequest.wp_PbModelSize : MemberListRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  MemberListRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp models_lab.pbcodec.EncodeBool.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem MemberListRequest.wp_PbModelSizeOwned : MemberListRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  MemberListRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    models_lab.pbcodec.EncodeBool.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem MemberListRequest.wp_PbModelAppend : MemberListRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  MemberListRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp models_lab.pbcodec.EncodeBool.wp

theorem MemberListRequest.wp_PbModelDecodeField : MemberListRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  MemberListRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem MemberListRequest.wp_PbModelDecode : MemberListRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  MemberListRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp MemberListRequest.wp_PbModelDecodeField

theorem MemberListRequest.wp_PbModelUnmarshal : MemberListRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  MemberListRequest.PbModelUnmarshal.wp_proof MemberListRequest.wp_PbModelDecode

theorem MemberListRequest.wp_PbModelClone : MemberListRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  MemberListRequest.PbModelClone.wp_proof MemberListRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.MemberListRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbMemberListReqC_codecOk_linked : PbCodecOk (pbMemberListReqC (GF := GF)) :=
  pbMemberListReqC_codecOk MemberListRequest.wp_PbModelSize MemberListRequest.wp_PbModelAppend
    MemberListRequest.PbModelIsInit.wp_proof MemberListRequest.PbModelIsNil.wp_proof MemberListRequest.wp_PbModelUnmarshal
    MemberListRequest.wp_PbModelClone

/-- **`etcdserverpb.MemberListRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbMemberListReqC_ownedOk_linked : PbOwnedOk (pbMemberListReqC (GF := GF)) pbMemberListReqO :=
  pbMemberListReqC_ownedOk MemberListRequest.wp_PbModelSizeOwned MemberListRequest.wp_PbModelAppend
    MemberListRequest.PbModelIsInit.wp_proof MemberListRequest.PbModelIsNil.wp_proof MemberListRequest.wp_PbModelUnmarshal
    MemberListRequest.PbModelReset.wp_proof

/-- **`pbMemberListReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbMemberListReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbMemberListReqC (GF := GF)) pbMemberListReqO :=
  pbMarshalFailOk_of_total _ _ pbMemberListReqC_codecOk_linked
    pbMemberListReqC_ownedOk_linked (fun _ => trivial)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbMemberListReqC_codecOk_linked
#print axioms pbMemberListReqC_ownedOk_linked
#print axioms pbMemberListReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
