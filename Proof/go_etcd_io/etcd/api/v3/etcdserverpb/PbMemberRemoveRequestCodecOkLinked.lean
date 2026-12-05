/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.MemberRemoveRequest`, closed** (#37 S4.3 batch H, 2026-12-04):
`pbMemberRemoveReqC_codecOk` and `pbMemberRemoveReqC_ownedOk` (`PbMemberRemoveRequestCodecOk.lean`) applied to the proofs of
`MemberRemoveRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`MemberRemoveRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberRemoveRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberRemoveRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberRemoveRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberRemoveRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberRemoveRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberRemoveRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberRemoveRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberRemoveRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberRemoveRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberRemoveRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberRemoveRequest__PbModelReset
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

theorem MemberRemoveRequest.wp_PbModelSize : MemberRemoveRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  MemberRemoveRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem MemberRemoveRequest.wp_PbModelSizeOwned : MemberRemoveRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  MemberRemoveRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem MemberRemoveRequest.wp_PbModelAppend : MemberRemoveRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  MemberRemoveRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp

theorem MemberRemoveRequest.wp_PbModelDecodeField : MemberRemoveRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  MemberRemoveRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem MemberRemoveRequest.wp_PbModelDecode : MemberRemoveRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  MemberRemoveRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp MemberRemoveRequest.wp_PbModelDecodeField

theorem MemberRemoveRequest.wp_PbModelUnmarshal : MemberRemoveRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  MemberRemoveRequest.PbModelUnmarshal.wp_proof MemberRemoveRequest.wp_PbModelDecode

theorem MemberRemoveRequest.wp_PbModelClone : MemberRemoveRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  MemberRemoveRequest.PbModelClone.wp_proof MemberRemoveRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.MemberRemoveRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbMemberRemoveReqC_codecOk_linked : PbCodecOk (pbMemberRemoveReqC (GF := GF)) :=
  pbMemberRemoveReqC_codecOk MemberRemoveRequest.wp_PbModelSize MemberRemoveRequest.wp_PbModelAppend
    MemberRemoveRequest.PbModelIsInit.wp_proof MemberRemoveRequest.PbModelIsNil.wp_proof MemberRemoveRequest.wp_PbModelUnmarshal
    MemberRemoveRequest.wp_PbModelClone

/-- **`etcdserverpb.MemberRemoveRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbMemberRemoveReqC_ownedOk_linked : PbOwnedOk (pbMemberRemoveReqC (GF := GF)) pbMemberRemoveReqO :=
  pbMemberRemoveReqC_ownedOk MemberRemoveRequest.wp_PbModelSizeOwned MemberRemoveRequest.wp_PbModelAppend
    MemberRemoveRequest.PbModelIsInit.wp_proof MemberRemoveRequest.PbModelIsNil.wp_proof MemberRemoveRequest.wp_PbModelUnmarshal
    MemberRemoveRequest.PbModelReset.wp_proof

/-- **`pbMemberRemoveReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbMemberRemoveReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbMemberRemoveReqC (GF := GF)) pbMemberRemoveReqO :=
  pbMarshalFailOk_of_total _ _ pbMemberRemoveReqC_codecOk_linked
    pbMemberRemoveReqC_ownedOk_linked (fun _ => trivial)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbMemberRemoveReqC_codecOk_linked
#print axioms pbMemberRemoveReqC_ownedOk_linked
#print axioms pbMemberRemoveReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
