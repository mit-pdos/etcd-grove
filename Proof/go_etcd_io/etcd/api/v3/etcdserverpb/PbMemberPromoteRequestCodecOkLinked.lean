/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.MemberPromoteRequest`, closed** (#37 S4.3 batch H, 2026-12-04):
`pbMemberPromoteReqC_codecOk` and `pbMemberPromoteReqC_ownedOk` (`PbMemberPromoteRequestCodecOk.lean`) applied to the proofs of
`MemberPromoteRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`MemberPromoteRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberPromoteRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteRequest__PbModelReset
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

theorem MemberPromoteRequest.wp_PbModelSize : MemberPromoteRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  MemberPromoteRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem MemberPromoteRequest.wp_PbModelSizeOwned : MemberPromoteRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  MemberPromoteRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem MemberPromoteRequest.wp_PbModelAppend : MemberPromoteRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  MemberPromoteRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp

theorem MemberPromoteRequest.wp_PbModelDecodeField : MemberPromoteRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  MemberPromoteRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem MemberPromoteRequest.wp_PbModelDecode : MemberPromoteRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  MemberPromoteRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp MemberPromoteRequest.wp_PbModelDecodeField

theorem MemberPromoteRequest.wp_PbModelUnmarshal : MemberPromoteRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  MemberPromoteRequest.PbModelUnmarshal.wp_proof MemberPromoteRequest.wp_PbModelDecode

theorem MemberPromoteRequest.wp_PbModelClone : MemberPromoteRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  MemberPromoteRequest.PbModelClone.wp_proof MemberPromoteRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.MemberPromoteRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbMemberPromoteReqC_codecOk_linked : PbCodecOk (pbMemberPromoteReqC (GF := GF)) :=
  pbMemberPromoteReqC_codecOk MemberPromoteRequest.wp_PbModelSize MemberPromoteRequest.wp_PbModelAppend
    MemberPromoteRequest.PbModelIsInit.wp_proof MemberPromoteRequest.PbModelIsNil.wp_proof MemberPromoteRequest.wp_PbModelUnmarshal
    MemberPromoteRequest.wp_PbModelClone

/-- **`etcdserverpb.MemberPromoteRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbMemberPromoteReqC_ownedOk_linked : PbOwnedOk (pbMemberPromoteReqC (GF := GF)) pbMemberPromoteReqO :=
  pbMemberPromoteReqC_ownedOk MemberPromoteRequest.wp_PbModelSizeOwned MemberPromoteRequest.wp_PbModelAppend
    MemberPromoteRequest.PbModelIsInit.wp_proof MemberPromoteRequest.PbModelIsNil.wp_proof MemberPromoteRequest.wp_PbModelUnmarshal
    MemberPromoteRequest.PbModelReset.wp_proof

/-- **`pbMemberPromoteReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbMemberPromoteReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbMemberPromoteReqC (GF := GF)) pbMemberPromoteReqO :=
  pbMarshalFailOk_of_total _ _ pbMemberPromoteReqC_codecOk_linked
    pbMemberPromoteReqC_ownedOk_linked (fun _ => trivial)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbMemberPromoteReqC_codecOk_linked
#print axioms pbMemberPromoteReqC_ownedOk_linked
#print axioms pbMemberPromoteReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
