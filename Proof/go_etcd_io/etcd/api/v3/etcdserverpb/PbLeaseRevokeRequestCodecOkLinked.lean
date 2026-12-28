/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.LeaseRevokeRequest`, closed** (#37 S4.3, 2026-12-03):
`pbLeaseRevokeReqC_codecOk` and `pbLeaseRevokeReqC_ownedOk` (`PbLeaseRevokeRequestCodecOk.lean`) applied to the proofs of
`LeaseRevokeRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`LeaseRevokeRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseRevokeRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeRequest__PbModelReset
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

theorem LeaseRevokeRequest.wp_PbModelSize : LeaseRevokeRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  LeaseRevokeRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem LeaseRevokeRequest.wp_PbModelSizeOwned : LeaseRevokeRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  LeaseRevokeRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem LeaseRevokeRequest.wp_PbModelAppend : LeaseRevokeRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  LeaseRevokeRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp

theorem LeaseRevokeRequest.wp_PbModelDecodeField : LeaseRevokeRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  LeaseRevokeRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem LeaseRevokeRequest.wp_PbModelDecode : LeaseRevokeRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  LeaseRevokeRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp LeaseRevokeRequest.wp_PbModelDecodeField

theorem LeaseRevokeRequest.wp_PbModelUnmarshal : LeaseRevokeRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  LeaseRevokeRequest.PbModelUnmarshal.wp_proof LeaseRevokeRequest.wp_PbModelDecode

theorem LeaseRevokeRequest.wp_PbModelClone : LeaseRevokeRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  LeaseRevokeRequest.PbModelClone.wp_proof LeaseRevokeRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.LeaseRevokeRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbLeaseRevokeReqC_codecOk_linked : PbCodecOk (pbLeaseRevokeReqC (GF := GF)) :=
  pbLeaseRevokeReqC_codecOk LeaseRevokeRequest.wp_PbModelSize LeaseRevokeRequest.wp_PbModelAppend
    LeaseRevokeRequest.PbModelIsInit.wp_proof LeaseRevokeRequest.PbModelIsNil.wp_proof LeaseRevokeRequest.wp_PbModelUnmarshal
    LeaseRevokeRequest.wp_PbModelClone

/-- **`etcdserverpb.LeaseRevokeRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbLeaseRevokeReqC_ownedOk_linked : PbOwnedOk (pbLeaseRevokeReqC (GF := GF)) pbLeaseRevokeReqO :=
  pbLeaseRevokeReqC_ownedOk LeaseRevokeRequest.wp_PbModelSizeOwned LeaseRevokeRequest.wp_PbModelAppend
    LeaseRevokeRequest.PbModelIsInit.wp_proof LeaseRevokeRequest.PbModelIsNil.wp_proof LeaseRevokeRequest.wp_PbModelUnmarshal
    LeaseRevokeRequest.PbModelReset.wp_proof

/-- **`pbLeaseRevokeReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbLeaseRevokeReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbLeaseRevokeReqC (GF := GF)) pbLeaseRevokeReqO :=
  pbMarshalFailOk_of_total _ _ pbLeaseRevokeReqC_codecOk_linked
    pbLeaseRevokeReqC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.LeaseRevokeRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbLeaseRevokeReqC_exactOk_linked : PbExactOk (pbLeaseRevokeReqC (GF := GF)) pbLeaseRevokeReqO
    (fun c => (pbLeaseRevokeReqC (GF := GF)).data.marshals ((pbLeaseRevokeReqC (GF := GF)).data.modelOf c)) :=
  pbLeaseRevokeReqC_exactOk LeaseRevokeRequest.wp_PbModelSize LeaseRevokeRequest.wp_PbModelSizeOwned LeaseRevokeRequest.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbLeaseRevokeReqC_codecOk_linked
#print axioms pbLeaseRevokeReqC_ownedOk_linked
#print axioms pbLeaseRevokeReqC_exactOk_linked
#print axioms pbLeaseRevokeReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
