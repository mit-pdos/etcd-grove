/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.LeaseKeepAliveRequest`, closed** (#37 S4.3, 2026-12-03):
`pbLeaseKeepAliveReqC_codecOk` and `pbLeaseKeepAliveReqC_ownedOk` (`PbLeaseKeepAliveRequestCodecOk.lean`) applied to the proofs of
`LeaseKeepAliveRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`LeaseKeepAliveRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRequest__PbModelReset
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

theorem LeaseKeepAliveRequest.wp_PbModelSize : LeaseKeepAliveRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  LeaseKeepAliveRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem LeaseKeepAliveRequest.wp_PbModelSizeOwned : LeaseKeepAliveRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  LeaseKeepAliveRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem LeaseKeepAliveRequest.wp_PbModelAppend : LeaseKeepAliveRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  LeaseKeepAliveRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp

theorem LeaseKeepAliveRequest.wp_PbModelDecodeField : LeaseKeepAliveRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  LeaseKeepAliveRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem LeaseKeepAliveRequest.wp_PbModelDecode : LeaseKeepAliveRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  LeaseKeepAliveRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp LeaseKeepAliveRequest.wp_PbModelDecodeField

theorem LeaseKeepAliveRequest.wp_PbModelUnmarshal : LeaseKeepAliveRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  LeaseKeepAliveRequest.PbModelUnmarshal.wp_proof LeaseKeepAliveRequest.wp_PbModelDecode

theorem LeaseKeepAliveRequest.wp_PbModelClone : LeaseKeepAliveRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  LeaseKeepAliveRequest.PbModelClone.wp_proof LeaseKeepAliveRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.LeaseKeepAliveRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbLeaseKeepAliveReqC_codecOk_linked : PbCodecOk (pbLeaseKeepAliveReqC (GF := GF)) :=
  pbLeaseKeepAliveReqC_codecOk LeaseKeepAliveRequest.wp_PbModelSize LeaseKeepAliveRequest.wp_PbModelAppend
    LeaseKeepAliveRequest.PbModelIsInit.wp_proof LeaseKeepAliveRequest.PbModelIsNil.wp_proof LeaseKeepAliveRequest.wp_PbModelUnmarshal
    LeaseKeepAliveRequest.wp_PbModelClone

/-- **`etcdserverpb.LeaseKeepAliveRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbLeaseKeepAliveReqC_ownedOk_linked : PbOwnedOk (pbLeaseKeepAliveReqC (GF := GF)) pbLeaseKeepAliveReqO :=
  pbLeaseKeepAliveReqC_ownedOk LeaseKeepAliveRequest.wp_PbModelSizeOwned LeaseKeepAliveRequest.wp_PbModelAppend
    LeaseKeepAliveRequest.PbModelIsInit.wp_proof LeaseKeepAliveRequest.PbModelIsNil.wp_proof LeaseKeepAliveRequest.wp_PbModelUnmarshal
    LeaseKeepAliveRequest.PbModelReset.wp_proof

/-- **`pbLeaseKeepAliveReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbLeaseKeepAliveReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbLeaseKeepAliveReqC (GF := GF)) pbLeaseKeepAliveReqO :=
  pbMarshalFailOk_of_total _ _ pbLeaseKeepAliveReqC_codecOk_linked
    pbLeaseKeepAliveReqC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.LeaseKeepAliveRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbLeaseKeepAliveReqC_exactOk_linked : PbExactOk (pbLeaseKeepAliveReqC (GF := GF)) pbLeaseKeepAliveReqO
    (fun c => (pbLeaseKeepAliveReqC (GF := GF)).data.marshals ((pbLeaseKeepAliveReqC (GF := GF)).data.modelOf c)) :=
  pbLeaseKeepAliveReqC_exactOk LeaseKeepAliveRequest.wp_PbModelSize LeaseKeepAliveRequest.wp_PbModelSizeOwned LeaseKeepAliveRequest.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbLeaseKeepAliveReqC_codecOk_linked
#print axioms pbLeaseKeepAliveReqC_ownedOk_linked
#print axioms pbLeaseKeepAliveReqC_exactOk_linked
#print axioms pbLeaseKeepAliveReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
