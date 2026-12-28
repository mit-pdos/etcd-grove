/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.LeaseTimeToLiveRequest`, closed** (#37 S4.3, 2026-12-03):
`pbLeaseTTLReqC_codecOk` and `pbLeaseTTLReqC_ownedOk` (`PbLeaseTimeToLiveRequestCodecOk.lean`) applied to the proofs of
`LeaseTimeToLiveRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`LeaseTimeToLiveRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest__PbModelReset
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

theorem LeaseTimeToLiveRequest.wp_PbModelSize : LeaseTimeToLiveRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  LeaseTimeToLiveRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp models_lab.pbcodec.EncodeBool.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem LeaseTimeToLiveRequest.wp_PbModelSizeOwned : LeaseTimeToLiveRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  LeaseTimeToLiveRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    models_lab.pbcodec.EncodeBool.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem LeaseTimeToLiveRequest.wp_PbModelAppend : LeaseTimeToLiveRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  LeaseTimeToLiveRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp models_lab.pbcodec.EncodeBool.wp

theorem LeaseTimeToLiveRequest.wp_PbModelDecodeField : LeaseTimeToLiveRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  LeaseTimeToLiveRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem LeaseTimeToLiveRequest.wp_PbModelDecode : LeaseTimeToLiveRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  LeaseTimeToLiveRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp LeaseTimeToLiveRequest.wp_PbModelDecodeField

theorem LeaseTimeToLiveRequest.wp_PbModelUnmarshal : LeaseTimeToLiveRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  LeaseTimeToLiveRequest.PbModelUnmarshal.wp_proof LeaseTimeToLiveRequest.wp_PbModelDecode

theorem LeaseTimeToLiveRequest.wp_PbModelClone : LeaseTimeToLiveRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  LeaseTimeToLiveRequest.PbModelClone.wp_proof LeaseTimeToLiveRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.LeaseTimeToLiveRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbLeaseTTLReqC_codecOk_linked : PbCodecOk (pbLeaseTTLReqC (GF := GF)) :=
  pbLeaseTTLReqC_codecOk LeaseTimeToLiveRequest.wp_PbModelSize LeaseTimeToLiveRequest.wp_PbModelAppend
    LeaseTimeToLiveRequest.PbModelIsInit.wp_proof LeaseTimeToLiveRequest.PbModelIsNil.wp_proof LeaseTimeToLiveRequest.wp_PbModelUnmarshal
    LeaseTimeToLiveRequest.wp_PbModelClone

/-- **`etcdserverpb.LeaseTimeToLiveRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbLeaseTTLReqC_ownedOk_linked : PbOwnedOk (pbLeaseTTLReqC (GF := GF)) pbLeaseTTLReqO :=
  pbLeaseTTLReqC_ownedOk LeaseTimeToLiveRequest.wp_PbModelSizeOwned LeaseTimeToLiveRequest.wp_PbModelAppend
    LeaseTimeToLiveRequest.PbModelIsInit.wp_proof LeaseTimeToLiveRequest.PbModelIsNil.wp_proof LeaseTimeToLiveRequest.wp_PbModelUnmarshal
    LeaseTimeToLiveRequest.PbModelReset.wp_proof

/-- **`pbLeaseTTLReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbLeaseTTLReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbLeaseTTLReqC (GF := GF)) pbLeaseTTLReqO :=
  pbMarshalFailOk_of_total _ _ pbLeaseTTLReqC_codecOk_linked
    pbLeaseTTLReqC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.LeaseTimeToLiveRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbLeaseTTLReqC_exactOk_linked : PbExactOk (pbLeaseTTLReqC (GF := GF)) pbLeaseTTLReqO
    (fun c => (pbLeaseTTLReqC (GF := GF)).data.marshals ((pbLeaseTTLReqC (GF := GF)).data.modelOf c)) :=
  pbLeaseTTLReqC_exactOk LeaseTimeToLiveRequest.wp_PbModelSize LeaseTimeToLiveRequest.wp_PbModelSizeOwned LeaseTimeToLiveRequest.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbLeaseTTLReqC_codecOk_linked
#print axioms pbLeaseTTLReqC_ownedOk_linked
#print axioms pbLeaseTTLReqC_exactOk_linked
#print axioms pbLeaseTTLReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
