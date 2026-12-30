/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.LeaseKeepAliveResponse`, closed** (#37 S4.3 batch B, by the S4.1 recipe, 2026-12-03):
`pbLeaseKeepAliveRespC_codecOk` and `pbLeaseKeepAliveRespC_ownedOk` (`PbLeaseKeepAliveResponseCodecOk.lean`) applied to the proofs of
`LeaseKeepAliveResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse__PbModelReset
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
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

open models_lab.pbcodec in
theorem LeaseKeepAliveResponse.wp_PbModelSize : LeaseKeepAliveResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  LeaseKeepAliveResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem LeaseKeepAliveResponse.wp_PbModelSizeOwned : LeaseKeepAliveResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  LeaseKeepAliveResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem LeaseKeepAliveResponse.wp_PbModelAppend : LeaseKeepAliveResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  LeaseKeepAliveResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem LeaseKeepAliveResponse.wp_PbModelUnmarshal : LeaseKeepAliveResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  LeaseKeepAliveResponse.PbModelUnmarshal.wp_proof
    (LeaseKeepAliveResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (LeaseKeepAliveResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ConsumeVarint.wp))

theorem LeaseKeepAliveResponse.wp_PbModelClone : LeaseKeepAliveResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  LeaseKeepAliveResponse.PbModelClone.wp_proof
    (LeaseKeepAliveResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.LeaseKeepAliveResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbLeaseKeepAliveRespC_codecOk_linked : PbCodecOk (pbLeaseKeepAliveRespC (GF := GF)) :=
  pbLeaseKeepAliveRespC_codecOk LeaseKeepAliveResponse.wp_PbModelSize LeaseKeepAliveResponse.wp_PbModelAppend
    LeaseKeepAliveResponse.PbModelIsInit.wp_proof LeaseKeepAliveResponse.PbModelIsNil.wp_proof LeaseKeepAliveResponse.wp_PbModelUnmarshal
    LeaseKeepAliveResponse.wp_PbModelClone

/-- **`etcdserverpb.LeaseKeepAliveResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbLeaseKeepAliveRespC_ownedOk_linked : PbOwnedOk (pbLeaseKeepAliveRespC (GF := GF)) pbLeaseKeepAliveRespO :=
  pbLeaseKeepAliveRespC_ownedOk LeaseKeepAliveResponse.wp_PbModelSizeOwned LeaseKeepAliveResponse.wp_PbModelAppend
    LeaseKeepAliveResponse.PbModelIsInit.wp_proof LeaseKeepAliveResponse.PbModelIsNil.wp_proof LeaseKeepAliveResponse.wp_PbModelUnmarshal
    LeaseKeepAliveResponse.PbModelReset.wp_proof

/-- **`pbLeaseKeepAliveRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbLeaseKeepAliveRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbLeaseKeepAliveRespC (GF := GF)) pbLeaseKeepAliveRespO :=
  pbMarshalFailOk_of_total _ _ pbLeaseKeepAliveRespC_codecOk_linked
    pbLeaseKeepAliveRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem LeaseKeepAliveResponse.wp_PbModelAppendExact : LeaseKeepAliveResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  LeaseKeepAliveResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.LeaseKeepAliveResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbLeaseKeepAliveRespC_exactOk_linked : PbExactOk (pbLeaseKeepAliveRespC (GF := GF)) pbLeaseKeepAliveRespO
    (fun c => (pbLeaseKeepAliveRespC (GF := GF)).data.marshals ((pbLeaseKeepAliveRespC (GF := GF)).data.modelOf c)) :=
  pbLeaseKeepAliveRespC_exactOk LeaseKeepAliveResponse.wp_PbModelSize LeaseKeepAliveResponse.wp_PbModelSizeOwned LeaseKeepAliveResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbLeaseKeepAliveRespC_codecOk_linked
#print axioms pbLeaseKeepAliveRespC_ownedOk_linked
#print axioms pbLeaseKeepAliveRespC_exactOk_linked
#print axioms pbLeaseKeepAliveRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
