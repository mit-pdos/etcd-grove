/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.LeaseCheckpointResponse`, closed** (#37 S4.3 batch D, by the S4.1 recipe, 2026-12-03):
`pbLeaseCheckpointRespC_codecOk` and `pbLeaseCheckpointRespC_ownedOk` (`PbLeaseCheckpointResponseCodecOk.lean`) applied to the proofs of
`LeaseCheckpointResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseCheckpointResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointResponse__PbModelReset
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
theorem LeaseCheckpointResponse.wp_PbModelSize : LeaseCheckpointResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  LeaseCheckpointResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem LeaseCheckpointResponse.wp_PbModelSizeOwned : LeaseCheckpointResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  LeaseCheckpointResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem LeaseCheckpointResponse.wp_PbModelAppend : LeaseCheckpointResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  LeaseCheckpointResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem LeaseCheckpointResponse.wp_PbModelUnmarshal : LeaseCheckpointResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  LeaseCheckpointResponse.PbModelUnmarshal.wp_proof
    (LeaseCheckpointResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (LeaseCheckpointResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode))

theorem LeaseCheckpointResponse.wp_PbModelClone : LeaseCheckpointResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  LeaseCheckpointResponse.PbModelClone.wp_proof
    (LeaseCheckpointResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.LeaseCheckpointResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbLeaseCheckpointRespC_codecOk_linked : PbCodecOk (pbLeaseCheckpointRespC (GF := GF)) :=
  pbLeaseCheckpointRespC_codecOk LeaseCheckpointResponse.wp_PbModelSize LeaseCheckpointResponse.wp_PbModelAppend
    LeaseCheckpointResponse.PbModelIsInit.wp_proof LeaseCheckpointResponse.PbModelIsNil.wp_proof LeaseCheckpointResponse.wp_PbModelUnmarshal
    LeaseCheckpointResponse.wp_PbModelClone

/-- **`etcdserverpb.LeaseCheckpointResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbLeaseCheckpointRespC_ownedOk_linked : PbOwnedOk (pbLeaseCheckpointRespC (GF := GF)) pbLeaseCheckpointRespO :=
  pbLeaseCheckpointRespC_ownedOk LeaseCheckpointResponse.wp_PbModelSizeOwned LeaseCheckpointResponse.wp_PbModelAppend
    LeaseCheckpointResponse.PbModelIsInit.wp_proof LeaseCheckpointResponse.PbModelIsNil.wp_proof LeaseCheckpointResponse.wp_PbModelUnmarshal
    LeaseCheckpointResponse.PbModelReset.wp_proof

/-- **`pbLeaseCheckpointRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbLeaseCheckpointRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbLeaseCheckpointRespC (GF := GF)) pbLeaseCheckpointRespO :=
  pbMarshalFailOk_of_total _ _ pbLeaseCheckpointRespC_codecOk_linked
    pbLeaseCheckpointRespC_ownedOk_linked (fun _ => trivial)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbLeaseCheckpointRespC_codecOk_linked
#print axioms pbLeaseCheckpointRespC_ownedOk_linked
#print axioms pbLeaseCheckpointRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
