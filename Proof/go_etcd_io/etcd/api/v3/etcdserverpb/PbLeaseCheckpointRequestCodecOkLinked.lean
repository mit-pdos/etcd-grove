/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.LeaseCheckpointRequest`, closed** (#37 IRR step 1, 2026-12-04, by the S4.1 recipe):
`pbLeaseCheckpointReqC_codecOk` and `pbLeaseCheckpointReqC_ownedOk` (`PbLeaseCheckpointRequestCodecOk.lean`) applied to the proofs of
`LeaseCheckpointRequest`'s generated methods and of its elements' (`LeaseCheckpoint`, linked in
`PbLeaseCheckpointCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseCheckpointRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseCheckpointCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointRequest__PbModelReset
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

open models_lab.pbcodec in
theorem LeaseCheckpointRequest.wp_PbModelSize : LeaseCheckpointRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  LeaseCheckpointRequest.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32
    LeaseCheckpoint.wp_PbModelSize

open models_lab.pbcodec in
theorem LeaseCheckpointRequest.wp_PbModelSizeOwned : LeaseCheckpointRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  LeaseCheckpointRequest.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32
    LeaseCheckpoint.wp_PbModelSize

open models_lab.pbcodec in
theorem LeaseCheckpointRequest.wp_PbModelAppend : LeaseCheckpointRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  LeaseCheckpointRequest.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp
    LeaseCheckpoint.wp_PbModelSize LeaseCheckpoint.wp_PbModelAppend

open models_lab.pbcodec in
theorem LeaseCheckpointRequest.wp_PbModelUnmarshal : LeaseCheckpointRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  LeaseCheckpointRequest.PbModelUnmarshal.wp_proof
    (LeaseCheckpointRequest.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (LeaseCheckpointRequest.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        LeaseCheckpoint.wp_PbModelDecode))

theorem LeaseCheckpointRequest.wp_PbModelClone : LeaseCheckpointRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  LeaseCheckpointRequest.PbModelClone.wp_proof
    (LeaseCheckpointRequest.PbModelMergeFrom.wp_proof
      LeaseCheckpoint.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.LeaseCheckpointRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbLeaseCheckpointReqC_codecOk_linked : PbCodecOk (pbLeaseCheckpointReqC (GF := GF)) :=
  pbLeaseCheckpointReqC_codecOk LeaseCheckpointRequest.wp_PbModelSize LeaseCheckpointRequest.wp_PbModelAppend
    LeaseCheckpointRequest.PbModelIsInit.wp_proof LeaseCheckpointRequest.PbModelIsNil.wp_proof LeaseCheckpointRequest.wp_PbModelUnmarshal
    LeaseCheckpointRequest.wp_PbModelClone

/-- **`etcdserverpb.LeaseCheckpointRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbLeaseCheckpointReqC_ownedOk_linked : PbOwnedOk (pbLeaseCheckpointReqC (GF := GF)) pbLeaseCheckpointReqO :=
  pbLeaseCheckpointReqC_ownedOk LeaseCheckpointRequest.wp_PbModelSizeOwned LeaseCheckpointRequest.wp_PbModelAppend
    LeaseCheckpointRequest.PbModelIsInit.wp_proof LeaseCheckpointRequest.PbModelIsNil.wp_proof LeaseCheckpointRequest.wp_PbModelUnmarshal
    LeaseCheckpointRequest.PbModelReset.wp_proof

/-- **`pbLeaseCheckpointReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbLeaseCheckpointReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbLeaseCheckpointReqC (GF := GF)) pbLeaseCheckpointReqO :=
  pbMarshalFailOk_of_total _ _ pbLeaseCheckpointReqC_codecOk_linked
    pbLeaseCheckpointReqC_ownedOk_linked (fun _ => trivial)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbLeaseCheckpointReqC_codecOk_linked
#print axioms pbLeaseCheckpointReqC_ownedOk_linked
#print axioms pbLeaseCheckpointReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
