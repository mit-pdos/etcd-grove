/-
**`PbCodecOk` and `PbOwnedOk` at `leasepb.LeaseInternalRequest`, closed** (#37 S4.3 batch F, by the S4.1 recipe, 2026-12-03):
`pbLeaseIntReqC_codecOk` and `pbLeaseIntReqC_ownedOk` (`PbLeaseInternalRequestCodecOk.lean`) applied to the proofs of
`LeaseInternalRequest`'s generated methods and of its sub-message's (`etcdserverpb.LeaseTimeToLiveRequest`, linked in
`PbLeaseTimeToLiveRequestCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalRequest__PbModelSize
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalRequest__PbModelClone
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalRequest__PbModelReset
public import Proof.google_golang_org.protobuf.proto.PbMarshalFailTotal

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.lease EtcdPb

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasepb.Assumptions]
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

open models_lab.pbcodec in
theorem LeaseInternalRequest.wp_PbModelSize : LeaseInternalRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  LeaseInternalRequest.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 LeaseTimeToLiveRequest.wp_PbModelSize

open models_lab.pbcodec in
theorem LeaseInternalRequest.wp_PbModelSizeOwned : LeaseInternalRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  LeaseInternalRequest.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 LeaseTimeToLiveRequest.wp_PbModelSize

open models_lab.pbcodec in
theorem LeaseInternalRequest.wp_PbModelAppend : LeaseInternalRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  LeaseInternalRequest.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp LeaseTimeToLiveRequest.wp_PbModelSize
    LeaseTimeToLiveRequest.wp_PbModelAppend

open models_lab.pbcodec in
theorem LeaseInternalRequest.wp_PbModelUnmarshal : LeaseInternalRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  LeaseInternalRequest.PbModelUnmarshal.wp_proof
    (LeaseInternalRequest.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (LeaseInternalRequest.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        LeaseTimeToLiveRequest.wp_PbModelDecode))

theorem LeaseInternalRequest.wp_PbModelClone : LeaseInternalRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  LeaseInternalRequest.PbModelClone.wp_proof
    (LeaseInternalRequest.PbModelMergeFrom.wp_proof LeaseTimeToLiveRequest.PbModelMergeFrom.wp_proof)

/-- **`leasepb.LeaseInternalRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbLeaseIntReqC_codecOk_linked : PbCodecOk (pbLeaseIntReqC (GF := GF)) :=
  pbLeaseIntReqC_codecOk LeaseInternalRequest.wp_PbModelSize LeaseInternalRequest.wp_PbModelAppend
    LeaseInternalRequest.PbModelIsInit.wp_proof LeaseInternalRequest.PbModelIsNil.wp_proof LeaseInternalRequest.wp_PbModelUnmarshal
    LeaseInternalRequest.wp_PbModelClone

/-- **`leasepb.LeaseInternalRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbLeaseIntReqC_ownedOk_linked : PbOwnedOk (pbLeaseIntReqC (GF := GF)) pbLeaseIntReqO :=
  pbLeaseIntReqC_ownedOk LeaseInternalRequest.wp_PbModelSizeOwned LeaseInternalRequest.wp_PbModelAppend
    LeaseInternalRequest.PbModelIsInit.wp_proof LeaseInternalRequest.PbModelIsNil.wp_proof LeaseInternalRequest.wp_PbModelUnmarshal
    LeaseInternalRequest.PbModelReset.wp_proof

/-- **`pbLeaseIntReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbLeaseIntReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbLeaseIntReqC (GF := GF)) pbLeaseIntReqO :=
  pbMarshalFailOk_of_total _ _ pbLeaseIntReqC_codecOk_linked
    pbLeaseIntReqC_ownedOk_linked (fun _ => trivial)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbLeaseIntReqC_codecOk_linked
#print axioms pbLeaseIntReqC_ownedOk_linked
#print axioms pbLeaseIntReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
