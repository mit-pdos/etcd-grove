/-
**`PbCodecOk` and `PbOwnedOk` at `leasepb.LeaseInternalResponse`, closed** (#37 S4.3 batch F, by the S4.1 recipe, 2026-12-03):
`pbLeaseIntRespC_codecOk` and `pbLeaseIntRespC_ownedOk` (`PbLeaseInternalResponseCodecOk.lean`) applied to the proofs of
`LeaseInternalResponse`'s generated methods and of its sub-message's (`etcdserverpb.LeaseTimeToLiveResponse`, linked in
`PbLeaseTimeToLiveResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalResponse__PbModelSize
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalResponse__PbModelClone
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalResponse__PbModelReset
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
theorem LeaseInternalResponse.wp_PbModelSize : LeaseInternalResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  LeaseInternalResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 LeaseTimeToLiveResponse.wp_PbModelSize

open models_lab.pbcodec in
theorem LeaseInternalResponse.wp_PbModelSizeOwned : LeaseInternalResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  LeaseInternalResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 LeaseTimeToLiveResponse.wp_PbModelSize

open models_lab.pbcodec in
theorem LeaseInternalResponse.wp_PbModelAppend : LeaseInternalResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  LeaseInternalResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp LeaseTimeToLiveResponse.wp_PbModelSize
    LeaseTimeToLiveResponse.wp_PbModelAppend

open models_lab.pbcodec in
theorem LeaseInternalResponse.wp_PbModelUnmarshal : LeaseInternalResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  LeaseInternalResponse.PbModelUnmarshal.wp_proof
    (LeaseInternalResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (LeaseInternalResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        (LeaseTimeToLiveResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
          (LeaseTimeToLiveResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
            ResponseHeader.wp_PbModelDecode ConsumeVarint.wp CopyBytes.wp))))

open models_lab.pbcodec in
theorem LeaseInternalResponse.wp_PbModelUnmarshalDec : LeaseInternalResponse.PbModelUnmarshal.specDec (GF := GF) (hG := hG) :=
  LeaseInternalResponse.PbModelUnmarshal.wp_proofDec
    (LeaseInternalResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (LeaseInternalResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        (LeaseTimeToLiveResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
          (LeaseTimeToLiveResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
            ResponseHeader.wp_PbModelDecode ConsumeVarint.wp CopyBytes.wp))))

theorem LeaseInternalResponse.wp_PbModelClone : LeaseInternalResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  LeaseInternalResponse.PbModelClone.wp_proof
    (LeaseInternalResponse.PbModelMergeFrom.wp_proof
      (LeaseTimeToLiveResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof))

/-- **`leasepb.LeaseInternalResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbLeaseIntRespC_codecOk_linked : PbCodecOk (pbLeaseIntRespC (GF := GF)) :=
  pbLeaseIntRespC_codecOk LeaseInternalResponse.wp_PbModelSize LeaseInternalResponse.wp_PbModelAppend
    LeaseInternalResponse.PbModelIsInit.wp_proof LeaseInternalResponse.PbModelIsNil.wp_proof LeaseInternalResponse.wp_PbModelUnmarshal
    LeaseInternalResponse.wp_PbModelClone

/-- **`leasepb.LeaseInternalResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbLeaseIntRespC_ownedOk_linked : PbOwnedOk (pbLeaseIntRespC (GF := GF)) pbLeaseIntRespO :=
  pbLeaseIntRespC_ownedOk LeaseInternalResponse.wp_PbModelSizeOwned LeaseInternalResponse.wp_PbModelAppend
    LeaseInternalResponse.PbModelIsInit.wp_proof LeaseInternalResponse.PbModelIsNil.wp_proof LeaseInternalResponse.wp_PbModelUnmarshal
    LeaseInternalResponse.PbModelReset.wp_proof

/-- **`pbLeaseIntRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbLeaseIntRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbLeaseIntRespC (GF := GF)) pbLeaseIntRespO :=
  pbMarshalFailOk_of_total _ _ pbLeaseIntRespC_codecOk_linked
    pbLeaseIntRespC_ownedOk_linked (fun _ => trivial)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbLeaseIntRespC_codecOk_linked
#print axioms pbLeaseIntRespC_ownedOk_linked
#print axioms pbLeaseIntRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
