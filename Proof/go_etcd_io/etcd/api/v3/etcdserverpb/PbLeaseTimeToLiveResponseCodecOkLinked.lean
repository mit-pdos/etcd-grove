/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.LeaseTimeToLiveResponse`, closed** (#37 S4.3 batch F, by the S4.1 recipe, 2026-12-03):
`pbLeaseTTLRespC_codecOk` and `pbLeaseTTLRespC_ownedOk` (`PbLeaseTimeToLiveResponseCodecOk.lean`) applied to the proofs of
`LeaseTimeToLiveResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelReset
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
theorem LeaseTimeToLiveResponse.wp_PbModelSize : LeaseTimeToLiveResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  LeaseTimeToLiveResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem LeaseTimeToLiveResponse.wp_PbModelSizeOwned : LeaseTimeToLiveResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  LeaseTimeToLiveResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem LeaseTimeToLiveResponse.wp_PbModelAppend : LeaseTimeToLiveResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  LeaseTimeToLiveResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp AppendBytes.wp
    ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem LeaseTimeToLiveResponse.wp_PbModelUnmarshal : LeaseTimeToLiveResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  LeaseTimeToLiveResponse.PbModelUnmarshal.wp_proof
    (LeaseTimeToLiveResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (LeaseTimeToLiveResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ConsumeVarint.wp CopyBytes.wp))

theorem LeaseTimeToLiveResponse.wp_PbModelClone : LeaseTimeToLiveResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  LeaseTimeToLiveResponse.PbModelClone.wp_proof
    (LeaseTimeToLiveResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.LeaseTimeToLiveResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbLeaseTTLRespC_codecOk_linked : PbCodecOk (pbLeaseTTLRespC (GF := GF)) :=
  pbLeaseTTLRespC_codecOk LeaseTimeToLiveResponse.wp_PbModelSize LeaseTimeToLiveResponse.wp_PbModelAppend
    LeaseTimeToLiveResponse.PbModelIsInit.wp_proof LeaseTimeToLiveResponse.PbModelIsNil.wp_proof LeaseTimeToLiveResponse.wp_PbModelUnmarshal
    LeaseTimeToLiveResponse.wp_PbModelClone

/-- **`etcdserverpb.LeaseTimeToLiveResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbLeaseTTLRespC_ownedOk_linked : PbOwnedOk (pbLeaseTTLRespC (GF := GF)) pbLeaseTTLRespO :=
  pbLeaseTTLRespC_ownedOk LeaseTimeToLiveResponse.wp_PbModelSizeOwned LeaseTimeToLiveResponse.wp_PbModelAppend
    LeaseTimeToLiveResponse.PbModelIsInit.wp_proof LeaseTimeToLiveResponse.PbModelIsNil.wp_proof LeaseTimeToLiveResponse.wp_PbModelUnmarshal
    LeaseTimeToLiveResponse.PbModelReset.wp_proof

/-- **`pbLeaseTTLRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbLeaseTTLRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbLeaseTTLRespC (GF := GF)) pbLeaseTTLRespO :=
  pbMarshalFailOk_of_total _ _ pbLeaseTTLRespC_codecOk_linked
    pbLeaseTTLRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem LeaseTimeToLiveResponse.wp_PbModelAppendExact : LeaseTimeToLiveResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  LeaseTimeToLiveResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp AppendBytes.wp
    ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.LeaseTimeToLiveResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbLeaseTTLRespC_exactOk_linked : PbExactOk (pbLeaseTTLRespC (GF := GF)) pbLeaseTTLRespO
    (fun c => (pbLeaseTTLRespC (GF := GF)).data.marshals ((pbLeaseTTLRespC (GF := GF)).data.modelOf c)) :=
  pbLeaseTTLRespC_exactOk LeaseTimeToLiveResponse.wp_PbModelSize LeaseTimeToLiveResponse.wp_PbModelSizeOwned LeaseTimeToLiveResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbLeaseTTLRespC_codecOk_linked
#print axioms pbLeaseTTLRespC_ownedOk_linked
#print axioms pbLeaseTTLRespC_exactOk_linked
#print axioms pbLeaseTTLRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
