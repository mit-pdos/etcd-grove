/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.LeaseRevokeResponse`, closed** (#37 S4.3, by the S4.1 recipe, 2026-12-03):
`pbLeaseRevokeRespC_codecOk` and `pbLeaseRevokeRespC_ownedOk` (`PbLeaseRevokeResponseCodecOk.lean`) applied to the proofs of
`LeaseRevokeResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseRevokeResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse__PbModelReset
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
theorem LeaseRevokeResponse.wp_PbModelSize : LeaseRevokeResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  LeaseRevokeResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem LeaseRevokeResponse.wp_PbModelSizeOwned : LeaseRevokeResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  LeaseRevokeResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem LeaseRevokeResponse.wp_PbModelAppend : LeaseRevokeResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  LeaseRevokeResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem LeaseRevokeResponse.wp_PbModelUnmarshal : LeaseRevokeResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  LeaseRevokeResponse.PbModelUnmarshal.wp_proof
    (LeaseRevokeResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (LeaseRevokeResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode))

theorem LeaseRevokeResponse.wp_PbModelClone : LeaseRevokeResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  LeaseRevokeResponse.PbModelClone.wp_proof
    (LeaseRevokeResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.LeaseRevokeResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbLeaseRevokeRespC_codecOk_linked : PbCodecOk (pbLeaseRevokeRespC (GF := GF)) :=
  pbLeaseRevokeRespC_codecOk LeaseRevokeResponse.wp_PbModelSize LeaseRevokeResponse.wp_PbModelAppend
    LeaseRevokeResponse.PbModelIsInit.wp_proof LeaseRevokeResponse.PbModelIsNil.wp_proof LeaseRevokeResponse.wp_PbModelUnmarshal
    LeaseRevokeResponse.wp_PbModelClone

/-- **`etcdserverpb.LeaseRevokeResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbLeaseRevokeRespC_ownedOk_linked : PbOwnedOk (pbLeaseRevokeRespC (GF := GF)) pbLeaseRevokeRespO :=
  pbLeaseRevokeRespC_ownedOk LeaseRevokeResponse.wp_PbModelSizeOwned LeaseRevokeResponse.wp_PbModelAppend
    LeaseRevokeResponse.PbModelIsInit.wp_proof LeaseRevokeResponse.PbModelIsNil.wp_proof LeaseRevokeResponse.wp_PbModelUnmarshal
    LeaseRevokeResponse.PbModelReset.wp_proof

/-- **`pbLeaseRevokeRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbLeaseRevokeRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbLeaseRevokeRespC (GF := GF)) pbLeaseRevokeRespO :=
  pbMarshalFailOk_of_total _ _ pbLeaseRevokeRespC_codecOk_linked
    pbLeaseRevokeRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem LeaseRevokeResponse.wp_PbModelAppendExact : LeaseRevokeResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  LeaseRevokeResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.LeaseRevokeResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbLeaseRevokeRespC_exactOk_linked : PbExactOk (pbLeaseRevokeRespC (GF := GF)) pbLeaseRevokeRespO
    (fun c => (pbLeaseRevokeRespC (GF := GF)).data.marshals ((pbLeaseRevokeRespC (GF := GF)).data.modelOf c)) :=
  pbLeaseRevokeRespC_exactOk LeaseRevokeResponse.wp_PbModelSize LeaseRevokeResponse.wp_PbModelSizeOwned LeaseRevokeResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbLeaseRevokeRespC_codecOk_linked
#print axioms pbLeaseRevokeRespC_ownedOk_linked
#print axioms pbLeaseRevokeRespC_exactOk_linked
#print axioms pbLeaseRevokeRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
