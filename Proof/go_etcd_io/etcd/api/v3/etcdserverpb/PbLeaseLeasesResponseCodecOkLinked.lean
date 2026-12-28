/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.LeaseLeasesResponse`, closed** (#37 S4.3 batch D, by the S4.1 recipe, 2026-12-03):
`pbLeaseLeasesRespC_codecOk` and `pbLeaseLeasesRespC_ownedOk` (`PbLeaseLeasesResponseCodecOk.lean`) applied to the proofs of
`LeaseLeasesResponse`'s generated methods and of its sub-messages' (`ResponseHeader`, linked in `PbPutResponseCodecOkLinked.lean`; `LeaseStatus`, in
`PbLeaseStatusCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseLeasesResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseStatusCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse__PbModelReset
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
theorem LeaseLeasesResponse.wp_PbModelSize : LeaseLeasesResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  LeaseLeasesResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    LeaseStatus.wp_PbModelSize

open models_lab.pbcodec in
theorem LeaseLeasesResponse.wp_PbModelSizeOwned : LeaseLeasesResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  LeaseLeasesResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    LeaseStatus.wp_PbModelSize

open models_lab.pbcodec in
theorem LeaseLeasesResponse.wp_PbModelAppend : LeaseLeasesResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  LeaseLeasesResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend LeaseStatus.wp_PbModelSize LeaseStatus.wp_PbModelAppend

open models_lab.pbcodec in
theorem LeaseLeasesResponse.wp_PbModelUnmarshal : LeaseLeasesResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  LeaseLeasesResponse.PbModelUnmarshal.wp_proof
    (LeaseLeasesResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (LeaseLeasesResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode LeaseStatus.wp_PbModelDecode))

theorem LeaseLeasesResponse.wp_PbModelClone : LeaseLeasesResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  LeaseLeasesResponse.PbModelClone.wp_proof
    (LeaseLeasesResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof
      LeaseStatus.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.LeaseLeasesResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbLeaseLeasesRespC_codecOk_linked : PbCodecOk (pbLeaseLeasesRespC (GF := GF)) :=
  pbLeaseLeasesRespC_codecOk LeaseLeasesResponse.wp_PbModelSize LeaseLeasesResponse.wp_PbModelAppend
    LeaseLeasesResponse.PbModelIsInit.wp_proof LeaseLeasesResponse.PbModelIsNil.wp_proof LeaseLeasesResponse.wp_PbModelUnmarshal
    LeaseLeasesResponse.wp_PbModelClone

/-- **`etcdserverpb.LeaseLeasesResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbLeaseLeasesRespC_ownedOk_linked : PbOwnedOk (pbLeaseLeasesRespC (GF := GF)) pbLeaseLeasesRespO :=
  pbLeaseLeasesRespC_ownedOk LeaseLeasesResponse.wp_PbModelSizeOwned LeaseLeasesResponse.wp_PbModelAppend
    LeaseLeasesResponse.PbModelIsInit.wp_proof LeaseLeasesResponse.PbModelIsNil.wp_proof LeaseLeasesResponse.wp_PbModelUnmarshal
    LeaseLeasesResponse.PbModelReset.wp_proof

/-- **`pbLeaseLeasesRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbLeaseLeasesRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbLeaseLeasesRespC (GF := GF)) pbLeaseLeasesRespO :=
  pbMarshalFailOk_of_total _ _ pbLeaseLeasesRespC_codecOk_linked
    pbLeaseLeasesRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem LeaseLeasesResponse.wp_PbModelAppendExact : LeaseLeasesResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  LeaseLeasesResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend LeaseStatus.wp_PbModelSize LeaseStatus.wp_PbModelAppend

/-- **`etcdserverpb.LeaseLeasesResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbLeaseLeasesRespC_exactOk_linked : PbExactOk (pbLeaseLeasesRespC (GF := GF)) pbLeaseLeasesRespO
    (fun c => (pbLeaseLeasesRespC (GF := GF)).data.marshals ((pbLeaseLeasesRespC (GF := GF)).data.modelOf c)) :=
  pbLeaseLeasesRespC_exactOk LeaseLeasesResponse.wp_PbModelSize LeaseLeasesResponse.wp_PbModelSizeOwned LeaseLeasesResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbLeaseLeasesRespC_codecOk_linked
#print axioms pbLeaseLeasesRespC_ownedOk_linked
#print axioms pbLeaseLeasesRespC_exactOk_linked
#print axioms pbLeaseLeasesRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
