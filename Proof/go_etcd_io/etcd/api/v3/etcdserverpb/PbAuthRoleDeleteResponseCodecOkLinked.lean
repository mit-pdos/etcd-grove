/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthRoleDeleteResponse`, closed** (#37 S4.3 batch D, by the S4.1 recipe, 2026-12-03):
`pbAuthRoleDeleteRespC_codecOk` and `pbAuthRoleDeleteRespC_ownedOk` (`PbAuthRoleDeleteResponseCodecOk.lean`) applied to the proofs of
`AuthRoleDeleteResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleDeleteResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteResponse__PbModelReset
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
theorem AuthRoleDeleteResponse.wp_PbModelSize : AuthRoleDeleteResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthRoleDeleteResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthRoleDeleteResponse.wp_PbModelSizeOwned : AuthRoleDeleteResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthRoleDeleteResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthRoleDeleteResponse.wp_PbModelAppend : AuthRoleDeleteResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthRoleDeleteResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem AuthRoleDeleteResponse.wp_PbModelUnmarshal : AuthRoleDeleteResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthRoleDeleteResponse.PbModelUnmarshal.wp_proof
    (AuthRoleDeleteResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (AuthRoleDeleteResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode))

theorem AuthRoleDeleteResponse.wp_PbModelClone : AuthRoleDeleteResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthRoleDeleteResponse.PbModelClone.wp_proof
    (AuthRoleDeleteResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.AuthRoleDeleteResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthRoleDeleteRespC_codecOk_linked : PbCodecOk (pbAuthRoleDeleteRespC (GF := GF)) :=
  pbAuthRoleDeleteRespC_codecOk AuthRoleDeleteResponse.wp_PbModelSize AuthRoleDeleteResponse.wp_PbModelAppend
    AuthRoleDeleteResponse.PbModelIsInit.wp_proof AuthRoleDeleteResponse.PbModelIsNil.wp_proof AuthRoleDeleteResponse.wp_PbModelUnmarshal
    AuthRoleDeleteResponse.wp_PbModelClone

/-- **`etcdserverpb.AuthRoleDeleteResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthRoleDeleteRespC_ownedOk_linked : PbOwnedOk (pbAuthRoleDeleteRespC (GF := GF)) pbAuthRoleDeleteRespO :=
  pbAuthRoleDeleteRespC_ownedOk AuthRoleDeleteResponse.wp_PbModelSizeOwned AuthRoleDeleteResponse.wp_PbModelAppend
    AuthRoleDeleteResponse.PbModelIsInit.wp_proof AuthRoleDeleteResponse.PbModelIsNil.wp_proof AuthRoleDeleteResponse.wp_PbModelUnmarshal
    AuthRoleDeleteResponse.PbModelReset.wp_proof

/-- **`pbAuthRoleDeleteRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbAuthRoleDeleteRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbAuthRoleDeleteRespC (GF := GF)) pbAuthRoleDeleteRespO :=
  pbMarshalFailOk_of_total _ _ pbAuthRoleDeleteRespC_codecOk_linked
    pbAuthRoleDeleteRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem AuthRoleDeleteResponse.wp_PbModelAppendExact : AuthRoleDeleteResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  AuthRoleDeleteResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.AuthRoleDeleteResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthRoleDeleteRespC_exactOk_linked : PbExactOk (pbAuthRoleDeleteRespC (GF := GF)) pbAuthRoleDeleteRespO
    (fun c => (pbAuthRoleDeleteRespC (GF := GF)).data.marshals ((pbAuthRoleDeleteRespC (GF := GF)).data.modelOf c)) :=
  pbAuthRoleDeleteRespC_exactOk AuthRoleDeleteResponse.wp_PbModelSize AuthRoleDeleteResponse.wp_PbModelSizeOwned AuthRoleDeleteResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthRoleDeleteRespC_codecOk_linked
#print axioms pbAuthRoleDeleteRespC_ownedOk_linked
#print axioms pbAuthRoleDeleteRespC_exactOk_linked
#print axioms pbAuthRoleDeleteRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
