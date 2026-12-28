/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthRoleRevokePermissionResponse`, closed** (#37 S4.3 batch D, by the S4.1 recipe, 2026-12-03):
`pbAuthRoleRevokePermissionRespC_codecOk` and `pbAuthRoleRevokePermissionRespC_ownedOk` (`PbAuthRoleRevokePermissionResponseCodecOk.lean`) applied to the proofs of
`AuthRoleRevokePermissionResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleRevokePermissionResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionResponse__PbModelReset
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
theorem AuthRoleRevokePermissionResponse.wp_PbModelSize : AuthRoleRevokePermissionResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthRoleRevokePermissionResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthRoleRevokePermissionResponse.wp_PbModelSizeOwned : AuthRoleRevokePermissionResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthRoleRevokePermissionResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthRoleRevokePermissionResponse.wp_PbModelAppend : AuthRoleRevokePermissionResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthRoleRevokePermissionResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem AuthRoleRevokePermissionResponse.wp_PbModelUnmarshal : AuthRoleRevokePermissionResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthRoleRevokePermissionResponse.PbModelUnmarshal.wp_proof
    (AuthRoleRevokePermissionResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (AuthRoleRevokePermissionResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode))

theorem AuthRoleRevokePermissionResponse.wp_PbModelClone : AuthRoleRevokePermissionResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthRoleRevokePermissionResponse.PbModelClone.wp_proof
    (AuthRoleRevokePermissionResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.AuthRoleRevokePermissionResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthRoleRevokePermissionRespC_codecOk_linked : PbCodecOk (pbAuthRoleRevokePermissionRespC (GF := GF)) :=
  pbAuthRoleRevokePermissionRespC_codecOk AuthRoleRevokePermissionResponse.wp_PbModelSize AuthRoleRevokePermissionResponse.wp_PbModelAppend
    AuthRoleRevokePermissionResponse.PbModelIsInit.wp_proof AuthRoleRevokePermissionResponse.PbModelIsNil.wp_proof AuthRoleRevokePermissionResponse.wp_PbModelUnmarshal
    AuthRoleRevokePermissionResponse.wp_PbModelClone

/-- **`etcdserverpb.AuthRoleRevokePermissionResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthRoleRevokePermissionRespC_ownedOk_linked : PbOwnedOk (pbAuthRoleRevokePermissionRespC (GF := GF)) pbAuthRoleRevokePermissionRespO :=
  pbAuthRoleRevokePermissionRespC_ownedOk AuthRoleRevokePermissionResponse.wp_PbModelSizeOwned AuthRoleRevokePermissionResponse.wp_PbModelAppend
    AuthRoleRevokePermissionResponse.PbModelIsInit.wp_proof AuthRoleRevokePermissionResponse.PbModelIsNil.wp_proof AuthRoleRevokePermissionResponse.wp_PbModelUnmarshal
    AuthRoleRevokePermissionResponse.PbModelReset.wp_proof

/-- **`pbAuthRoleRevokePermissionRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbAuthRoleRevokePermissionRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbAuthRoleRevokePermissionRespC (GF := GF)) pbAuthRoleRevokePermissionRespO :=
  pbMarshalFailOk_of_total _ _ pbAuthRoleRevokePermissionRespC_codecOk_linked
    pbAuthRoleRevokePermissionRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem AuthRoleRevokePermissionResponse.wp_PbModelAppendExact : AuthRoleRevokePermissionResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  AuthRoleRevokePermissionResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.AuthRoleRevokePermissionResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthRoleRevokePermissionRespC_exactOk_linked : PbExactOk (pbAuthRoleRevokePermissionRespC (GF := GF)) pbAuthRoleRevokePermissionRespO
    (fun c => (pbAuthRoleRevokePermissionRespC (GF := GF)).data.marshals ((pbAuthRoleRevokePermissionRespC (GF := GF)).data.modelOf c)) :=
  pbAuthRoleRevokePermissionRespC_exactOk AuthRoleRevokePermissionResponse.wp_PbModelSize AuthRoleRevokePermissionResponse.wp_PbModelSizeOwned AuthRoleRevokePermissionResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthRoleRevokePermissionRespC_codecOk_linked
#print axioms pbAuthRoleRevokePermissionRespC_ownedOk_linked
#print axioms pbAuthRoleRevokePermissionRespC_exactOk_linked
#print axioms pbAuthRoleRevokePermissionRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
