/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthUserRevokeRoleResponse`, closed** (#37 S4.3 batch D, by the S4.1 recipe, 2026-12-03):
`pbAuthUserRevokeRoleRespC_codecOk` and `pbAuthUserRevokeRoleRespC_ownedOk` (`PbAuthUserRevokeRoleResponseCodecOk.lean`) applied to the proofs of
`AuthUserRevokeRoleResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserRevokeRoleResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleResponse__PbModelReset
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
theorem AuthUserRevokeRoleResponse.wp_PbModelSize : AuthUserRevokeRoleResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthUserRevokeRoleResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthUserRevokeRoleResponse.wp_PbModelSizeOwned : AuthUserRevokeRoleResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthUserRevokeRoleResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthUserRevokeRoleResponse.wp_PbModelAppend : AuthUserRevokeRoleResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthUserRevokeRoleResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem AuthUserRevokeRoleResponse.wp_PbModelUnmarshal : AuthUserRevokeRoleResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthUserRevokeRoleResponse.PbModelUnmarshal.wp_proof
    (AuthUserRevokeRoleResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (AuthUserRevokeRoleResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode))

theorem AuthUserRevokeRoleResponse.wp_PbModelClone : AuthUserRevokeRoleResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthUserRevokeRoleResponse.PbModelClone.wp_proof
    (AuthUserRevokeRoleResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.AuthUserRevokeRoleResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthUserRevokeRoleRespC_codecOk_linked : PbCodecOk (pbAuthUserRevokeRoleRespC (GF := GF)) :=
  pbAuthUserRevokeRoleRespC_codecOk AuthUserRevokeRoleResponse.wp_PbModelSize AuthUserRevokeRoleResponse.wp_PbModelAppend
    AuthUserRevokeRoleResponse.PbModelIsInit.wp_proof AuthUserRevokeRoleResponse.PbModelIsNil.wp_proof AuthUserRevokeRoleResponse.wp_PbModelUnmarshal
    AuthUserRevokeRoleResponse.wp_PbModelClone

/-- **`etcdserverpb.AuthUserRevokeRoleResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthUserRevokeRoleRespC_ownedOk_linked : PbOwnedOk (pbAuthUserRevokeRoleRespC (GF := GF)) pbAuthUserRevokeRoleRespO :=
  pbAuthUserRevokeRoleRespC_ownedOk AuthUserRevokeRoleResponse.wp_PbModelSizeOwned AuthUserRevokeRoleResponse.wp_PbModelAppend
    AuthUserRevokeRoleResponse.PbModelIsInit.wp_proof AuthUserRevokeRoleResponse.PbModelIsNil.wp_proof AuthUserRevokeRoleResponse.wp_PbModelUnmarshal
    AuthUserRevokeRoleResponse.PbModelReset.wp_proof

/-- **`pbAuthUserRevokeRoleRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbAuthUserRevokeRoleRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbAuthUserRevokeRoleRespC (GF := GF)) pbAuthUserRevokeRoleRespO :=
  pbMarshalFailOk_of_total _ _ pbAuthUserRevokeRoleRespC_codecOk_linked
    pbAuthUserRevokeRoleRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem AuthUserRevokeRoleResponse.wp_PbModelAppendExact : AuthUserRevokeRoleResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  AuthUserRevokeRoleResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.AuthUserRevokeRoleResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthUserRevokeRoleRespC_exactOk_linked : PbExactOk (pbAuthUserRevokeRoleRespC (GF := GF)) pbAuthUserRevokeRoleRespO
    (fun c => (pbAuthUserRevokeRoleRespC (GF := GF)).data.marshals ((pbAuthUserRevokeRoleRespC (GF := GF)).data.modelOf c)) :=
  pbAuthUserRevokeRoleRespC_exactOk AuthUserRevokeRoleResponse.wp_PbModelSize AuthUserRevokeRoleResponse.wp_PbModelSizeOwned AuthUserRevokeRoleResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthUserRevokeRoleRespC_codecOk_linked
#print axioms pbAuthUserRevokeRoleRespC_ownedOk_linked
#print axioms pbAuthUserRevokeRoleRespC_exactOk_linked
#print axioms pbAuthUserRevokeRoleRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
