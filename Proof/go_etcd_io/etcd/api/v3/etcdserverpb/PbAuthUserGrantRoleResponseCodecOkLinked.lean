/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthUserGrantRoleResponse`, closed** (#37 S4.3 batch D, by the S4.1 recipe, 2026-12-03):
`pbAuthUserGrantRoleRespC_codecOk` and `pbAuthUserGrantRoleRespC_ownedOk` (`PbAuthUserGrantRoleResponseCodecOk.lean`) applied to the proofs of
`AuthUserGrantRoleResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGrantRoleResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse__PbModelReset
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
theorem AuthUserGrantRoleResponse.wp_PbModelSize : AuthUserGrantRoleResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthUserGrantRoleResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthUserGrantRoleResponse.wp_PbModelSizeOwned : AuthUserGrantRoleResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthUserGrantRoleResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthUserGrantRoleResponse.wp_PbModelAppend : AuthUserGrantRoleResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthUserGrantRoleResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem AuthUserGrantRoleResponse.wp_PbModelUnmarshal : AuthUserGrantRoleResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthUserGrantRoleResponse.PbModelUnmarshal.wp_proof
    (AuthUserGrantRoleResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (AuthUserGrantRoleResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode))

theorem AuthUserGrantRoleResponse.wp_PbModelClone : AuthUserGrantRoleResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthUserGrantRoleResponse.PbModelClone.wp_proof
    (AuthUserGrantRoleResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.AuthUserGrantRoleResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthUserGrantRoleRespC_codecOk_linked : PbCodecOk (pbAuthUserGrantRoleRespC (GF := GF)) :=
  pbAuthUserGrantRoleRespC_codecOk AuthUserGrantRoleResponse.wp_PbModelSize AuthUserGrantRoleResponse.wp_PbModelAppend
    AuthUserGrantRoleResponse.PbModelIsInit.wp_proof AuthUserGrantRoleResponse.PbModelIsNil.wp_proof AuthUserGrantRoleResponse.wp_PbModelUnmarshal
    AuthUserGrantRoleResponse.wp_PbModelClone

/-- **`etcdserverpb.AuthUserGrantRoleResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthUserGrantRoleRespC_ownedOk_linked : PbOwnedOk (pbAuthUserGrantRoleRespC (GF := GF)) pbAuthUserGrantRoleRespO :=
  pbAuthUserGrantRoleRespC_ownedOk AuthUserGrantRoleResponse.wp_PbModelSizeOwned AuthUserGrantRoleResponse.wp_PbModelAppend
    AuthUserGrantRoleResponse.PbModelIsInit.wp_proof AuthUserGrantRoleResponse.PbModelIsNil.wp_proof AuthUserGrantRoleResponse.wp_PbModelUnmarshal
    AuthUserGrantRoleResponse.PbModelReset.wp_proof

/-- **`pbAuthUserGrantRoleRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbAuthUserGrantRoleRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbAuthUserGrantRoleRespC (GF := GF)) pbAuthUserGrantRoleRespO :=
  pbMarshalFailOk_of_total _ _ pbAuthUserGrantRoleRespC_codecOk_linked
    pbAuthUserGrantRoleRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem AuthUserGrantRoleResponse.wp_PbModelAppendExact : AuthUserGrantRoleResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  AuthUserGrantRoleResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.AuthUserGrantRoleResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthUserGrantRoleRespC_exactOk_linked : PbExactOk (pbAuthUserGrantRoleRespC (GF := GF)) pbAuthUserGrantRoleRespO
    (fun c => (pbAuthUserGrantRoleRespC (GF := GF)).data.marshals ((pbAuthUserGrantRoleRespC (GF := GF)).data.modelOf c)) :=
  pbAuthUserGrantRoleRespC_exactOk AuthUserGrantRoleResponse.wp_PbModelSize AuthUserGrantRoleResponse.wp_PbModelSizeOwned AuthUserGrantRoleResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthUserGrantRoleRespC_codecOk_linked
#print axioms pbAuthUserGrantRoleRespC_ownedOk_linked
#print axioms pbAuthUserGrantRoleRespC_exactOk_linked
#print axioms pbAuthUserGrantRoleRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
