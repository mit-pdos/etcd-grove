/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthRoleGrantPermissionResponse`, closed** (#37 S4.3 batch D, by the S4.1 recipe, 2026-12-03):
`pbAuthRoleGrantPermissionRespC_codecOk` and `pbAuthRoleGrantPermissionRespC_ownedOk` (`PbAuthRoleGrantPermissionResponseCodecOk.lean`) applied to the proofs of
`AuthRoleGrantPermissionResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse__PbModelReset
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
theorem AuthRoleGrantPermissionResponse.wp_PbModelSize : AuthRoleGrantPermissionResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthRoleGrantPermissionResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthRoleGrantPermissionResponse.wp_PbModelSizeOwned : AuthRoleGrantPermissionResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthRoleGrantPermissionResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthRoleGrantPermissionResponse.wp_PbModelAppend : AuthRoleGrantPermissionResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthRoleGrantPermissionResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem AuthRoleGrantPermissionResponse.wp_PbModelUnmarshal : AuthRoleGrantPermissionResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthRoleGrantPermissionResponse.PbModelUnmarshal.wp_proof
    (AuthRoleGrantPermissionResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (AuthRoleGrantPermissionResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode))

theorem AuthRoleGrantPermissionResponse.wp_PbModelClone : AuthRoleGrantPermissionResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthRoleGrantPermissionResponse.PbModelClone.wp_proof
    (AuthRoleGrantPermissionResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.AuthRoleGrantPermissionResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthRoleGrantPermissionRespC_codecOk_linked : PbCodecOk (pbAuthRoleGrantPermissionRespC (GF := GF)) :=
  pbAuthRoleGrantPermissionRespC_codecOk AuthRoleGrantPermissionResponse.wp_PbModelSize AuthRoleGrantPermissionResponse.wp_PbModelAppend
    AuthRoleGrantPermissionResponse.PbModelIsInit.wp_proof AuthRoleGrantPermissionResponse.PbModelIsNil.wp_proof AuthRoleGrantPermissionResponse.wp_PbModelUnmarshal
    AuthRoleGrantPermissionResponse.wp_PbModelClone

/-- **`etcdserverpb.AuthRoleGrantPermissionResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthRoleGrantPermissionRespC_ownedOk_linked : PbOwnedOk (pbAuthRoleGrantPermissionRespC (GF := GF)) pbAuthRoleGrantPermissionRespO :=
  pbAuthRoleGrantPermissionRespC_ownedOk AuthRoleGrantPermissionResponse.wp_PbModelSizeOwned AuthRoleGrantPermissionResponse.wp_PbModelAppend
    AuthRoleGrantPermissionResponse.PbModelIsInit.wp_proof AuthRoleGrantPermissionResponse.PbModelIsNil.wp_proof AuthRoleGrantPermissionResponse.wp_PbModelUnmarshal
    AuthRoleGrantPermissionResponse.PbModelReset.wp_proof

/-- **`pbAuthRoleGrantPermissionRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbAuthRoleGrantPermissionRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbAuthRoleGrantPermissionRespC (GF := GF)) pbAuthRoleGrantPermissionRespO :=
  pbMarshalFailOk_of_total _ _ pbAuthRoleGrantPermissionRespC_codecOk_linked
    pbAuthRoleGrantPermissionRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem AuthRoleGrantPermissionResponse.wp_PbModelAppendExact : AuthRoleGrantPermissionResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  AuthRoleGrantPermissionResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.AuthRoleGrantPermissionResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthRoleGrantPermissionRespC_exactOk_linked : PbExactOk (pbAuthRoleGrantPermissionRespC (GF := GF)) pbAuthRoleGrantPermissionRespO
    (fun c => (pbAuthRoleGrantPermissionRespC (GF := GF)).data.marshals ((pbAuthRoleGrantPermissionRespC (GF := GF)).data.modelOf c)) :=
  pbAuthRoleGrantPermissionRespC_exactOk AuthRoleGrantPermissionResponse.wp_PbModelSize AuthRoleGrantPermissionResponse.wp_PbModelSizeOwned AuthRoleGrantPermissionResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthRoleGrantPermissionRespC_codecOk_linked
#print axioms pbAuthRoleGrantPermissionRespC_ownedOk_linked
#print axioms pbAuthRoleGrantPermissionRespC_exactOk_linked
#print axioms pbAuthRoleGrantPermissionRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
