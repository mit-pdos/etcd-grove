/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthRoleGetResponse`, closed** (#37 S4.3 batch H, 2026-12-04, by the S4.1 recipe: `LeaseLeasesResponse`'s files with the elements `authpb.Permission`):
`pbAuthRoleGetRespC_codecOk` and `pbAuthRoleGetRespC_ownedOk` (`PbAuthRoleGetResponseCodecOk.lean`) applied to the proofs of
`AuthRoleGetResponse`'s generated methods and of its sub-messages' (`ResponseHeader`, linked in `PbPutResponseCodecOkLinked.lean`; `Permission`, in
`PbPermissionCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGetResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbPermissionCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetResponse__PbModelReset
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
theorem AuthRoleGetResponse.wp_PbModelSize : AuthRoleGetResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthRoleGetResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    Permission.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthRoleGetResponse.wp_PbModelSizeOwned : AuthRoleGetResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthRoleGetResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    Permission.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthRoleGetResponse.wp_PbModelAppend : AuthRoleGetResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthRoleGetResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend Permission.wp_PbModelSize Permission.wp_PbModelAppend

open models_lab.pbcodec in
theorem AuthRoleGetResponse.wp_PbModelUnmarshal : AuthRoleGetResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthRoleGetResponse.PbModelUnmarshal.wp_proof
    (AuthRoleGetResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (AuthRoleGetResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode Permission.wp_PbModelDecode))

theorem AuthRoleGetResponse.wp_PbModelClone : AuthRoleGetResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthRoleGetResponse.PbModelClone.wp_proof
    (AuthRoleGetResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof
      Permission.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.AuthRoleGetResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthRoleGetRespC_codecOk_linked : PbCodecOk (pbAuthRoleGetRespC (GF := GF)) :=
  pbAuthRoleGetRespC_codecOk AuthRoleGetResponse.wp_PbModelSize AuthRoleGetResponse.wp_PbModelAppend
    AuthRoleGetResponse.PbModelIsInit.wp_proof AuthRoleGetResponse.PbModelIsNil.wp_proof AuthRoleGetResponse.wp_PbModelUnmarshal
    AuthRoleGetResponse.wp_PbModelClone

/-- **`etcdserverpb.AuthRoleGetResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthRoleGetRespC_ownedOk_linked : PbOwnedOk (pbAuthRoleGetRespC (GF := GF)) pbAuthRoleGetRespO :=
  pbAuthRoleGetRespC_ownedOk AuthRoleGetResponse.wp_PbModelSizeOwned AuthRoleGetResponse.wp_PbModelAppend
    AuthRoleGetResponse.PbModelIsInit.wp_proof AuthRoleGetResponse.PbModelIsNil.wp_proof AuthRoleGetResponse.wp_PbModelUnmarshal
    AuthRoleGetResponse.PbModelReset.wp_proof

/-- **`pbAuthRoleGetRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbAuthRoleGetRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbAuthRoleGetRespC (GF := GF)) pbAuthRoleGetRespO :=
  pbMarshalFailOk_of_total _ _ pbAuthRoleGetRespC_codecOk_linked
    pbAuthRoleGetRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem AuthRoleGetResponse.wp_PbModelAppendExact : AuthRoleGetResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  AuthRoleGetResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend Permission.wp_PbModelSize Permission.wp_PbModelAppend

/-- **`etcdserverpb.AuthRoleGetResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthRoleGetRespC_exactOk_linked : PbExactOk (pbAuthRoleGetRespC (GF := GF)) pbAuthRoleGetRespO
    (fun c => (pbAuthRoleGetRespC (GF := GF)).data.marshals ((pbAuthRoleGetRespC (GF := GF)).data.modelOf c)) :=
  pbAuthRoleGetRespC_exactOk AuthRoleGetResponse.wp_PbModelSize AuthRoleGetResponse.wp_PbModelSizeOwned AuthRoleGetResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthRoleGetRespC_codecOk_linked
#print axioms pbAuthRoleGetRespC_ownedOk_linked
#print axioms pbAuthRoleGetRespC_exactOk_linked
#print axioms pbAuthRoleGetRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
