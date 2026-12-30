/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthRoleAddResponse`, closed** (#37 S4.3 batch B, by the S4.1 recipe, 2026-12-03):
`pbAuthRoleAddRespC_codecOk` and `pbAuthRoleAddRespC_ownedOk` (`PbAuthRoleAddResponseCodecOk.lean`) applied to the proofs of
`AuthRoleAddResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleAddResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse__PbModelReset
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
theorem AuthRoleAddResponse.wp_PbModelSize : AuthRoleAddResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthRoleAddResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthRoleAddResponse.wp_PbModelSizeOwned : AuthRoleAddResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthRoleAddResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthRoleAddResponse.wp_PbModelAppend : AuthRoleAddResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthRoleAddResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem AuthRoleAddResponse.wp_PbModelUnmarshal : AuthRoleAddResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthRoleAddResponse.PbModelUnmarshal.wp_proof
    (AuthRoleAddResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (AuthRoleAddResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode))

theorem AuthRoleAddResponse.wp_PbModelClone : AuthRoleAddResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthRoleAddResponse.PbModelClone.wp_proof
    (AuthRoleAddResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.AuthRoleAddResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthRoleAddRespC_codecOk_linked : PbCodecOk (pbAuthRoleAddRespC (GF := GF)) :=
  pbAuthRoleAddRespC_codecOk AuthRoleAddResponse.wp_PbModelSize AuthRoleAddResponse.wp_PbModelAppend
    AuthRoleAddResponse.PbModelIsInit.wp_proof AuthRoleAddResponse.PbModelIsNil.wp_proof AuthRoleAddResponse.wp_PbModelUnmarshal
    AuthRoleAddResponse.wp_PbModelClone

/-- **`etcdserverpb.AuthRoleAddResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthRoleAddRespC_ownedOk_linked : PbOwnedOk (pbAuthRoleAddRespC (GF := GF)) pbAuthRoleAddRespO :=
  pbAuthRoleAddRespC_ownedOk AuthRoleAddResponse.wp_PbModelSizeOwned AuthRoleAddResponse.wp_PbModelAppend
    AuthRoleAddResponse.PbModelIsInit.wp_proof AuthRoleAddResponse.PbModelIsNil.wp_proof AuthRoleAddResponse.wp_PbModelUnmarshal
    AuthRoleAddResponse.PbModelReset.wp_proof

/-- **`pbAuthRoleAddRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbAuthRoleAddRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbAuthRoleAddRespC (GF := GF)) pbAuthRoleAddRespO :=
  pbMarshalFailOk_of_total _ _ pbAuthRoleAddRespC_codecOk_linked
    pbAuthRoleAddRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem AuthRoleAddResponse.wp_PbModelAppendExact : AuthRoleAddResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  AuthRoleAddResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.AuthRoleAddResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthRoleAddRespC_exactOk_linked : PbExactOk (pbAuthRoleAddRespC (GF := GF)) pbAuthRoleAddRespO
    (fun c => (pbAuthRoleAddRespC (GF := GF)).data.marshals ((pbAuthRoleAddRespC (GF := GF)).data.modelOf c)) :=
  pbAuthRoleAddRespC_exactOk AuthRoleAddResponse.wp_PbModelSize AuthRoleAddResponse.wp_PbModelSizeOwned AuthRoleAddResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthRoleAddRespC_codecOk_linked
#print axioms pbAuthRoleAddRespC_ownedOk_linked
#print axioms pbAuthRoleAddRespC_exactOk_linked
#print axioms pbAuthRoleAddRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
