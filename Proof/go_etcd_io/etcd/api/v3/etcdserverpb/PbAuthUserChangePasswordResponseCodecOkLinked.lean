/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthUserChangePasswordResponse`, closed** (#37 S4.3 batch D, by the S4.1 recipe, 2026-12-03):
`pbAuthUserChangePasswordRespC_codecOk` and `pbAuthUserChangePasswordRespC_ownedOk` (`PbAuthUserChangePasswordResponseCodecOk.lean`) applied to the proofs of
`AuthUserChangePasswordResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserChangePasswordResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordResponse__PbModelReset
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
theorem AuthUserChangePasswordResponse.wp_PbModelSize : AuthUserChangePasswordResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthUserChangePasswordResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthUserChangePasswordResponse.wp_PbModelSizeOwned : AuthUserChangePasswordResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthUserChangePasswordResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthUserChangePasswordResponse.wp_PbModelAppend : AuthUserChangePasswordResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthUserChangePasswordResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem AuthUserChangePasswordResponse.wp_PbModelUnmarshal : AuthUserChangePasswordResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthUserChangePasswordResponse.PbModelUnmarshal.wp_proof
    (AuthUserChangePasswordResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (AuthUserChangePasswordResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode))

theorem AuthUserChangePasswordResponse.wp_PbModelClone : AuthUserChangePasswordResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthUserChangePasswordResponse.PbModelClone.wp_proof
    (AuthUserChangePasswordResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.AuthUserChangePasswordResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthUserChangePasswordRespC_codecOk_linked : PbCodecOk (pbAuthUserChangePasswordRespC (GF := GF)) :=
  pbAuthUserChangePasswordRespC_codecOk AuthUserChangePasswordResponse.wp_PbModelSize AuthUserChangePasswordResponse.wp_PbModelAppend
    AuthUserChangePasswordResponse.PbModelIsInit.wp_proof AuthUserChangePasswordResponse.PbModelIsNil.wp_proof AuthUserChangePasswordResponse.wp_PbModelUnmarshal
    AuthUserChangePasswordResponse.wp_PbModelClone

/-- **`etcdserverpb.AuthUserChangePasswordResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthUserChangePasswordRespC_ownedOk_linked : PbOwnedOk (pbAuthUserChangePasswordRespC (GF := GF)) pbAuthUserChangePasswordRespO :=
  pbAuthUserChangePasswordRespC_ownedOk AuthUserChangePasswordResponse.wp_PbModelSizeOwned AuthUserChangePasswordResponse.wp_PbModelAppend
    AuthUserChangePasswordResponse.PbModelIsInit.wp_proof AuthUserChangePasswordResponse.PbModelIsNil.wp_proof AuthUserChangePasswordResponse.wp_PbModelUnmarshal
    AuthUserChangePasswordResponse.PbModelReset.wp_proof

/-- **`pbAuthUserChangePasswordRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbAuthUserChangePasswordRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbAuthUserChangePasswordRespC (GF := GF)) pbAuthUserChangePasswordRespO :=
  pbMarshalFailOk_of_total _ _ pbAuthUserChangePasswordRespC_codecOk_linked
    pbAuthUserChangePasswordRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem AuthUserChangePasswordResponse.wp_PbModelAppendExact : AuthUserChangePasswordResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  AuthUserChangePasswordResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.AuthUserChangePasswordResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthUserChangePasswordRespC_exactOk_linked : PbExactOk (pbAuthUserChangePasswordRespC (GF := GF)) pbAuthUserChangePasswordRespO
    (fun c => (pbAuthUserChangePasswordRespC (GF := GF)).data.marshals ((pbAuthUserChangePasswordRespC (GF := GF)).data.modelOf c)) :=
  pbAuthUserChangePasswordRespC_exactOk AuthUserChangePasswordResponse.wp_PbModelSize AuthUserChangePasswordResponse.wp_PbModelSizeOwned AuthUserChangePasswordResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthUserChangePasswordRespC_codecOk_linked
#print axioms pbAuthUserChangePasswordRespC_ownedOk_linked
#print axioms pbAuthUserChangePasswordRespC_exactOk_linked
#print axioms pbAuthUserChangePasswordRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
