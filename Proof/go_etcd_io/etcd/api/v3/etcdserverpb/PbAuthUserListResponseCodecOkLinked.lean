/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthUserListResponse`, closed** (#37 S4.3 batch H, by the S4.1 recipe, 2026-12-04):
`pbAuthUserListRespC_codecOk` and `pbAuthUserListRespC_ownedOk` (`PbAuthUserListResponseCodecOk.lean`) applied to the proofs of
`AuthUserListResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserListResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListResponse__PbModelReset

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
theorem AuthUserListResponse.wp_PbModelSize : AuthUserListResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthUserListResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthUserListResponse.wp_PbModelSizeOwned : AuthUserListResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthUserListResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthUserListResponse.wp_PbModelAppend : AuthUserListResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthUserListResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp
    ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem AuthUserListResponse.wp_PbModelUnmarshal : AuthUserListResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthUserListResponse.PbModelUnmarshal.wp_proof
    (AuthUserListResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (AuthUserListResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ValidUTF8.wp))

theorem AuthUserListResponse.wp_PbModelClone : AuthUserListResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthUserListResponse.PbModelClone.wp_proof
    (AuthUserListResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.AuthUserListResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthUserListRespC_codecOk_linked : PbCodecOk (pbAuthUserListRespC (GF := GF)) :=
  pbAuthUserListRespC_codecOk AuthUserListResponse.wp_PbModelSize AuthUserListResponse.wp_PbModelAppend
    AuthUserListResponse.PbModelIsInit.wp_proof AuthUserListResponse.PbModelIsNil.wp_proof AuthUserListResponse.wp_PbModelUnmarshal
    AuthUserListResponse.wp_PbModelClone

/-- **`etcdserverpb.AuthUserListResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthUserListRespC_ownedOk_linked : PbOwnedOk (pbAuthUserListRespC (GF := GF)) pbAuthUserListRespO :=
  pbAuthUserListRespC_ownedOk AuthUserListResponse.wp_PbModelSizeOwned AuthUserListResponse.wp_PbModelAppend
    AuthUserListResponse.PbModelIsInit.wp_proof AuthUserListResponse.PbModelIsNil.wp_proof AuthUserListResponse.wp_PbModelUnmarshal
    AuthUserListResponse.PbModelReset.wp_proof

open models_lab.pbcodec in
theorem AuthUserListResponse.wp_PbModelAppendExact : AuthUserListResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  AuthUserListResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp
    ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.AuthUserListResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthUserListRespC_exactOk_linked : PbExactOk (pbAuthUserListRespC (GF := GF)) pbAuthUserListRespO
    (fun c => (pbAuthUserListRespC (GF := GF)).data.marshals ((pbAuthUserListRespC (GF := GF)).data.modelOf c)) :=
  pbAuthUserListRespC_exactOk AuthUserListResponse.wp_PbModelSize AuthUserListResponse.wp_PbModelSizeOwned AuthUserListResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthUserListRespC_codecOk_linked
#print axioms pbAuthUserListRespC_ownedOk_linked
#print axioms pbAuthUserListRespC_exactOk_linked

end EtcdGrove
end Perennial
