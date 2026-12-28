/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthRoleListResponse`, closed** (#37 S4.3 batch H, by the S4.1 recipe, 2026-12-04):
`pbAuthRoleListRespC_codecOk` and `pbAuthRoleListRespC_ownedOk` (`PbAuthRoleListResponseCodecOk.lean`) applied to the proofs of
`AuthRoleListResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleListResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse__PbModelReset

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
theorem AuthRoleListResponse.wp_PbModelSize : AuthRoleListResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthRoleListResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthRoleListResponse.wp_PbModelSizeOwned : AuthRoleListResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthRoleListResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthRoleListResponse.wp_PbModelAppend : AuthRoleListResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthRoleListResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp
    ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem AuthRoleListResponse.wp_PbModelUnmarshal : AuthRoleListResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthRoleListResponse.PbModelUnmarshal.wp_proof
    (AuthRoleListResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (AuthRoleListResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ValidUTF8.wp))

theorem AuthRoleListResponse.wp_PbModelClone : AuthRoleListResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthRoleListResponse.PbModelClone.wp_proof
    (AuthRoleListResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.AuthRoleListResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthRoleListRespC_codecOk_linked : PbCodecOk (pbAuthRoleListRespC (GF := GF)) :=
  pbAuthRoleListRespC_codecOk AuthRoleListResponse.wp_PbModelSize AuthRoleListResponse.wp_PbModelAppend
    AuthRoleListResponse.PbModelIsInit.wp_proof AuthRoleListResponse.PbModelIsNil.wp_proof AuthRoleListResponse.wp_PbModelUnmarshal
    AuthRoleListResponse.wp_PbModelClone

/-- **`etcdserverpb.AuthRoleListResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthRoleListRespC_ownedOk_linked : PbOwnedOk (pbAuthRoleListRespC (GF := GF)) pbAuthRoleListRespO :=
  pbAuthRoleListRespC_ownedOk AuthRoleListResponse.wp_PbModelSizeOwned AuthRoleListResponse.wp_PbModelAppend
    AuthRoleListResponse.PbModelIsInit.wp_proof AuthRoleListResponse.PbModelIsNil.wp_proof AuthRoleListResponse.wp_PbModelUnmarshal
    AuthRoleListResponse.PbModelReset.wp_proof

open models_lab.pbcodec in
theorem AuthRoleListResponse.wp_PbModelAppendExact : AuthRoleListResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  AuthRoleListResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp
    ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.AuthRoleListResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthRoleListRespC_exactOk_linked : PbExactOk (pbAuthRoleListRespC (GF := GF)) pbAuthRoleListRespO
    (fun c => (pbAuthRoleListRespC (GF := GF)).data.marshals ((pbAuthRoleListRespC (GF := GF)).data.modelOf c)) :=
  pbAuthRoleListRespC_exactOk AuthRoleListResponse.wp_PbModelSize AuthRoleListResponse.wp_PbModelSizeOwned AuthRoleListResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthRoleListRespC_codecOk_linked
#print axioms pbAuthRoleListRespC_ownedOk_linked
#print axioms pbAuthRoleListRespC_exactOk_linked

end EtcdGrove
end Perennial
