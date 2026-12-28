/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthUserGetResponse`, closed** (#37 S4.3 batch H, by the S4.1 recipe, 2026-12-04):
`pbAuthUserGetRespC_codecOk` and `pbAuthUserGetRespC_ownedOk` (`PbAuthUserGetResponseCodecOk.lean`) applied to the proofs of
`AuthUserGetResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGetResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetResponse__PbModelReset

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
theorem AuthUserGetResponse.wp_PbModelSize : AuthUserGetResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthUserGetResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthUserGetResponse.wp_PbModelSizeOwned : AuthUserGetResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthUserGetResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthUserGetResponse.wp_PbModelAppend : AuthUserGetResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthUserGetResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp
    ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem AuthUserGetResponse.wp_PbModelUnmarshal : AuthUserGetResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthUserGetResponse.PbModelUnmarshal.wp_proof
    (AuthUserGetResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (AuthUserGetResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ValidUTF8.wp))

theorem AuthUserGetResponse.wp_PbModelClone : AuthUserGetResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthUserGetResponse.PbModelClone.wp_proof
    (AuthUserGetResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.AuthUserGetResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthUserGetRespC_codecOk_linked : PbCodecOk (pbAuthUserGetRespC (GF := GF)) :=
  pbAuthUserGetRespC_codecOk AuthUserGetResponse.wp_PbModelSize AuthUserGetResponse.wp_PbModelAppend
    AuthUserGetResponse.PbModelIsInit.wp_proof AuthUserGetResponse.PbModelIsNil.wp_proof AuthUserGetResponse.wp_PbModelUnmarshal
    AuthUserGetResponse.wp_PbModelClone

/-- **`etcdserverpb.AuthUserGetResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthUserGetRespC_ownedOk_linked : PbOwnedOk (pbAuthUserGetRespC (GF := GF)) pbAuthUserGetRespO :=
  pbAuthUserGetRespC_ownedOk AuthUserGetResponse.wp_PbModelSizeOwned AuthUserGetResponse.wp_PbModelAppend
    AuthUserGetResponse.PbModelIsInit.wp_proof AuthUserGetResponse.PbModelIsNil.wp_proof AuthUserGetResponse.wp_PbModelUnmarshal
    AuthUserGetResponse.PbModelReset.wp_proof

open models_lab.pbcodec in
theorem AuthUserGetResponse.wp_PbModelAppendExact : AuthUserGetResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  AuthUserGetResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp
    ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.AuthUserGetResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthUserGetRespC_exactOk_linked : PbExactOk (pbAuthUserGetRespC (GF := GF)) pbAuthUserGetRespO
    (fun c => (pbAuthUserGetRespC (GF := GF)).data.marshals ((pbAuthUserGetRespC (GF := GF)).data.modelOf c)) :=
  pbAuthUserGetRespC_exactOk AuthUserGetResponse.wp_PbModelSize AuthUserGetResponse.wp_PbModelSizeOwned AuthUserGetResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthUserGetRespC_codecOk_linked
#print axioms pbAuthUserGetRespC_ownedOk_linked
#print axioms pbAuthUserGetRespC_exactOk_linked

end EtcdGrove
end Perennial
