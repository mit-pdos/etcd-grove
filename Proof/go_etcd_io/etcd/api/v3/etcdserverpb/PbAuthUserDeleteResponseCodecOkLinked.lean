/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthUserDeleteResponse`, closed** (#37 S4.3 batch D, by the S4.1 recipe, 2026-12-03):
`pbAuthUserDeleteRespC_codecOk` and `pbAuthUserDeleteRespC_ownedOk` (`PbAuthUserDeleteResponseCodecOk.lean`) applied to the proofs of
`AuthUserDeleteResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserDeleteResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse__PbModelReset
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
theorem AuthUserDeleteResponse.wp_PbModelSize : AuthUserDeleteResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthUserDeleteResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthUserDeleteResponse.wp_PbModelSizeOwned : AuthUserDeleteResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthUserDeleteResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthUserDeleteResponse.wp_PbModelAppend : AuthUserDeleteResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthUserDeleteResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem AuthUserDeleteResponse.wp_PbModelUnmarshal : AuthUserDeleteResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthUserDeleteResponse.PbModelUnmarshal.wp_proof
    (AuthUserDeleteResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (AuthUserDeleteResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode))

theorem AuthUserDeleteResponse.wp_PbModelClone : AuthUserDeleteResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthUserDeleteResponse.PbModelClone.wp_proof
    (AuthUserDeleteResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.AuthUserDeleteResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthUserDeleteRespC_codecOk_linked : PbCodecOk (pbAuthUserDeleteRespC (GF := GF)) :=
  pbAuthUserDeleteRespC_codecOk AuthUserDeleteResponse.wp_PbModelSize AuthUserDeleteResponse.wp_PbModelAppend
    AuthUserDeleteResponse.PbModelIsInit.wp_proof AuthUserDeleteResponse.PbModelIsNil.wp_proof AuthUserDeleteResponse.wp_PbModelUnmarshal
    AuthUserDeleteResponse.wp_PbModelClone

/-- **`etcdserverpb.AuthUserDeleteResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthUserDeleteRespC_ownedOk_linked : PbOwnedOk (pbAuthUserDeleteRespC (GF := GF)) pbAuthUserDeleteRespO :=
  pbAuthUserDeleteRespC_ownedOk AuthUserDeleteResponse.wp_PbModelSizeOwned AuthUserDeleteResponse.wp_PbModelAppend
    AuthUserDeleteResponse.PbModelIsInit.wp_proof AuthUserDeleteResponse.PbModelIsNil.wp_proof AuthUserDeleteResponse.wp_PbModelUnmarshal
    AuthUserDeleteResponse.PbModelReset.wp_proof

/-- **`pbAuthUserDeleteRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbAuthUserDeleteRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbAuthUserDeleteRespC (GF := GF)) pbAuthUserDeleteRespO :=
  pbMarshalFailOk_of_total _ _ pbAuthUserDeleteRespC_codecOk_linked
    pbAuthUserDeleteRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem AuthUserDeleteResponse.wp_PbModelAppendExact : AuthUserDeleteResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  AuthUserDeleteResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.AuthUserDeleteResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthUserDeleteRespC_exactOk_linked : PbExactOk (pbAuthUserDeleteRespC (GF := GF)) pbAuthUserDeleteRespO
    (fun c => (pbAuthUserDeleteRespC (GF := GF)).data.marshals ((pbAuthUserDeleteRespC (GF := GF)).data.modelOf c)) :=
  pbAuthUserDeleteRespC_exactOk AuthUserDeleteResponse.wp_PbModelSize AuthUserDeleteResponse.wp_PbModelSizeOwned AuthUserDeleteResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthUserDeleteRespC_codecOk_linked
#print axioms pbAuthUserDeleteRespC_ownedOk_linked
#print axioms pbAuthUserDeleteRespC_exactOk_linked
#print axioms pbAuthUserDeleteRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
