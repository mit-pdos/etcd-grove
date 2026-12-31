/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthStatusResponse`, closed** (#37 S4.3 batch H, from `LeaseKeepAliveResponse`'s (batch B), by the S4.1 recipe, 2026-12-03):
`pbAuthStatusRespC_codecOk` and `pbAuthStatusRespC_ownedOk` (`PbAuthStatusResponseCodecOk.lean`) applied to the proofs of
`AuthStatusResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthStatusResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusResponse__PbModelReset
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
theorem AuthStatusResponse.wp_PbModelSize : AuthStatusResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthStatusResponse.PbModelSize.wp_proof SizeVarint.wp EncodeBool.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthStatusResponse.wp_PbModelSizeOwned : AuthStatusResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthStatusResponse.PbModelSize.wp_proofOwned SizeVarint.wp EncodeBool.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthStatusResponse.wp_PbModelAppend : AuthStatusResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthStatusResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp EncodeBool.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem AuthStatusResponse.wp_PbModelUnmarshal : AuthStatusResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthStatusResponse.PbModelUnmarshal.wp_proof
    (AuthStatusResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (AuthStatusResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ConsumeVarint.wp))

theorem AuthStatusResponse.wp_PbModelClone : AuthStatusResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthStatusResponse.PbModelClone.wp_proof
    (AuthStatusResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.AuthStatusResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthStatusRespC_codecOk_linked : PbCodecOk (pbAuthStatusRespC (GF := GF)) :=
  pbAuthStatusRespC_codecOk AuthStatusResponse.wp_PbModelSize AuthStatusResponse.wp_PbModelAppend
    AuthStatusResponse.PbModelIsInit.wp_proof AuthStatusResponse.PbModelIsNil.wp_proof AuthStatusResponse.wp_PbModelUnmarshal
    AuthStatusResponse.wp_PbModelClone

/-- **`etcdserverpb.AuthStatusResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthStatusRespC_ownedOk_linked : PbOwnedOk (pbAuthStatusRespC (GF := GF)) pbAuthStatusRespO :=
  pbAuthStatusRespC_ownedOk AuthStatusResponse.wp_PbModelSizeOwned AuthStatusResponse.wp_PbModelAppend
    AuthStatusResponse.PbModelIsInit.wp_proof AuthStatusResponse.PbModelIsNil.wp_proof AuthStatusResponse.wp_PbModelUnmarshal
    AuthStatusResponse.PbModelReset.wp_proof

/-- **`pbAuthStatusRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbAuthStatusRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbAuthStatusRespC (GF := GF)) pbAuthStatusRespO :=
  pbMarshalFailOk_of_total _ _ pbAuthStatusRespC_codecOk_linked
    pbAuthStatusRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem AuthStatusResponse.wp_PbModelAppendExact : AuthStatusResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  AuthStatusResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp EncodeBool.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.AuthStatusResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthStatusRespC_exactOk_linked : PbExactOk (pbAuthStatusRespC (GF := GF)) pbAuthStatusRespO
    (fun c => (pbAuthStatusRespC (GF := GF)).data.marshals ((pbAuthStatusRespC (GF := GF)).data.modelOf c)) :=
  pbAuthStatusRespC_exactOk AuthStatusResponse.wp_PbModelSize AuthStatusResponse.wp_PbModelSizeOwned AuthStatusResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthStatusRespC_codecOk_linked
#print axioms pbAuthStatusRespC_ownedOk_linked
#print axioms pbAuthStatusRespC_exactOk_linked
#print axioms pbAuthStatusRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
