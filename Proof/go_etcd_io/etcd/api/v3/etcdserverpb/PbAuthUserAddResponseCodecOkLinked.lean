/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthUserAddResponse`, closed** (#37 S4.3 batch B, by the S4.1 recipe, 2026-12-03):
`pbAuthUserAddRespC_codecOk` and `pbAuthUserAddRespC_ownedOk` (`PbAuthUserAddResponseCodecOk.lean`) applied to the proofs of
`AuthUserAddResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserAddResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse__PbModelReset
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
theorem AuthUserAddResponse.wp_PbModelSize : AuthUserAddResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthUserAddResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthUserAddResponse.wp_PbModelSizeOwned : AuthUserAddResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthUserAddResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthUserAddResponse.wp_PbModelAppend : AuthUserAddResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthUserAddResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem AuthUserAddResponse.wp_PbModelUnmarshal : AuthUserAddResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthUserAddResponse.PbModelUnmarshal.wp_proof
    (AuthUserAddResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (AuthUserAddResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode))

theorem AuthUserAddResponse.wp_PbModelClone : AuthUserAddResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthUserAddResponse.PbModelClone.wp_proof
    (AuthUserAddResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.AuthUserAddResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthUserAddRespC_codecOk_linked : PbCodecOk (pbAuthUserAddRespC (GF := GF)) :=
  pbAuthUserAddRespC_codecOk AuthUserAddResponse.wp_PbModelSize AuthUserAddResponse.wp_PbModelAppend
    AuthUserAddResponse.PbModelIsInit.wp_proof AuthUserAddResponse.PbModelIsNil.wp_proof AuthUserAddResponse.wp_PbModelUnmarshal
    AuthUserAddResponse.wp_PbModelClone

/-- **`etcdserverpb.AuthUserAddResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthUserAddRespC_ownedOk_linked : PbOwnedOk (pbAuthUserAddRespC (GF := GF)) pbAuthUserAddRespO :=
  pbAuthUserAddRespC_ownedOk AuthUserAddResponse.wp_PbModelSizeOwned AuthUserAddResponse.wp_PbModelAppend
    AuthUserAddResponse.PbModelIsInit.wp_proof AuthUserAddResponse.PbModelIsNil.wp_proof AuthUserAddResponse.wp_PbModelUnmarshal
    AuthUserAddResponse.PbModelReset.wp_proof

/-- **`pbAuthUserAddRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbAuthUserAddRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbAuthUserAddRespC (GF := GF)) pbAuthUserAddRespO :=
  pbMarshalFailOk_of_total _ _ pbAuthUserAddRespC_codecOk_linked
    pbAuthUserAddRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem AuthUserAddResponse.wp_PbModelAppendExact : AuthUserAddResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  AuthUserAddResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.AuthUserAddResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthUserAddRespC_exactOk_linked : PbExactOk (pbAuthUserAddRespC (GF := GF)) pbAuthUserAddRespO
    (fun c => (pbAuthUserAddRespC (GF := GF)).data.marshals ((pbAuthUserAddRespC (GF := GF)).data.modelOf c)) :=
  pbAuthUserAddRespC_exactOk AuthUserAddResponse.wp_PbModelSize AuthUserAddResponse.wp_PbModelSizeOwned AuthUserAddResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthUserAddRespC_codecOk_linked
#print axioms pbAuthUserAddRespC_ownedOk_linked
#print axioms pbAuthUserAddRespC_exactOk_linked
#print axioms pbAuthUserAddRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
