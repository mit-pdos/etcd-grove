/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthEnableResponse`, closed** (#37 S4.3 batch D, by the S4.1 recipe, 2026-12-03):
`pbAuthEnableRespC_codecOk` and `pbAuthEnableRespC_ownedOk` (`PbAuthEnableResponseCodecOk.lean`) applied to the proofs of
`AuthEnableResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthEnableResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse__PbModelReset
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
theorem AuthEnableResponse.wp_PbModelSize : AuthEnableResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthEnableResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthEnableResponse.wp_PbModelSizeOwned : AuthEnableResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthEnableResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthEnableResponse.wp_PbModelAppend : AuthEnableResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthEnableResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem AuthEnableResponse.wp_PbModelUnmarshal : AuthEnableResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthEnableResponse.PbModelUnmarshal.wp_proof
    (AuthEnableResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (AuthEnableResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode))

theorem AuthEnableResponse.wp_PbModelClone : AuthEnableResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthEnableResponse.PbModelClone.wp_proof
    (AuthEnableResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.AuthEnableResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthEnableRespC_codecOk_linked : PbCodecOk (pbAuthEnableRespC (GF := GF)) :=
  pbAuthEnableRespC_codecOk AuthEnableResponse.wp_PbModelSize AuthEnableResponse.wp_PbModelAppend
    AuthEnableResponse.PbModelIsInit.wp_proof AuthEnableResponse.PbModelIsNil.wp_proof AuthEnableResponse.wp_PbModelUnmarshal
    AuthEnableResponse.wp_PbModelClone

/-- **`etcdserverpb.AuthEnableResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthEnableRespC_ownedOk_linked : PbOwnedOk (pbAuthEnableRespC (GF := GF)) pbAuthEnableRespO :=
  pbAuthEnableRespC_ownedOk AuthEnableResponse.wp_PbModelSizeOwned AuthEnableResponse.wp_PbModelAppend
    AuthEnableResponse.PbModelIsInit.wp_proof AuthEnableResponse.PbModelIsNil.wp_proof AuthEnableResponse.wp_PbModelUnmarshal
    AuthEnableResponse.PbModelReset.wp_proof

/-- **`pbAuthEnableRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbAuthEnableRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbAuthEnableRespC (GF := GF)) pbAuthEnableRespO :=
  pbMarshalFailOk_of_total _ _ pbAuthEnableRespC_codecOk_linked
    pbAuthEnableRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem AuthEnableResponse.wp_PbModelAppendExact : AuthEnableResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  AuthEnableResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.AuthEnableResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthEnableRespC_exactOk_linked : PbExactOk (pbAuthEnableRespC (GF := GF)) pbAuthEnableRespO
    (fun c => (pbAuthEnableRespC (GF := GF)).data.marshals ((pbAuthEnableRespC (GF := GF)).data.modelOf c)) :=
  pbAuthEnableRespC_exactOk AuthEnableResponse.wp_PbModelSize AuthEnableResponse.wp_PbModelSizeOwned AuthEnableResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthEnableRespC_codecOk_linked
#print axioms pbAuthEnableRespC_ownedOk_linked
#print axioms pbAuthEnableRespC_exactOk_linked
#print axioms pbAuthEnableRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
