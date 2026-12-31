/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthDisableResponse`, closed** (#37 S4.3 batch D, by the S4.1 recipe, 2026-12-03):
`pbAuthDisableRespC_codecOk` and `pbAuthDisableRespC_ownedOk` (`PbAuthDisableResponseCodecOk.lean`) applied to the proofs of
`AuthDisableResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthDisableResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableResponse__PbModelReset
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
theorem AuthDisableResponse.wp_PbModelSize : AuthDisableResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthDisableResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthDisableResponse.wp_PbModelSizeOwned : AuthDisableResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthDisableResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthDisableResponse.wp_PbModelAppend : AuthDisableResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthDisableResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem AuthDisableResponse.wp_PbModelUnmarshal : AuthDisableResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthDisableResponse.PbModelUnmarshal.wp_proof
    (AuthDisableResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (AuthDisableResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode))

theorem AuthDisableResponse.wp_PbModelClone : AuthDisableResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthDisableResponse.PbModelClone.wp_proof
    (AuthDisableResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.AuthDisableResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthDisableRespC_codecOk_linked : PbCodecOk (pbAuthDisableRespC (GF := GF)) :=
  pbAuthDisableRespC_codecOk AuthDisableResponse.wp_PbModelSize AuthDisableResponse.wp_PbModelAppend
    AuthDisableResponse.PbModelIsInit.wp_proof AuthDisableResponse.PbModelIsNil.wp_proof AuthDisableResponse.wp_PbModelUnmarshal
    AuthDisableResponse.wp_PbModelClone

/-- **`etcdserverpb.AuthDisableResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthDisableRespC_ownedOk_linked : PbOwnedOk (pbAuthDisableRespC (GF := GF)) pbAuthDisableRespO :=
  pbAuthDisableRespC_ownedOk AuthDisableResponse.wp_PbModelSizeOwned AuthDisableResponse.wp_PbModelAppend
    AuthDisableResponse.PbModelIsInit.wp_proof AuthDisableResponse.PbModelIsNil.wp_proof AuthDisableResponse.wp_PbModelUnmarshal
    AuthDisableResponse.PbModelReset.wp_proof

/-- **`pbAuthDisableRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbAuthDisableRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbAuthDisableRespC (GF := GF)) pbAuthDisableRespO :=
  pbMarshalFailOk_of_total _ _ pbAuthDisableRespC_codecOk_linked
    pbAuthDisableRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem AuthDisableResponse.wp_PbModelAppendExact : AuthDisableResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  AuthDisableResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.AuthDisableResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthDisableRespC_exactOk_linked : PbExactOk (pbAuthDisableRespC (GF := GF)) pbAuthDisableRespO
    (fun c => (pbAuthDisableRespC (GF := GF)).data.marshals ((pbAuthDisableRespC (GF := GF)).data.modelOf c)) :=
  pbAuthDisableRespC_exactOk AuthDisableResponse.wp_PbModelSize AuthDisableResponse.wp_PbModelSizeOwned AuthDisableResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthDisableRespC_codecOk_linked
#print axioms pbAuthDisableRespC_ownedOk_linked
#print axioms pbAuthDisableRespC_exactOk_linked
#print axioms pbAuthDisableRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
