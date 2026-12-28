/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthenticateResponse`, closed** (#37 S4.3 batch D, by the S4.1 recipe, 2026-12-03):
`pbAuthenticateRespC_codecOk` and `pbAuthenticateRespC_ownedOk` (`PbAuthenticateResponseCodecOk.lean`) applied to the proofs of
`AuthenticateResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateResponse__PbModelReset
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateResponseMarshalFailOk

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
variable [models_lab.pbcodec.Assumptions]

open models_lab.pbcodec in
theorem AuthenticateResponse.wp_PbModelSize : AuthenticateResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthenticateResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthenticateResponse.wp_PbModelSizeOwned : AuthenticateResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthenticateResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthenticateResponse.wp_PbModelAppend : AuthenticateResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthenticateResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp
    ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem AuthenticateResponse.wp_PbModelUnmarshal : AuthenticateResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthenticateResponse.PbModelUnmarshal.wp_proof
    (AuthenticateResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (AuthenticateResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ValidUTF8.wp))

theorem AuthenticateResponse.wp_PbModelClone : AuthenticateResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthenticateResponse.PbModelClone.wp_proof
    (AuthenticateResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.AuthenticateResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthenticateRespC_codecOk_linked : PbCodecOk (pbAuthenticateRespC (GF := GF)) :=
  pbAuthenticateRespC_codecOk AuthenticateResponse.wp_PbModelSize AuthenticateResponse.wp_PbModelAppend
    AuthenticateResponse.PbModelIsInit.wp_proof AuthenticateResponse.PbModelIsNil.wp_proof AuthenticateResponse.wp_PbModelUnmarshal
    AuthenticateResponse.wp_PbModelClone

/-- **`etcdserverpb.AuthenticateResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthenticateRespC_ownedOk_linked : PbOwnedOk (pbAuthenticateRespC (GF := GF)) pbAuthenticateRespO :=
  pbAuthenticateRespC_ownedOk AuthenticateResponse.wp_PbModelSizeOwned AuthenticateResponse.wp_PbModelAppend
    AuthenticateResponse.PbModelIsInit.wp_proof AuthenticateResponse.PbModelIsNil.wp_proof AuthenticateResponse.wp_PbModelUnmarshal
    AuthenticateResponse.PbModelReset.wp_proof

theorem AuthenticateResponse.wp_PbModelAppendFail : AuthenticateResponse.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  AuthenticateResponse.PbModelAppend.wp_proofFail models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp
    ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.AuthenticateResponse`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`), over its methods' linked proofs. -/
theorem pbAuthenticateRespC_marshalFailOk_linked : PbMarshalFailOk (pbAuthenticateRespC (GF := GF)) pbAuthenticateRespO :=
  pbAuthenticateRespC_marshalFailOk AuthenticateResponse.wp_PbModelSize AuthenticateResponse.wp_PbModelAppendFail
    AuthenticateResponse.PbModelIsInit.wp_proof

open models_lab.pbcodec in
theorem AuthenticateResponse.wp_PbModelAppendExact : AuthenticateResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  AuthenticateResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp
    ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.AuthenticateResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthenticateRespC_exactOk_linked : PbExactOk (pbAuthenticateRespC (GF := GF)) pbAuthenticateRespO
    (fun c => (pbAuthenticateRespC (GF := GF)).data.marshals ((pbAuthenticateRespC (GF := GF)).data.modelOf c)) :=
  pbAuthenticateRespC_exactOk AuthenticateResponse.wp_PbModelSize AuthenticateResponse.wp_PbModelSizeOwned AuthenticateResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthenticateRespC_codecOk_linked
#print axioms pbAuthenticateRespC_ownedOk_linked
#print axioms pbAuthenticateRespC_exactOk_linked
#print axioms pbAuthenticateRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
