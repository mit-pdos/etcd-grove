/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthenticateRequest`, closed** (#37 S4.3, 2026-12-03):
`pbAuthenticateReqC_codecOk` and `pbAuthenticateReqC_ownedOk` (`PbAuthenticateRequestCodecOk.lean`) applied to the proofs of
`AuthenticateRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`AuthenticateRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthenticateRequest__PbModelReset
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateRequestMarshalFailOk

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

theorem AuthenticateRequest.wp_PbModelSize : AuthenticateRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthenticateRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthenticateRequest.wp_PbModelSizeOwned : AuthenticateRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthenticateRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthenticateRequest.wp_PbModelAppend : AuthenticateRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthenticateRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

theorem AuthenticateRequest.wp_PbModelDecodeField : AuthenticateRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  AuthenticateRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp

theorem AuthenticateRequest.wp_PbModelDecode : AuthenticateRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  AuthenticateRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp AuthenticateRequest.wp_PbModelDecodeField

theorem AuthenticateRequest.wp_PbModelUnmarshal : AuthenticateRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthenticateRequest.PbModelUnmarshal.wp_proof AuthenticateRequest.wp_PbModelDecode

theorem AuthenticateRequest.wp_PbModelClone : AuthenticateRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthenticateRequest.PbModelClone.wp_proof AuthenticateRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.AuthenticateRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthenticateReqC_codecOk_linked : PbCodecOk (pbAuthenticateReqC (GF := GF)) :=
  pbAuthenticateReqC_codecOk AuthenticateRequest.wp_PbModelSize AuthenticateRequest.wp_PbModelAppend
    AuthenticateRequest.PbModelIsInit.wp_proof AuthenticateRequest.PbModelIsNil.wp_proof AuthenticateRequest.wp_PbModelUnmarshal
    AuthenticateRequest.wp_PbModelClone

/-- **`etcdserverpb.AuthenticateRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthenticateReqC_ownedOk_linked : PbOwnedOk (pbAuthenticateReqC (GF := GF)) pbAuthenticateReqO :=
  pbAuthenticateReqC_ownedOk AuthenticateRequest.wp_PbModelSizeOwned AuthenticateRequest.wp_PbModelAppend
    AuthenticateRequest.PbModelIsInit.wp_proof AuthenticateRequest.PbModelIsNil.wp_proof AuthenticateRequest.wp_PbModelUnmarshal
    AuthenticateRequest.PbModelReset.wp_proof

theorem AuthenticateRequest.wp_PbModelAppendFail : AuthenticateRequest.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  AuthenticateRequest.PbModelAppend.wp_proofFail models_lab.pbcodec.AppendTag.wp
    models_lab.pbcodec.AppendString.wp models_lab.pbcodec.ValidString.wp

/-- **`etcdserverpb.AuthenticateRequest`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`), over its methods' linked proofs. -/
theorem pbAuthenticateReqC_marshalFailOk_linked : PbMarshalFailOk (pbAuthenticateReqC (GF := GF)) pbAuthenticateReqO :=
  pbAuthenticateReqC_marshalFailOk AuthenticateRequest.wp_PbModelSize AuthenticateRequest.wp_PbModelAppendFail
    AuthenticateRequest.PbModelIsInit.wp_proof

/-- **`etcdserverpb.AuthenticateRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthenticateReqC_exactOk_linked : PbExactOk (pbAuthenticateReqC (GF := GF)) pbAuthenticateReqO
    (fun c => (pbAuthenticateReqC (GF := GF)).data.marshals ((pbAuthenticateReqC (GF := GF)).data.modelOf c)) :=
  pbAuthenticateReqC_exactOk AuthenticateRequest.wp_PbModelSize AuthenticateRequest.wp_PbModelSizeOwned AuthenticateRequest.wp_PbModelAppend AuthenticateRequest.wp_PbModelAppendFail

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthenticateReqC_codecOk_linked
#print axioms pbAuthenticateReqC_ownedOk_linked
#print axioms pbAuthenticateReqC_exactOk_linked
#print axioms pbAuthenticateReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
