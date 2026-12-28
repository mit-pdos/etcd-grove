/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthUserChangePasswordRequest`, closed** (#37 S4.3, 2026-12-03):
`pbAuthUserChangePasswordReqC_codecOk` and `pbAuthUserChangePasswordReqC_ownedOk` (`PbAuthUserChangePasswordRequestCodecOk.lean`) applied to the proofs of
`AuthUserChangePasswordRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`AuthUserChangePasswordRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserChangePasswordRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest__PbModelReset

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

theorem AuthUserChangePasswordRequest.wp_PbModelSize : AuthUserChangePasswordRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthUserChangePasswordRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthUserChangePasswordRequest.wp_PbModelSizeOwned : AuthUserChangePasswordRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthUserChangePasswordRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthUserChangePasswordRequest.wp_PbModelAppend : AuthUserChangePasswordRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthUserChangePasswordRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

theorem AuthUserChangePasswordRequest.wp_PbModelAppendFail : AuthUserChangePasswordRequest.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  AuthUserChangePasswordRequest.PbModelAppend.wp_proofFail models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

theorem AuthUserChangePasswordRequest.wp_PbModelDecodeField : AuthUserChangePasswordRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  AuthUserChangePasswordRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp

theorem AuthUserChangePasswordRequest.wp_PbModelDecode : AuthUserChangePasswordRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  AuthUserChangePasswordRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp AuthUserChangePasswordRequest.wp_PbModelDecodeField

theorem AuthUserChangePasswordRequest.wp_PbModelUnmarshal : AuthUserChangePasswordRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthUserChangePasswordRequest.PbModelUnmarshal.wp_proof AuthUserChangePasswordRequest.wp_PbModelDecode

theorem AuthUserChangePasswordRequest.wp_PbModelClone : AuthUserChangePasswordRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthUserChangePasswordRequest.PbModelClone.wp_proof AuthUserChangePasswordRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.AuthUserChangePasswordRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthUserChangePasswordReqC_codecOk_linked : PbCodecOk (pbAuthUserChangePasswordReqC (GF := GF)) :=
  pbAuthUserChangePasswordReqC_codecOk AuthUserChangePasswordRequest.wp_PbModelSize AuthUserChangePasswordRequest.wp_PbModelAppend
    AuthUserChangePasswordRequest.PbModelIsInit.wp_proof AuthUserChangePasswordRequest.PbModelIsNil.wp_proof AuthUserChangePasswordRequest.wp_PbModelUnmarshal
    AuthUserChangePasswordRequest.wp_PbModelClone

/-- **`etcdserverpb.AuthUserChangePasswordRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthUserChangePasswordReqC_ownedOk_linked : PbOwnedOk (pbAuthUserChangePasswordReqC (GF := GF)) pbAuthUserChangePasswordReqO :=
  pbAuthUserChangePasswordReqC_ownedOk AuthUserChangePasswordRequest.wp_PbModelSizeOwned AuthUserChangePasswordRequest.wp_PbModelAppend
    AuthUserChangePasswordRequest.PbModelIsInit.wp_proof AuthUserChangePasswordRequest.PbModelIsNil.wp_proof AuthUserChangePasswordRequest.wp_PbModelUnmarshal
    AuthUserChangePasswordRequest.PbModelReset.wp_proof

/-- **`etcdserverpb.AuthUserChangePasswordRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthUserChangePasswordReqC_exactOk_linked : PbExactOk (pbAuthUserChangePasswordReqC (GF := GF)) pbAuthUserChangePasswordReqO
    (fun c => (pbAuthUserChangePasswordReqC (GF := GF)).data.marshals ((pbAuthUserChangePasswordReqC (GF := GF)).data.modelOf c)) :=
  pbAuthUserChangePasswordReqC_exactOk AuthUserChangePasswordRequest.wp_PbModelSize AuthUserChangePasswordRequest.wp_PbModelSizeOwned AuthUserChangePasswordRequest.wp_PbModelAppend AuthUserChangePasswordRequest.wp_PbModelAppendFail

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthUserChangePasswordReqC_codecOk_linked
#print axioms pbAuthUserChangePasswordReqC_ownedOk_linked
#print axioms pbAuthUserChangePasswordReqC_exactOk_linked

end EtcdGrove
end Perennial
