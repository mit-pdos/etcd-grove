/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthRoleRevokePermissionRequest`, closed** (#37 S4.3 batch H, 2026-12-04):
`pbAuthRoleRevokePermissionReqC_codecOk` and `pbAuthRoleRevokePermissionReqC_ownedOk` (`PbAuthRoleRevokePermissionRequestCodecOk.lean`) applied to the proofs of
`AuthRoleRevokePermissionRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`AuthRoleRevokePermissionRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleRevokePermissionRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest__PbModelReset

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

theorem AuthRoleRevokePermissionRequest.wp_PbModelSize : AuthRoleRevokePermissionRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthRoleRevokePermissionRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthRoleRevokePermissionRequest.wp_PbModelSizeOwned : AuthRoleRevokePermissionRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthRoleRevokePermissionRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthRoleRevokePermissionRequest.wp_PbModelAppend : AuthRoleRevokePermissionRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthRoleRevokePermissionRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp models_lab.pbcodec.AppendBytes.wp

theorem AuthRoleRevokePermissionRequest.wp_PbModelAppendFail : AuthRoleRevokePermissionRequest.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  AuthRoleRevokePermissionRequest.PbModelAppend.wp_proofFail models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp models_lab.pbcodec.AppendBytes.wp

theorem AuthRoleRevokePermissionRequest.wp_PbModelDecodeField : AuthRoleRevokePermissionRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  AuthRoleRevokePermissionRequest.PbModelDecodeField.wp_proof
    models_lab.pbcodec.ConsumeBytes.wp models_lab.pbcodec.CopyBytesOrNil.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp

theorem AuthRoleRevokePermissionRequest.wp_PbModelDecode : AuthRoleRevokePermissionRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  AuthRoleRevokePermissionRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp AuthRoleRevokePermissionRequest.wp_PbModelDecodeField

theorem AuthRoleRevokePermissionRequest.wp_PbModelUnmarshal : AuthRoleRevokePermissionRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthRoleRevokePermissionRequest.PbModelUnmarshal.wp_proof AuthRoleRevokePermissionRequest.wp_PbModelDecode

theorem AuthRoleRevokePermissionRequest.wp_PbModelClone : AuthRoleRevokePermissionRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthRoleRevokePermissionRequest.PbModelClone.wp_proof AuthRoleRevokePermissionRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.AuthRoleRevokePermissionRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthRoleRevokePermissionReqC_codecOk_linked : PbCodecOk (pbAuthRoleRevokePermissionReqC (GF := GF)) :=
  pbAuthRoleRevokePermissionReqC_codecOk AuthRoleRevokePermissionRequest.wp_PbModelSize AuthRoleRevokePermissionRequest.wp_PbModelAppend
    AuthRoleRevokePermissionRequest.PbModelIsInit.wp_proof AuthRoleRevokePermissionRequest.PbModelIsNil.wp_proof AuthRoleRevokePermissionRequest.wp_PbModelUnmarshal
    AuthRoleRevokePermissionRequest.wp_PbModelClone

/-- **`etcdserverpb.AuthRoleRevokePermissionRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthRoleRevokePermissionReqC_ownedOk_linked : PbOwnedOk (pbAuthRoleRevokePermissionReqC (GF := GF)) pbAuthRoleRevokePermissionReqO :=
  pbAuthRoleRevokePermissionReqC_ownedOk AuthRoleRevokePermissionRequest.wp_PbModelSizeOwned AuthRoleRevokePermissionRequest.wp_PbModelAppend
    AuthRoleRevokePermissionRequest.PbModelIsInit.wp_proof AuthRoleRevokePermissionRequest.PbModelIsNil.wp_proof AuthRoleRevokePermissionRequest.wp_PbModelUnmarshal
    AuthRoleRevokePermissionRequest.PbModelReset.wp_proof

/-- **`etcdserverpb.AuthRoleRevokePermissionRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthRoleRevokePermissionReqC_exactOk_linked : PbExactOk (pbAuthRoleRevokePermissionReqC (GF := GF)) pbAuthRoleRevokePermissionReqO
    (fun c => (pbAuthRoleRevokePermissionReqC (GF := GF)).data.marshals ((pbAuthRoleRevokePermissionReqC (GF := GF)).data.modelOf c)) :=
  pbAuthRoleRevokePermissionReqC_exactOk AuthRoleRevokePermissionRequest.wp_PbModelSize AuthRoleRevokePermissionRequest.wp_PbModelSizeOwned AuthRoleRevokePermissionRequest.wp_PbModelAppend AuthRoleRevokePermissionRequest.wp_PbModelAppendFail

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthRoleRevokePermissionReqC_codecOk_linked
#print axioms pbAuthRoleRevokePermissionReqC_ownedOk_linked
#print axioms pbAuthRoleRevokePermissionReqC_exactOk_linked

end EtcdGrove
end Perennial
