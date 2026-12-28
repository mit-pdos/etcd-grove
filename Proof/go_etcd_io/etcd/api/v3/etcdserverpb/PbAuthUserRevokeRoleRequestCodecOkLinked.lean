/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthUserRevokeRoleRequest`, closed** (#37 S4.3, 2026-12-03):
`pbAuthUserRevokeRoleReqC_codecOk` and `pbAuthUserRevokeRoleReqC_ownedOk` (`PbAuthUserRevokeRoleRequestCodecOk.lean`) applied to the proofs of
`AuthUserRevokeRoleRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`AuthUserRevokeRoleRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserRevokeRoleRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest__PbModelReset
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserRevokeRoleRequestMarshalFailOk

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

theorem AuthUserRevokeRoleRequest.wp_PbModelSize : AuthUserRevokeRoleRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthUserRevokeRoleRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthUserRevokeRoleRequest.wp_PbModelSizeOwned : AuthUserRevokeRoleRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthUserRevokeRoleRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthUserRevokeRoleRequest.wp_PbModelAppend : AuthUserRevokeRoleRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthUserRevokeRoleRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

theorem AuthUserRevokeRoleRequest.wp_PbModelDecodeField : AuthUserRevokeRoleRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  AuthUserRevokeRoleRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp

theorem AuthUserRevokeRoleRequest.wp_PbModelDecode : AuthUserRevokeRoleRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  AuthUserRevokeRoleRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp AuthUserRevokeRoleRequest.wp_PbModelDecodeField

theorem AuthUserRevokeRoleRequest.wp_PbModelUnmarshal : AuthUserRevokeRoleRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthUserRevokeRoleRequest.PbModelUnmarshal.wp_proof AuthUserRevokeRoleRequest.wp_PbModelDecode

theorem AuthUserRevokeRoleRequest.wp_PbModelClone : AuthUserRevokeRoleRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthUserRevokeRoleRequest.PbModelClone.wp_proof AuthUserRevokeRoleRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.AuthUserRevokeRoleRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthUserRevokeRoleReqC_codecOk_linked : PbCodecOk (pbAuthUserRevokeRoleReqC (GF := GF)) :=
  pbAuthUserRevokeRoleReqC_codecOk AuthUserRevokeRoleRequest.wp_PbModelSize AuthUserRevokeRoleRequest.wp_PbModelAppend
    AuthUserRevokeRoleRequest.PbModelIsInit.wp_proof AuthUserRevokeRoleRequest.PbModelIsNil.wp_proof AuthUserRevokeRoleRequest.wp_PbModelUnmarshal
    AuthUserRevokeRoleRequest.wp_PbModelClone

/-- **`etcdserverpb.AuthUserRevokeRoleRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthUserRevokeRoleReqC_ownedOk_linked : PbOwnedOk (pbAuthUserRevokeRoleReqC (GF := GF)) pbAuthUserRevokeRoleReqO :=
  pbAuthUserRevokeRoleReqC_ownedOk AuthUserRevokeRoleRequest.wp_PbModelSizeOwned AuthUserRevokeRoleRequest.wp_PbModelAppend
    AuthUserRevokeRoleRequest.PbModelIsInit.wp_proof AuthUserRevokeRoleRequest.PbModelIsNil.wp_proof AuthUserRevokeRoleRequest.wp_PbModelUnmarshal
    AuthUserRevokeRoleRequest.PbModelReset.wp_proof

theorem AuthUserRevokeRoleRequest.wp_PbModelAppendFail : AuthUserRevokeRoleRequest.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  AuthUserRevokeRoleRequest.PbModelAppend.wp_proofFail models_lab.pbcodec.AppendTag.wp
    models_lab.pbcodec.AppendString.wp models_lab.pbcodec.ValidString.wp

/-- **`etcdserverpb.AuthUserRevokeRoleRequest`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`), over its methods' linked proofs. -/
theorem pbAuthUserRevokeRoleReqC_marshalFailOk_linked : PbMarshalFailOk (pbAuthUserRevokeRoleReqC (GF := GF)) pbAuthUserRevokeRoleReqO :=
  pbAuthUserRevokeRoleReqC_marshalFailOk AuthUserRevokeRoleRequest.wp_PbModelSize AuthUserRevokeRoleRequest.wp_PbModelAppendFail
    AuthUserRevokeRoleRequest.PbModelIsInit.wp_proof

/-- **`etcdserverpb.AuthUserRevokeRoleRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthUserRevokeRoleReqC_exactOk_linked : PbExactOk (pbAuthUserRevokeRoleReqC (GF := GF)) pbAuthUserRevokeRoleReqO
    (fun c => (pbAuthUserRevokeRoleReqC (GF := GF)).data.marshals ((pbAuthUserRevokeRoleReqC (GF := GF)).data.modelOf c)) :=
  pbAuthUserRevokeRoleReqC_exactOk AuthUserRevokeRoleRequest.wp_PbModelSize AuthUserRevokeRoleRequest.wp_PbModelSizeOwned AuthUserRevokeRoleRequest.wp_PbModelAppend AuthUserRevokeRoleRequest.wp_PbModelAppendFail

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthUserRevokeRoleReqC_codecOk_linked
#print axioms pbAuthUserRevokeRoleReqC_ownedOk_linked
#print axioms pbAuthUserRevokeRoleReqC_exactOk_linked
#print axioms pbAuthUserRevokeRoleReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
