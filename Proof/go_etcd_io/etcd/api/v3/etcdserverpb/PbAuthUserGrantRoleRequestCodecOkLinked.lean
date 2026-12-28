/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthUserGrantRoleRequest`, closed** (#37 S4.3, 2026-12-03):
`pbAuthUserGrantRoleReqC_codecOk` and `pbAuthUserGrantRoleReqC_ownedOk` (`PbAuthUserGrantRoleRequestCodecOk.lean`) applied to the proofs of
`AuthUserGrantRoleRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`AuthUserGrantRoleRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGrantRoleRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest__PbModelReset
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGrantRoleRequestMarshalFailOk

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

theorem AuthUserGrantRoleRequest.wp_PbModelSize : AuthUserGrantRoleRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthUserGrantRoleRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthUserGrantRoleRequest.wp_PbModelSizeOwned : AuthUserGrantRoleRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthUserGrantRoleRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthUserGrantRoleRequest.wp_PbModelAppend : AuthUserGrantRoleRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthUserGrantRoleRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

theorem AuthUserGrantRoleRequest.wp_PbModelDecodeField : AuthUserGrantRoleRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  AuthUserGrantRoleRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp

theorem AuthUserGrantRoleRequest.wp_PbModelDecode : AuthUserGrantRoleRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  AuthUserGrantRoleRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp AuthUserGrantRoleRequest.wp_PbModelDecodeField

theorem AuthUserGrantRoleRequest.wp_PbModelUnmarshal : AuthUserGrantRoleRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthUserGrantRoleRequest.PbModelUnmarshal.wp_proof AuthUserGrantRoleRequest.wp_PbModelDecode

theorem AuthUserGrantRoleRequest.wp_PbModelClone : AuthUserGrantRoleRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthUserGrantRoleRequest.PbModelClone.wp_proof AuthUserGrantRoleRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.AuthUserGrantRoleRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthUserGrantRoleReqC_codecOk_linked : PbCodecOk (pbAuthUserGrantRoleReqC (GF := GF)) :=
  pbAuthUserGrantRoleReqC_codecOk AuthUserGrantRoleRequest.wp_PbModelSize AuthUserGrantRoleRequest.wp_PbModelAppend
    AuthUserGrantRoleRequest.PbModelIsInit.wp_proof AuthUserGrantRoleRequest.PbModelIsNil.wp_proof AuthUserGrantRoleRequest.wp_PbModelUnmarshal
    AuthUserGrantRoleRequest.wp_PbModelClone

/-- **`etcdserverpb.AuthUserGrantRoleRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthUserGrantRoleReqC_ownedOk_linked : PbOwnedOk (pbAuthUserGrantRoleReqC (GF := GF)) pbAuthUserGrantRoleReqO :=
  pbAuthUserGrantRoleReqC_ownedOk AuthUserGrantRoleRequest.wp_PbModelSizeOwned AuthUserGrantRoleRequest.wp_PbModelAppend
    AuthUserGrantRoleRequest.PbModelIsInit.wp_proof AuthUserGrantRoleRequest.PbModelIsNil.wp_proof AuthUserGrantRoleRequest.wp_PbModelUnmarshal
    AuthUserGrantRoleRequest.PbModelReset.wp_proof

theorem AuthUserGrantRoleRequest.wp_PbModelAppendFail : AuthUserGrantRoleRequest.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  AuthUserGrantRoleRequest.PbModelAppend.wp_proofFail models_lab.pbcodec.AppendTag.wp
    models_lab.pbcodec.AppendString.wp models_lab.pbcodec.ValidString.wp

/-- **`etcdserverpb.AuthUserGrantRoleRequest`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`), over its methods' linked proofs. -/
theorem pbAuthUserGrantRoleReqC_marshalFailOk_linked : PbMarshalFailOk (pbAuthUserGrantRoleReqC (GF := GF)) pbAuthUserGrantRoleReqO :=
  pbAuthUserGrantRoleReqC_marshalFailOk AuthUserGrantRoleRequest.wp_PbModelSize AuthUserGrantRoleRequest.wp_PbModelAppendFail
    AuthUserGrantRoleRequest.PbModelIsInit.wp_proof

/-- **`etcdserverpb.AuthUserGrantRoleRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthUserGrantRoleReqC_exactOk_linked : PbExactOk (pbAuthUserGrantRoleReqC (GF := GF)) pbAuthUserGrantRoleReqO
    (fun c => (pbAuthUserGrantRoleReqC (GF := GF)).data.marshals ((pbAuthUserGrantRoleReqC (GF := GF)).data.modelOf c)) :=
  pbAuthUserGrantRoleReqC_exactOk AuthUserGrantRoleRequest.wp_PbModelSize AuthUserGrantRoleRequest.wp_PbModelSizeOwned AuthUserGrantRoleRequest.wp_PbModelAppend AuthUserGrantRoleRequest.wp_PbModelAppendFail

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthUserGrantRoleReqC_codecOk_linked
#print axioms pbAuthUserGrantRoleReqC_ownedOk_linked
#print axioms pbAuthUserGrantRoleReqC_exactOk_linked
#print axioms pbAuthUserGrantRoleReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
