/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthRoleAddRequest`, closed** (#37 S4.3, 2026-12-03):
`pbAuthRoleAddReqC_codecOk` and `pbAuthRoleAddReqC_ownedOk` (`PbAuthRoleAddRequestCodecOk.lean`) applied to the proofs of
`AuthRoleAddRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`AuthRoleAddRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleAddRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddRequest__PbModelReset
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleAddRequestMarshalFailOk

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

theorem AuthRoleAddRequest.wp_PbModelSize : AuthRoleAddRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthRoleAddRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthRoleAddRequest.wp_PbModelSizeOwned : AuthRoleAddRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthRoleAddRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthRoleAddRequest.wp_PbModelAppend : AuthRoleAddRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthRoleAddRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

theorem AuthRoleAddRequest.wp_PbModelDecodeField : AuthRoleAddRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  AuthRoleAddRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp

theorem AuthRoleAddRequest.wp_PbModelDecode : AuthRoleAddRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  AuthRoleAddRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp AuthRoleAddRequest.wp_PbModelDecodeField

theorem AuthRoleAddRequest.wp_PbModelUnmarshal : AuthRoleAddRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthRoleAddRequest.PbModelUnmarshal.wp_proof AuthRoleAddRequest.wp_PbModelDecode

theorem AuthRoleAddRequest.wp_PbModelClone : AuthRoleAddRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthRoleAddRequest.PbModelClone.wp_proof AuthRoleAddRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.AuthRoleAddRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthRoleAddReqC_codecOk_linked : PbCodecOk (pbAuthRoleAddReqC (GF := GF)) :=
  pbAuthRoleAddReqC_codecOk AuthRoleAddRequest.wp_PbModelSize AuthRoleAddRequest.wp_PbModelAppend
    AuthRoleAddRequest.PbModelIsInit.wp_proof AuthRoleAddRequest.PbModelIsNil.wp_proof AuthRoleAddRequest.wp_PbModelUnmarshal
    AuthRoleAddRequest.wp_PbModelClone

/-- **`etcdserverpb.AuthRoleAddRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthRoleAddReqC_ownedOk_linked : PbOwnedOk (pbAuthRoleAddReqC (GF := GF)) pbAuthRoleAddReqO :=
  pbAuthRoleAddReqC_ownedOk AuthRoleAddRequest.wp_PbModelSizeOwned AuthRoleAddRequest.wp_PbModelAppend
    AuthRoleAddRequest.PbModelIsInit.wp_proof AuthRoleAddRequest.PbModelIsNil.wp_proof AuthRoleAddRequest.wp_PbModelUnmarshal
    AuthRoleAddRequest.PbModelReset.wp_proof

theorem AuthRoleAddRequest.wp_PbModelAppendFail : AuthRoleAddRequest.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  AuthRoleAddRequest.PbModelAppend.wp_proofFail models_lab.pbcodec.AppendTag.wp
    models_lab.pbcodec.AppendString.wp models_lab.pbcodec.ValidString.wp

/-- **`etcdserverpb.AuthRoleAddRequest`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`), over its methods' linked proofs. -/
theorem pbAuthRoleAddReqC_marshalFailOk_linked : PbMarshalFailOk (pbAuthRoleAddReqC (GF := GF)) pbAuthRoleAddReqO :=
  pbAuthRoleAddReqC_marshalFailOk AuthRoleAddRequest.wp_PbModelSize AuthRoleAddRequest.wp_PbModelAppendFail
    AuthRoleAddRequest.PbModelIsInit.wp_proof

/-- **`etcdserverpb.AuthRoleAddRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthRoleAddReqC_exactOk_linked : PbExactOk (pbAuthRoleAddReqC (GF := GF)) pbAuthRoleAddReqO
    (fun c => (pbAuthRoleAddReqC (GF := GF)).data.marshals ((pbAuthRoleAddReqC (GF := GF)).data.modelOf c)) :=
  pbAuthRoleAddReqC_exactOk AuthRoleAddRequest.wp_PbModelSize AuthRoleAddRequest.wp_PbModelSizeOwned AuthRoleAddRequest.wp_PbModelAppend AuthRoleAddRequest.wp_PbModelAppendFail

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthRoleAddReqC_codecOk_linked
#print axioms pbAuthRoleAddReqC_ownedOk_linked
#print axioms pbAuthRoleAddReqC_exactOk_linked
#print axioms pbAuthRoleAddReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
