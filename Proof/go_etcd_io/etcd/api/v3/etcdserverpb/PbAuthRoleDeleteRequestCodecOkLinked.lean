/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthRoleDeleteRequest`, closed** (#37 S4.3, 2026-12-03):
`pbAuthRoleDeleteReqC_codecOk` and `pbAuthRoleDeleteReqC_ownedOk` (`PbAuthRoleDeleteRequestCodecOk.lean`) applied to the proofs of
`AuthRoleDeleteRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`AuthRoleDeleteRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleDeleteRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleDeleteRequest__PbModelReset
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleDeleteRequestMarshalFailOk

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

theorem AuthRoleDeleteRequest.wp_PbModelSize : AuthRoleDeleteRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthRoleDeleteRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthRoleDeleteRequest.wp_PbModelSizeOwned : AuthRoleDeleteRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthRoleDeleteRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthRoleDeleteRequest.wp_PbModelAppend : AuthRoleDeleteRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthRoleDeleteRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

theorem AuthRoleDeleteRequest.wp_PbModelDecodeField : AuthRoleDeleteRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  AuthRoleDeleteRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp

theorem AuthRoleDeleteRequest.wp_PbModelDecode : AuthRoleDeleteRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  AuthRoleDeleteRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp AuthRoleDeleteRequest.wp_PbModelDecodeField

theorem AuthRoleDeleteRequest.wp_PbModelUnmarshal : AuthRoleDeleteRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthRoleDeleteRequest.PbModelUnmarshal.wp_proof AuthRoleDeleteRequest.wp_PbModelDecode

theorem AuthRoleDeleteRequest.wp_PbModelClone : AuthRoleDeleteRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthRoleDeleteRequest.PbModelClone.wp_proof AuthRoleDeleteRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.AuthRoleDeleteRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthRoleDeleteReqC_codecOk_linked : PbCodecOk (pbAuthRoleDeleteReqC (GF := GF)) :=
  pbAuthRoleDeleteReqC_codecOk AuthRoleDeleteRequest.wp_PbModelSize AuthRoleDeleteRequest.wp_PbModelAppend
    AuthRoleDeleteRequest.PbModelIsInit.wp_proof AuthRoleDeleteRequest.PbModelIsNil.wp_proof AuthRoleDeleteRequest.wp_PbModelUnmarshal
    AuthRoleDeleteRequest.wp_PbModelClone

/-- **`etcdserverpb.AuthRoleDeleteRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthRoleDeleteReqC_ownedOk_linked : PbOwnedOk (pbAuthRoleDeleteReqC (GF := GF)) pbAuthRoleDeleteReqO :=
  pbAuthRoleDeleteReqC_ownedOk AuthRoleDeleteRequest.wp_PbModelSizeOwned AuthRoleDeleteRequest.wp_PbModelAppend
    AuthRoleDeleteRequest.PbModelIsInit.wp_proof AuthRoleDeleteRequest.PbModelIsNil.wp_proof AuthRoleDeleteRequest.wp_PbModelUnmarshal
    AuthRoleDeleteRequest.PbModelReset.wp_proof

theorem AuthRoleDeleteRequest.wp_PbModelAppendFail : AuthRoleDeleteRequest.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  AuthRoleDeleteRequest.PbModelAppend.wp_proofFail models_lab.pbcodec.AppendTag.wp
    models_lab.pbcodec.AppendString.wp models_lab.pbcodec.ValidString.wp

/-- **`etcdserverpb.AuthRoleDeleteRequest`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`), over its methods' linked proofs. -/
theorem pbAuthRoleDeleteReqC_marshalFailOk_linked : PbMarshalFailOk (pbAuthRoleDeleteReqC (GF := GF)) pbAuthRoleDeleteReqO :=
  pbAuthRoleDeleteReqC_marshalFailOk AuthRoleDeleteRequest.wp_PbModelSize AuthRoleDeleteRequest.wp_PbModelAppendFail
    AuthRoleDeleteRequest.PbModelIsInit.wp_proof

/-- **`etcdserverpb.AuthRoleDeleteRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthRoleDeleteReqC_exactOk_linked : PbExactOk (pbAuthRoleDeleteReqC (GF := GF)) pbAuthRoleDeleteReqO
    (fun c => (pbAuthRoleDeleteReqC (GF := GF)).data.marshals ((pbAuthRoleDeleteReqC (GF := GF)).data.modelOf c)) :=
  pbAuthRoleDeleteReqC_exactOk AuthRoleDeleteRequest.wp_PbModelSize AuthRoleDeleteRequest.wp_PbModelSizeOwned AuthRoleDeleteRequest.wp_PbModelAppend AuthRoleDeleteRequest.wp_PbModelAppendFail

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthRoleDeleteReqC_codecOk_linked
#print axioms pbAuthRoleDeleteReqC_ownedOk_linked
#print axioms pbAuthRoleDeleteReqC_exactOk_linked
#print axioms pbAuthRoleDeleteReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
