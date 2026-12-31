/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthUserDeleteRequest`, closed** (#37 S4.3, 2026-12-03):
`pbAuthUserDeleteReqC_codecOk` and `pbAuthUserDeleteReqC_ownedOk` (`PbAuthUserDeleteRequestCodecOk.lean`) applied to the proofs of
`AuthUserDeleteRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`AuthUserDeleteRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserDeleteRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteRequest__PbModelReset
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserDeleteRequestMarshalFailOk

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

theorem AuthUserDeleteRequest.wp_PbModelSize : AuthUserDeleteRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthUserDeleteRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthUserDeleteRequest.wp_PbModelSizeOwned : AuthUserDeleteRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthUserDeleteRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthUserDeleteRequest.wp_PbModelAppend : AuthUserDeleteRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthUserDeleteRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

theorem AuthUserDeleteRequest.wp_PbModelDecodeField : AuthUserDeleteRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  AuthUserDeleteRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp

theorem AuthUserDeleteRequest.wp_PbModelDecode : AuthUserDeleteRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  AuthUserDeleteRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp AuthUserDeleteRequest.wp_PbModelDecodeField

theorem AuthUserDeleteRequest.wp_PbModelUnmarshal : AuthUserDeleteRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthUserDeleteRequest.PbModelUnmarshal.wp_proof AuthUserDeleteRequest.wp_PbModelDecode

theorem AuthUserDeleteRequest.wp_PbModelClone : AuthUserDeleteRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthUserDeleteRequest.PbModelClone.wp_proof AuthUserDeleteRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.AuthUserDeleteRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthUserDeleteReqC_codecOk_linked : PbCodecOk (pbAuthUserDeleteReqC (GF := GF)) :=
  pbAuthUserDeleteReqC_codecOk AuthUserDeleteRequest.wp_PbModelSize AuthUserDeleteRequest.wp_PbModelAppend
    AuthUserDeleteRequest.PbModelIsInit.wp_proof AuthUserDeleteRequest.PbModelIsNil.wp_proof AuthUserDeleteRequest.wp_PbModelUnmarshal
    AuthUserDeleteRequest.wp_PbModelClone

/-- **`etcdserverpb.AuthUserDeleteRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthUserDeleteReqC_ownedOk_linked : PbOwnedOk (pbAuthUserDeleteReqC (GF := GF)) pbAuthUserDeleteReqO :=
  pbAuthUserDeleteReqC_ownedOk AuthUserDeleteRequest.wp_PbModelSizeOwned AuthUserDeleteRequest.wp_PbModelAppend
    AuthUserDeleteRequest.PbModelIsInit.wp_proof AuthUserDeleteRequest.PbModelIsNil.wp_proof AuthUserDeleteRequest.wp_PbModelUnmarshal
    AuthUserDeleteRequest.PbModelReset.wp_proof

theorem AuthUserDeleteRequest.wp_PbModelAppendFail : AuthUserDeleteRequest.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  AuthUserDeleteRequest.PbModelAppend.wp_proofFail models_lab.pbcodec.AppendTag.wp
    models_lab.pbcodec.AppendString.wp models_lab.pbcodec.ValidString.wp

/-- **`etcdserverpb.AuthUserDeleteRequest`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`), over its methods' linked proofs. -/
theorem pbAuthUserDeleteReqC_marshalFailOk_linked : PbMarshalFailOk (pbAuthUserDeleteReqC (GF := GF)) pbAuthUserDeleteReqO :=
  pbAuthUserDeleteReqC_marshalFailOk AuthUserDeleteRequest.wp_PbModelSize AuthUserDeleteRequest.wp_PbModelAppendFail
    AuthUserDeleteRequest.PbModelIsInit.wp_proof

/-- **`etcdserverpb.AuthUserDeleteRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthUserDeleteReqC_exactOk_linked : PbExactOk (pbAuthUserDeleteReqC (GF := GF)) pbAuthUserDeleteReqO
    (fun c => (pbAuthUserDeleteReqC (GF := GF)).data.marshals ((pbAuthUserDeleteReqC (GF := GF)).data.modelOf c)) :=
  pbAuthUserDeleteReqC_exactOk AuthUserDeleteRequest.wp_PbModelSize AuthUserDeleteRequest.wp_PbModelSizeOwned AuthUserDeleteRequest.wp_PbModelAppend AuthUserDeleteRequest.wp_PbModelAppendFail

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthUserDeleteReqC_codecOk_linked
#print axioms pbAuthUserDeleteReqC_ownedOk_linked
#print axioms pbAuthUserDeleteReqC_exactOk_linked
#print axioms pbAuthUserDeleteReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
