/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthUserGetRequest`, closed** (#37 S4.3, 2026-12-03):
`pbAuthUserGetReqC_codecOk` and `pbAuthUserGetReqC_ownedOk` (`PbAuthUserGetRequestCodecOk.lean`) applied to the proofs of
`AuthUserGetRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`AuthUserGetRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGetRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGetRequest__PbModelReset
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGetRequestMarshalFailOk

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

theorem AuthUserGetRequest.wp_PbModelSize : AuthUserGetRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthUserGetRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthUserGetRequest.wp_PbModelSizeOwned : AuthUserGetRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthUserGetRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthUserGetRequest.wp_PbModelAppend : AuthUserGetRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthUserGetRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

theorem AuthUserGetRequest.wp_PbModelDecodeField : AuthUserGetRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  AuthUserGetRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp

theorem AuthUserGetRequest.wp_PbModelDecode : AuthUserGetRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  AuthUserGetRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp AuthUserGetRequest.wp_PbModelDecodeField

theorem AuthUserGetRequest.wp_PbModelUnmarshal : AuthUserGetRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthUserGetRequest.PbModelUnmarshal.wp_proof AuthUserGetRequest.wp_PbModelDecode

theorem AuthUserGetRequest.wp_PbModelClone : AuthUserGetRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthUserGetRequest.PbModelClone.wp_proof AuthUserGetRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.AuthUserGetRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthUserGetReqC_codecOk_linked : PbCodecOk (pbAuthUserGetReqC (GF := GF)) :=
  pbAuthUserGetReqC_codecOk AuthUserGetRequest.wp_PbModelSize AuthUserGetRequest.wp_PbModelAppend
    AuthUserGetRequest.PbModelIsInit.wp_proof AuthUserGetRequest.PbModelIsNil.wp_proof AuthUserGetRequest.wp_PbModelUnmarshal
    AuthUserGetRequest.wp_PbModelClone

/-- **`etcdserverpb.AuthUserGetRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthUserGetReqC_ownedOk_linked : PbOwnedOk (pbAuthUserGetReqC (GF := GF)) pbAuthUserGetReqO :=
  pbAuthUserGetReqC_ownedOk AuthUserGetRequest.wp_PbModelSizeOwned AuthUserGetRequest.wp_PbModelAppend
    AuthUserGetRequest.PbModelIsInit.wp_proof AuthUserGetRequest.PbModelIsNil.wp_proof AuthUserGetRequest.wp_PbModelUnmarshal
    AuthUserGetRequest.PbModelReset.wp_proof

theorem AuthUserGetRequest.wp_PbModelAppendFail : AuthUserGetRequest.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  AuthUserGetRequest.PbModelAppend.wp_proofFail models_lab.pbcodec.AppendTag.wp
    models_lab.pbcodec.AppendString.wp models_lab.pbcodec.ValidString.wp

/-- **`etcdserverpb.AuthUserGetRequest`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`), over its methods' linked proofs. -/
theorem pbAuthUserGetReqC_marshalFailOk_linked : PbMarshalFailOk (pbAuthUserGetReqC (GF := GF)) pbAuthUserGetReqO :=
  pbAuthUserGetReqC_marshalFailOk AuthUserGetRequest.wp_PbModelSize AuthUserGetRequest.wp_PbModelAppendFail
    AuthUserGetRequest.PbModelIsInit.wp_proof

/-- **`etcdserverpb.AuthUserGetRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthUserGetReqC_exactOk_linked : PbExactOk (pbAuthUserGetReqC (GF := GF)) pbAuthUserGetReqO
    (fun c => (pbAuthUserGetReqC (GF := GF)).data.marshals ((pbAuthUserGetReqC (GF := GF)).data.modelOf c)) :=
  pbAuthUserGetReqC_exactOk AuthUserGetRequest.wp_PbModelSize AuthUserGetRequest.wp_PbModelSizeOwned AuthUserGetRequest.wp_PbModelAppend AuthUserGetRequest.wp_PbModelAppendFail

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthUserGetReqC_codecOk_linked
#print axioms pbAuthUserGetReqC_ownedOk_linked
#print axioms pbAuthUserGetReqC_exactOk_linked
#print axioms pbAuthUserGetReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
