/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthRoleGetRequest`, closed** (#37 S4.3, 2026-12-03):
`pbAuthRoleGetReqC_codecOk` and `pbAuthRoleGetReqC_ownedOk` (`PbAuthRoleGetRequestCodecOk.lean`) applied to the proofs of
`AuthRoleGetRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`AuthRoleGetRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGetRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGetRequest__PbModelReset
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGetRequestMarshalFailOk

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

theorem AuthRoleGetRequest.wp_PbModelSize : AuthRoleGetRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthRoleGetRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthRoleGetRequest.wp_PbModelSizeOwned : AuthRoleGetRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthRoleGetRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthRoleGetRequest.wp_PbModelAppend : AuthRoleGetRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthRoleGetRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

theorem AuthRoleGetRequest.wp_PbModelDecodeField : AuthRoleGetRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  AuthRoleGetRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp

theorem AuthRoleGetRequest.wp_PbModelDecode : AuthRoleGetRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  AuthRoleGetRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp AuthRoleGetRequest.wp_PbModelDecodeField

theorem AuthRoleGetRequest.wp_PbModelUnmarshal : AuthRoleGetRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthRoleGetRequest.PbModelUnmarshal.wp_proof AuthRoleGetRequest.wp_PbModelDecode

theorem AuthRoleGetRequest.wp_PbModelClone : AuthRoleGetRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthRoleGetRequest.PbModelClone.wp_proof AuthRoleGetRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.AuthRoleGetRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthRoleGetReqC_codecOk_linked : PbCodecOk (pbAuthRoleGetReqC (GF := GF)) :=
  pbAuthRoleGetReqC_codecOk AuthRoleGetRequest.wp_PbModelSize AuthRoleGetRequest.wp_PbModelAppend
    AuthRoleGetRequest.PbModelIsInit.wp_proof AuthRoleGetRequest.PbModelIsNil.wp_proof AuthRoleGetRequest.wp_PbModelUnmarshal
    AuthRoleGetRequest.wp_PbModelClone

/-- **`etcdserverpb.AuthRoleGetRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthRoleGetReqC_ownedOk_linked : PbOwnedOk (pbAuthRoleGetReqC (GF := GF)) pbAuthRoleGetReqO :=
  pbAuthRoleGetReqC_ownedOk AuthRoleGetRequest.wp_PbModelSizeOwned AuthRoleGetRequest.wp_PbModelAppend
    AuthRoleGetRequest.PbModelIsInit.wp_proof AuthRoleGetRequest.PbModelIsNil.wp_proof AuthRoleGetRequest.wp_PbModelUnmarshal
    AuthRoleGetRequest.PbModelReset.wp_proof

theorem AuthRoleGetRequest.wp_PbModelAppendFail : AuthRoleGetRequest.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  AuthRoleGetRequest.PbModelAppend.wp_proofFail models_lab.pbcodec.AppendTag.wp
    models_lab.pbcodec.AppendString.wp models_lab.pbcodec.ValidString.wp

/-- **`etcdserverpb.AuthRoleGetRequest`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`), over its methods' linked proofs. -/
theorem pbAuthRoleGetReqC_marshalFailOk_linked : PbMarshalFailOk (pbAuthRoleGetReqC (GF := GF)) pbAuthRoleGetReqO :=
  pbAuthRoleGetReqC_marshalFailOk AuthRoleGetRequest.wp_PbModelSize AuthRoleGetRequest.wp_PbModelAppendFail
    AuthRoleGetRequest.PbModelIsInit.wp_proof

/-- **`etcdserverpb.AuthRoleGetRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthRoleGetReqC_exactOk_linked : PbExactOk (pbAuthRoleGetReqC (GF := GF)) pbAuthRoleGetReqO
    (fun c => (pbAuthRoleGetReqC (GF := GF)).data.marshals ((pbAuthRoleGetReqC (GF := GF)).data.modelOf c)) :=
  pbAuthRoleGetReqC_exactOk AuthRoleGetRequest.wp_PbModelSize AuthRoleGetRequest.wp_PbModelSizeOwned AuthRoleGetRequest.wp_PbModelAppend AuthRoleGetRequest.wp_PbModelAppendFail

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthRoleGetReqC_codecOk_linked
#print axioms pbAuthRoleGetReqC_ownedOk_linked
#print axioms pbAuthRoleGetReqC_exactOk_linked
#print axioms pbAuthRoleGetReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
