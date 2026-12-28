/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthUserListRequest`, closed** (#37 S4.3, 2026-12-03):
`pbAuthUserListReqC_codecOk` and `pbAuthUserListReqC_ownedOk` (`PbAuthUserListRequestCodecOk.lean`) applied to the proofs of
`AuthUserListRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`AuthUserListRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserListRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserListRequest__PbModelReset
public import Proof.google_golang_org.protobuf.proto.PbMarshalFailTotal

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

theorem AuthUserListRequest.wp_PbModelSize : AuthUserListRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthUserListRequest.PbModelSize.wp_proof
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthUserListRequest.wp_PbModelSizeOwned : AuthUserListRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthUserListRequest.PbModelSize.wp_proofOwned
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthUserListRequest.wp_PbModelAppend : AuthUserListRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthUserListRequest.PbModelAppend.wp_proof

theorem AuthUserListRequest.wp_PbModelDecodeField : AuthUserListRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  AuthUserListRequest.PbModelDecodeField.wp_proof
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem AuthUserListRequest.wp_PbModelDecode : AuthUserListRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  AuthUserListRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp AuthUserListRequest.wp_PbModelDecodeField

theorem AuthUserListRequest.wp_PbModelUnmarshal : AuthUserListRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthUserListRequest.PbModelUnmarshal.wp_proof AuthUserListRequest.wp_PbModelDecode

theorem AuthUserListRequest.wp_PbModelClone : AuthUserListRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthUserListRequest.PbModelClone.wp_proof AuthUserListRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.AuthUserListRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthUserListReqC_codecOk_linked : PbCodecOk (pbAuthUserListReqC (GF := GF)) :=
  pbAuthUserListReqC_codecOk AuthUserListRequest.wp_PbModelSize AuthUserListRequest.wp_PbModelAppend
    AuthUserListRequest.PbModelIsInit.wp_proof AuthUserListRequest.PbModelIsNil.wp_proof AuthUserListRequest.wp_PbModelUnmarshal
    AuthUserListRequest.wp_PbModelClone

/-- **`etcdserverpb.AuthUserListRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthUserListReqC_ownedOk_linked : PbOwnedOk (pbAuthUserListReqC (GF := GF)) pbAuthUserListReqO :=
  pbAuthUserListReqC_ownedOk AuthUserListRequest.wp_PbModelSizeOwned AuthUserListRequest.wp_PbModelAppend
    AuthUserListRequest.PbModelIsInit.wp_proof AuthUserListRequest.PbModelIsNil.wp_proof AuthUserListRequest.wp_PbModelUnmarshal
    AuthUserListRequest.PbModelReset.wp_proof

/-- **`pbAuthUserListReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbAuthUserListReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbAuthUserListReqC (GF := GF)) pbAuthUserListReqO :=
  pbMarshalFailOk_of_total _ _ pbAuthUserListReqC_codecOk_linked
    pbAuthUserListReqC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.AuthUserListRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthUserListReqC_exactOk_linked : PbExactOk (pbAuthUserListReqC (GF := GF)) pbAuthUserListReqO
    (fun c => (pbAuthUserListReqC (GF := GF)).data.marshals ((pbAuthUserListReqC (GF := GF)).data.modelOf c)) :=
  pbAuthUserListReqC_exactOk AuthUserListRequest.wp_PbModelSize AuthUserListRequest.wp_PbModelSizeOwned AuthUserListRequest.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthUserListReqC_codecOk_linked
#print axioms pbAuthUserListReqC_ownedOk_linked
#print axioms pbAuthUserListReqC_exactOk_linked
#print axioms pbAuthUserListReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
