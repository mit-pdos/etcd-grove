/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthRoleListRequest`, closed** (#37 S4.3, 2026-12-03):
`pbAuthRoleListReqC_codecOk` and `pbAuthRoleListReqC_ownedOk` (`PbAuthRoleListRequestCodecOk.lean`) applied to the proofs of
`AuthRoleListRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`AuthRoleListRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleListRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListRequest__PbModelReset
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

theorem AuthRoleListRequest.wp_PbModelSize : AuthRoleListRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthRoleListRequest.PbModelSize.wp_proof
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthRoleListRequest.wp_PbModelSizeOwned : AuthRoleListRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthRoleListRequest.PbModelSize.wp_proofOwned
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthRoleListRequest.wp_PbModelAppend : AuthRoleListRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthRoleListRequest.PbModelAppend.wp_proof

theorem AuthRoleListRequest.wp_PbModelDecodeField : AuthRoleListRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  AuthRoleListRequest.PbModelDecodeField.wp_proof
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem AuthRoleListRequest.wp_PbModelDecode : AuthRoleListRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  AuthRoleListRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp AuthRoleListRequest.wp_PbModelDecodeField

theorem AuthRoleListRequest.wp_PbModelUnmarshal : AuthRoleListRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthRoleListRequest.PbModelUnmarshal.wp_proof AuthRoleListRequest.wp_PbModelDecode

theorem AuthRoleListRequest.wp_PbModelClone : AuthRoleListRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthRoleListRequest.PbModelClone.wp_proof AuthRoleListRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.AuthRoleListRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthRoleListReqC_codecOk_linked : PbCodecOk (pbAuthRoleListReqC (GF := GF)) :=
  pbAuthRoleListReqC_codecOk AuthRoleListRequest.wp_PbModelSize AuthRoleListRequest.wp_PbModelAppend
    AuthRoleListRequest.PbModelIsInit.wp_proof AuthRoleListRequest.PbModelIsNil.wp_proof AuthRoleListRequest.wp_PbModelUnmarshal
    AuthRoleListRequest.wp_PbModelClone

/-- **`etcdserverpb.AuthRoleListRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthRoleListReqC_ownedOk_linked : PbOwnedOk (pbAuthRoleListReqC (GF := GF)) pbAuthRoleListReqO :=
  pbAuthRoleListReqC_ownedOk AuthRoleListRequest.wp_PbModelSizeOwned AuthRoleListRequest.wp_PbModelAppend
    AuthRoleListRequest.PbModelIsInit.wp_proof AuthRoleListRequest.PbModelIsNil.wp_proof AuthRoleListRequest.wp_PbModelUnmarshal
    AuthRoleListRequest.PbModelReset.wp_proof

/-- **`pbAuthRoleListReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbAuthRoleListReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbAuthRoleListReqC (GF := GF)) pbAuthRoleListReqO :=
  pbMarshalFailOk_of_total _ _ pbAuthRoleListReqC_codecOk_linked
    pbAuthRoleListReqC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.AuthRoleListRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthRoleListReqC_exactOk_linked : PbExactOk (pbAuthRoleListReqC (GF := GF)) pbAuthRoleListReqO
    (fun c => (pbAuthRoleListReqC (GF := GF)).data.marshals ((pbAuthRoleListReqC (GF := GF)).data.modelOf c)) :=
  pbAuthRoleListReqC_exactOk AuthRoleListRequest.wp_PbModelSize AuthRoleListRequest.wp_PbModelSizeOwned AuthRoleListRequest.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthRoleListReqC_codecOk_linked
#print axioms pbAuthRoleListReqC_ownedOk_linked
#print axioms pbAuthRoleListReqC_exactOk_linked
#print axioms pbAuthRoleListReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
