/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthDisableRequest`, closed** (#37 S4.3, 2026-12-03):
`pbAuthDisableReqC_codecOk` and `pbAuthDisableReqC_ownedOk` (`PbAuthDisableRequestCodecOk.lean`) applied to the proofs of
`AuthDisableRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`AuthDisableRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthDisableRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthDisableRequest__PbModelReset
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

theorem AuthDisableRequest.wp_PbModelSize : AuthDisableRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthDisableRequest.PbModelSize.wp_proof
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthDisableRequest.wp_PbModelSizeOwned : AuthDisableRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthDisableRequest.PbModelSize.wp_proofOwned
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthDisableRequest.wp_PbModelAppend : AuthDisableRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthDisableRequest.PbModelAppend.wp_proof

theorem AuthDisableRequest.wp_PbModelDecodeField : AuthDisableRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  AuthDisableRequest.PbModelDecodeField.wp_proof
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem AuthDisableRequest.wp_PbModelDecode : AuthDisableRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  AuthDisableRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp AuthDisableRequest.wp_PbModelDecodeField

theorem AuthDisableRequest.wp_PbModelUnmarshal : AuthDisableRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthDisableRequest.PbModelUnmarshal.wp_proof AuthDisableRequest.wp_PbModelDecode

theorem AuthDisableRequest.wp_PbModelClone : AuthDisableRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthDisableRequest.PbModelClone.wp_proof AuthDisableRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.AuthDisableRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthDisableReqC_codecOk_linked : PbCodecOk (pbAuthDisableReqC (GF := GF)) :=
  pbAuthDisableReqC_codecOk AuthDisableRequest.wp_PbModelSize AuthDisableRequest.wp_PbModelAppend
    AuthDisableRequest.PbModelIsInit.wp_proof AuthDisableRequest.PbModelIsNil.wp_proof AuthDisableRequest.wp_PbModelUnmarshal
    AuthDisableRequest.wp_PbModelClone

/-- **`etcdserverpb.AuthDisableRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthDisableReqC_ownedOk_linked : PbOwnedOk (pbAuthDisableReqC (GF := GF)) pbAuthDisableReqO :=
  pbAuthDisableReqC_ownedOk AuthDisableRequest.wp_PbModelSizeOwned AuthDisableRequest.wp_PbModelAppend
    AuthDisableRequest.PbModelIsInit.wp_proof AuthDisableRequest.PbModelIsNil.wp_proof AuthDisableRequest.wp_PbModelUnmarshal
    AuthDisableRequest.PbModelReset.wp_proof

/-- **`pbAuthDisableReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbAuthDisableReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbAuthDisableReqC (GF := GF)) pbAuthDisableReqO :=
  pbMarshalFailOk_of_total _ _ pbAuthDisableReqC_codecOk_linked
    pbAuthDisableReqC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.AuthDisableRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthDisableReqC_exactOk_linked : PbExactOk (pbAuthDisableReqC (GF := GF)) pbAuthDisableReqO
    (fun c => (pbAuthDisableReqC (GF := GF)).data.marshals ((pbAuthDisableReqC (GF := GF)).data.modelOf c)) :=
  pbAuthDisableReqC_exactOk AuthDisableRequest.wp_PbModelSize AuthDisableRequest.wp_PbModelSizeOwned AuthDisableRequest.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthDisableReqC_codecOk_linked
#print axioms pbAuthDisableReqC_ownedOk_linked
#print axioms pbAuthDisableReqC_exactOk_linked
#print axioms pbAuthDisableReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
