/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthStatusRequest`, closed** (#37 S4.3, 2026-12-03):
`pbAuthStatusReqC_codecOk` and `pbAuthStatusReqC_ownedOk` (`PbAuthStatusRequestCodecOk.lean`) applied to the proofs of
`AuthStatusRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`AuthStatusRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthStatusRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthStatusRequest__PbModelReset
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

theorem AuthStatusRequest.wp_PbModelSize : AuthStatusRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthStatusRequest.PbModelSize.wp_proof
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthStatusRequest.wp_PbModelSizeOwned : AuthStatusRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthStatusRequest.PbModelSize.wp_proofOwned
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthStatusRequest.wp_PbModelAppend : AuthStatusRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthStatusRequest.PbModelAppend.wp_proof

theorem AuthStatusRequest.wp_PbModelDecodeField : AuthStatusRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  AuthStatusRequest.PbModelDecodeField.wp_proof
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem AuthStatusRequest.wp_PbModelDecode : AuthStatusRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  AuthStatusRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp AuthStatusRequest.wp_PbModelDecodeField

theorem AuthStatusRequest.wp_PbModelUnmarshal : AuthStatusRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthStatusRequest.PbModelUnmarshal.wp_proof AuthStatusRequest.wp_PbModelDecode

theorem AuthStatusRequest.wp_PbModelClone : AuthStatusRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthStatusRequest.PbModelClone.wp_proof AuthStatusRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.AuthStatusRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthStatusReqC_codecOk_linked : PbCodecOk (pbAuthStatusReqC (GF := GF)) :=
  pbAuthStatusReqC_codecOk AuthStatusRequest.wp_PbModelSize AuthStatusRequest.wp_PbModelAppend
    AuthStatusRequest.PbModelIsInit.wp_proof AuthStatusRequest.PbModelIsNil.wp_proof AuthStatusRequest.wp_PbModelUnmarshal
    AuthStatusRequest.wp_PbModelClone

/-- **`etcdserverpb.AuthStatusRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthStatusReqC_ownedOk_linked : PbOwnedOk (pbAuthStatusReqC (GF := GF)) pbAuthStatusReqO :=
  pbAuthStatusReqC_ownedOk AuthStatusRequest.wp_PbModelSizeOwned AuthStatusRequest.wp_PbModelAppend
    AuthStatusRequest.PbModelIsInit.wp_proof AuthStatusRequest.PbModelIsNil.wp_proof AuthStatusRequest.wp_PbModelUnmarshal
    AuthStatusRequest.PbModelReset.wp_proof

/-- **`pbAuthStatusReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbAuthStatusReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbAuthStatusReqC (GF := GF)) pbAuthStatusReqO :=
  pbMarshalFailOk_of_total _ _ pbAuthStatusReqC_codecOk_linked
    pbAuthStatusReqC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.AuthStatusRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthStatusReqC_exactOk_linked : PbExactOk (pbAuthStatusReqC (GF := GF)) pbAuthStatusReqO
    (fun c => (pbAuthStatusReqC (GF := GF)).data.marshals ((pbAuthStatusReqC (GF := GF)).data.modelOf c)) :=
  pbAuthStatusReqC_exactOk AuthStatusRequest.wp_PbModelSize AuthStatusRequest.wp_PbModelSizeOwned AuthStatusRequest.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthStatusReqC_codecOk_linked
#print axioms pbAuthStatusReqC_ownedOk_linked
#print axioms pbAuthStatusReqC_exactOk_linked
#print axioms pbAuthStatusReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
