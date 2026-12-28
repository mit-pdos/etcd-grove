/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthEnableRequest`, closed** (#37 S4.3, 2026-12-03):
`pbAuthEnableReqC_codecOk` and `pbAuthEnableReqC_ownedOk` (`PbAuthEnableRequestCodecOk.lean`) applied to the proofs of
`AuthEnableRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`AuthEnableRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthEnableRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest__PbModelReset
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

theorem AuthEnableRequest.wp_PbModelSize : AuthEnableRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthEnableRequest.PbModelSize.wp_proof
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthEnableRequest.wp_PbModelSizeOwned : AuthEnableRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthEnableRequest.PbModelSize.wp_proofOwned
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AuthEnableRequest.wp_PbModelAppend : AuthEnableRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthEnableRequest.PbModelAppend.wp_proof

theorem AuthEnableRequest.wp_PbModelDecodeField : AuthEnableRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  AuthEnableRequest.PbModelDecodeField.wp_proof
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem AuthEnableRequest.wp_PbModelDecode : AuthEnableRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  AuthEnableRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp AuthEnableRequest.wp_PbModelDecodeField

theorem AuthEnableRequest.wp_PbModelUnmarshal : AuthEnableRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthEnableRequest.PbModelUnmarshal.wp_proof AuthEnableRequest.wp_PbModelDecode

theorem AuthEnableRequest.wp_PbModelClone : AuthEnableRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthEnableRequest.PbModelClone.wp_proof AuthEnableRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.AuthEnableRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthEnableReqC_codecOk_linked : PbCodecOk (pbAuthEnableReqC (GF := GF)) :=
  pbAuthEnableReqC_codecOk AuthEnableRequest.wp_PbModelSize AuthEnableRequest.wp_PbModelAppend
    AuthEnableRequest.PbModelIsInit.wp_proof AuthEnableRequest.PbModelIsNil.wp_proof AuthEnableRequest.wp_PbModelUnmarshal
    AuthEnableRequest.wp_PbModelClone

/-- **`etcdserverpb.AuthEnableRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthEnableReqC_ownedOk_linked : PbOwnedOk (pbAuthEnableReqC (GF := GF)) pbAuthEnableReqO :=
  pbAuthEnableReqC_ownedOk AuthEnableRequest.wp_PbModelSizeOwned AuthEnableRequest.wp_PbModelAppend
    AuthEnableRequest.PbModelIsInit.wp_proof AuthEnableRequest.PbModelIsNil.wp_proof AuthEnableRequest.wp_PbModelUnmarshal
    AuthEnableRequest.PbModelReset.wp_proof

/-- **`pbAuthEnableReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbAuthEnableReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbAuthEnableReqC (GF := GF)) pbAuthEnableReqO :=
  pbMarshalFailOk_of_total _ _ pbAuthEnableReqC_codecOk_linked
    pbAuthEnableReqC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.AuthEnableRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthEnableReqC_exactOk_linked : PbExactOk (pbAuthEnableReqC (GF := GF)) pbAuthEnableReqO
    (fun c => (pbAuthEnableReqC (GF := GF)).data.marshals ((pbAuthEnableReqC (GF := GF)).data.modelOf c)) :=
  pbAuthEnableReqC_exactOk AuthEnableRequest.wp_PbModelSize AuthEnableRequest.wp_PbModelSizeOwned AuthEnableRequest.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthEnableReqC_codecOk_linked
#print axioms pbAuthEnableReqC_ownedOk_linked
#print axioms pbAuthEnableReqC_exactOk_linked
#print axioms pbAuthEnableReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
