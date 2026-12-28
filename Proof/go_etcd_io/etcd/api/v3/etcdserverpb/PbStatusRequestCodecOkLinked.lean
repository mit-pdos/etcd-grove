/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.StatusRequest`, closed** (#37 S4.3, 2026-12-03):
`pbStatusReqC_codecOk` and `pbStatusReqC_ownedOk` (`PbStatusRequestCodecOk.lean`) applied to the proofs of
`StatusRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`StatusRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbStatusRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.StatusRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.StatusRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.StatusRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.StatusRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.StatusRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.StatusRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.StatusRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.StatusRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.StatusRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.StatusRequest__PbModelReset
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

theorem StatusRequest.wp_PbModelSize : StatusRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  StatusRequest.PbModelSize.wp_proof
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem StatusRequest.wp_PbModelSizeOwned : StatusRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  StatusRequest.PbModelSize.wp_proofOwned
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem StatusRequest.wp_PbModelAppend : StatusRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  StatusRequest.PbModelAppend.wp_proof

theorem StatusRequest.wp_PbModelDecodeField : StatusRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  StatusRequest.PbModelDecodeField.wp_proof
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem StatusRequest.wp_PbModelDecode : StatusRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  StatusRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp StatusRequest.wp_PbModelDecodeField

theorem StatusRequest.wp_PbModelUnmarshal : StatusRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  StatusRequest.PbModelUnmarshal.wp_proof StatusRequest.wp_PbModelDecode

theorem StatusRequest.wp_PbModelClone : StatusRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  StatusRequest.PbModelClone.wp_proof StatusRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.StatusRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbStatusReqC_codecOk_linked : PbCodecOk (pbStatusReqC (GF := GF)) :=
  pbStatusReqC_codecOk StatusRequest.wp_PbModelSize StatusRequest.wp_PbModelAppend
    StatusRequest.PbModelIsInit.wp_proof StatusRequest.PbModelIsNil.wp_proof StatusRequest.wp_PbModelUnmarshal
    StatusRequest.wp_PbModelClone

/-- **`etcdserverpb.StatusRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbStatusReqC_ownedOk_linked : PbOwnedOk (pbStatusReqC (GF := GF)) pbStatusReqO :=
  pbStatusReqC_ownedOk StatusRequest.wp_PbModelSizeOwned StatusRequest.wp_PbModelAppend
    StatusRequest.PbModelIsInit.wp_proof StatusRequest.PbModelIsNil.wp_proof StatusRequest.wp_PbModelUnmarshal
    StatusRequest.PbModelReset.wp_proof

/-- **`pbStatusReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbStatusReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbStatusReqC (GF := GF)) pbStatusReqO :=
  pbMarshalFailOk_of_total _ _ pbStatusReqC_codecOk_linked
    pbStatusReqC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.StatusRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbStatusReqC_exactOk_linked : PbExactOk (pbStatusReqC (GF := GF)) pbStatusReqO
    (fun c => (pbStatusReqC (GF := GF)).data.marshals ((pbStatusReqC (GF := GF)).data.modelOf c)) :=
  pbStatusReqC_exactOk StatusRequest.wp_PbModelSize StatusRequest.wp_PbModelSizeOwned StatusRequest.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbStatusReqC_codecOk_linked
#print axioms pbStatusReqC_ownedOk_linked
#print axioms pbStatusReqC_exactOk_linked
#print axioms pbStatusReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
