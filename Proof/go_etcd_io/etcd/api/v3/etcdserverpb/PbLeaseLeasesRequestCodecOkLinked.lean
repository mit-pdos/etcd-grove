/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.LeaseLeasesRequest`, closed** (#37 S4.3, 2026-12-03):
`pbLeaseLeasesReqC_codecOk` and `pbLeaseLeasesReqC_ownedOk` (`PbLeaseLeasesRequestCodecOk.lean`) applied to the proofs of
`LeaseLeasesRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`LeaseLeasesRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseLeasesRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesRequest__PbModelReset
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

theorem LeaseLeasesRequest.wp_PbModelSize : LeaseLeasesRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  LeaseLeasesRequest.PbModelSize.wp_proof
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem LeaseLeasesRequest.wp_PbModelSizeOwned : LeaseLeasesRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  LeaseLeasesRequest.PbModelSize.wp_proofOwned
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem LeaseLeasesRequest.wp_PbModelAppend : LeaseLeasesRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  LeaseLeasesRequest.PbModelAppend.wp_proof

theorem LeaseLeasesRequest.wp_PbModelDecodeField : LeaseLeasesRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  LeaseLeasesRequest.PbModelDecodeField.wp_proof
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem LeaseLeasesRequest.wp_PbModelDecode : LeaseLeasesRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  LeaseLeasesRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp LeaseLeasesRequest.wp_PbModelDecodeField

theorem LeaseLeasesRequest.wp_PbModelUnmarshal : LeaseLeasesRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  LeaseLeasesRequest.PbModelUnmarshal.wp_proof LeaseLeasesRequest.wp_PbModelDecode

theorem LeaseLeasesRequest.wp_PbModelClone : LeaseLeasesRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  LeaseLeasesRequest.PbModelClone.wp_proof LeaseLeasesRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.LeaseLeasesRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbLeaseLeasesReqC_codecOk_linked : PbCodecOk (pbLeaseLeasesReqC (GF := GF)) :=
  pbLeaseLeasesReqC_codecOk LeaseLeasesRequest.wp_PbModelSize LeaseLeasesRequest.wp_PbModelAppend
    LeaseLeasesRequest.PbModelIsInit.wp_proof LeaseLeasesRequest.PbModelIsNil.wp_proof LeaseLeasesRequest.wp_PbModelUnmarshal
    LeaseLeasesRequest.wp_PbModelClone

/-- **`etcdserverpb.LeaseLeasesRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbLeaseLeasesReqC_ownedOk_linked : PbOwnedOk (pbLeaseLeasesReqC (GF := GF)) pbLeaseLeasesReqO :=
  pbLeaseLeasesReqC_ownedOk LeaseLeasesRequest.wp_PbModelSizeOwned LeaseLeasesRequest.wp_PbModelAppend
    LeaseLeasesRequest.PbModelIsInit.wp_proof LeaseLeasesRequest.PbModelIsNil.wp_proof LeaseLeasesRequest.wp_PbModelUnmarshal
    LeaseLeasesRequest.PbModelReset.wp_proof

/-- **`pbLeaseLeasesReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbLeaseLeasesReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbLeaseLeasesReqC (GF := GF)) pbLeaseLeasesReqO :=
  pbMarshalFailOk_of_total _ _ pbLeaseLeasesReqC_codecOk_linked
    pbLeaseLeasesReqC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.LeaseLeasesRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbLeaseLeasesReqC_exactOk_linked : PbExactOk (pbLeaseLeasesReqC (GF := GF)) pbLeaseLeasesReqO
    (fun c => (pbLeaseLeasesReqC (GF := GF)).data.marshals ((pbLeaseLeasesReqC (GF := GF)).data.modelOf c)) :=
  pbLeaseLeasesReqC_exactOk LeaseLeasesRequest.wp_PbModelSize LeaseLeasesRequest.wp_PbModelSizeOwned LeaseLeasesRequest.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbLeaseLeasesReqC_codecOk_linked
#print axioms pbLeaseLeasesReqC_ownedOk_linked
#print axioms pbLeaseLeasesReqC_exactOk_linked
#print axioms pbLeaseLeasesReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
