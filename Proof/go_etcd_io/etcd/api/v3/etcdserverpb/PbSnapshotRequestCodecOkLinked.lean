/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.SnapshotRequest`, closed** (#37 S4.3, 2026-12-03):
`pbSnapshotReqC_codecOk` and `pbSnapshotReqC_ownedOk` (`PbSnapshotRequestCodecOk.lean`) applied to the proofs of
`SnapshotRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`SnapshotRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSnapshotRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotRequest__PbModelReset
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

theorem SnapshotRequest.wp_PbModelSize : SnapshotRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  SnapshotRequest.PbModelSize.wp_proof
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem SnapshotRequest.wp_PbModelSizeOwned : SnapshotRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  SnapshotRequest.PbModelSize.wp_proofOwned
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem SnapshotRequest.wp_PbModelAppend : SnapshotRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  SnapshotRequest.PbModelAppend.wp_proof

theorem SnapshotRequest.wp_PbModelDecodeField : SnapshotRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  SnapshotRequest.PbModelDecodeField.wp_proof
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem SnapshotRequest.wp_PbModelDecode : SnapshotRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  SnapshotRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp SnapshotRequest.wp_PbModelDecodeField

theorem SnapshotRequest.wp_PbModelUnmarshal : SnapshotRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  SnapshotRequest.PbModelUnmarshal.wp_proof SnapshotRequest.wp_PbModelDecode

theorem SnapshotRequest.wp_PbModelClone : SnapshotRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  SnapshotRequest.PbModelClone.wp_proof SnapshotRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.SnapshotRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbSnapshotReqC_codecOk_linked : PbCodecOk (pbSnapshotReqC (GF := GF)) :=
  pbSnapshotReqC_codecOk SnapshotRequest.wp_PbModelSize SnapshotRequest.wp_PbModelAppend
    SnapshotRequest.PbModelIsInit.wp_proof SnapshotRequest.PbModelIsNil.wp_proof SnapshotRequest.wp_PbModelUnmarshal
    SnapshotRequest.wp_PbModelClone

/-- **`etcdserverpb.SnapshotRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbSnapshotReqC_ownedOk_linked : PbOwnedOk (pbSnapshotReqC (GF := GF)) pbSnapshotReqO :=
  pbSnapshotReqC_ownedOk SnapshotRequest.wp_PbModelSizeOwned SnapshotRequest.wp_PbModelAppend
    SnapshotRequest.PbModelIsInit.wp_proof SnapshotRequest.PbModelIsNil.wp_proof SnapshotRequest.wp_PbModelUnmarshal
    SnapshotRequest.PbModelReset.wp_proof

/-- **`pbSnapshotReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbSnapshotReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbSnapshotReqC (GF := GF)) pbSnapshotReqO :=
  pbMarshalFailOk_of_total _ _ pbSnapshotReqC_codecOk_linked
    pbSnapshotReqC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.SnapshotRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbSnapshotReqC_exactOk_linked : PbExactOk (pbSnapshotReqC (GF := GF)) pbSnapshotReqO
    (fun c => (pbSnapshotReqC (GF := GF)).data.marshals ((pbSnapshotReqC (GF := GF)).data.modelOf c)) :=
  pbSnapshotReqC_exactOk SnapshotRequest.wp_PbModelSize SnapshotRequest.wp_PbModelSizeOwned SnapshotRequest.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbSnapshotReqC_codecOk_linked
#print axioms pbSnapshotReqC_ownedOk_linked
#print axioms pbSnapshotReqC_exactOk_linked
#print axioms pbSnapshotReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
