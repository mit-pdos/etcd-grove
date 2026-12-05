/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.WatchProgressRequest`, closed** (#37 S4.3 batch F, 2026-12-03, `AuthEnableRequest`'s files renamed):
`pbWatchProgressReqC_codecOk` and `pbWatchProgressReqC_ownedOk` (`PbWatchProgressRequestCodecOk.lean`) applied to the proofs of
`WatchProgressRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`WatchProgressRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchProgressRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchProgressRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchProgressRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchProgressRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchProgressRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchProgressRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchProgressRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchProgressRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchProgressRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchProgressRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchProgressRequest__PbModelReset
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

theorem WatchProgressRequest.wp_PbModelSize : WatchProgressRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  WatchProgressRequest.PbModelSize.wp_proof
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem WatchProgressRequest.wp_PbModelSizeOwned : WatchProgressRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  WatchProgressRequest.PbModelSize.wp_proofOwned
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem WatchProgressRequest.wp_PbModelAppend : WatchProgressRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  WatchProgressRequest.PbModelAppend.wp_proof

theorem WatchProgressRequest.wp_PbModelDecodeField : WatchProgressRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  WatchProgressRequest.PbModelDecodeField.wp_proof
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem WatchProgressRequest.wp_PbModelDecode : WatchProgressRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  WatchProgressRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp WatchProgressRequest.wp_PbModelDecodeField

theorem WatchProgressRequest.wp_PbModelUnmarshal : WatchProgressRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  WatchProgressRequest.PbModelUnmarshal.wp_proof WatchProgressRequest.wp_PbModelDecode

theorem WatchProgressRequest.wp_PbModelClone : WatchProgressRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  WatchProgressRequest.PbModelClone.wp_proof WatchProgressRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.WatchProgressRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbWatchProgressReqC_codecOk_linked : PbCodecOk (pbWatchProgressReqC (GF := GF)) :=
  pbWatchProgressReqC_codecOk WatchProgressRequest.wp_PbModelSize WatchProgressRequest.wp_PbModelAppend
    WatchProgressRequest.PbModelIsInit.wp_proof WatchProgressRequest.PbModelIsNil.wp_proof WatchProgressRequest.wp_PbModelUnmarshal
    WatchProgressRequest.wp_PbModelClone

/-- **`etcdserverpb.WatchProgressRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbWatchProgressReqC_ownedOk_linked : PbOwnedOk (pbWatchProgressReqC (GF := GF)) pbWatchProgressReqO :=
  pbWatchProgressReqC_ownedOk WatchProgressRequest.wp_PbModelSizeOwned WatchProgressRequest.wp_PbModelAppend
    WatchProgressRequest.PbModelIsInit.wp_proof WatchProgressRequest.PbModelIsNil.wp_proof WatchProgressRequest.wp_PbModelUnmarshal
    WatchProgressRequest.PbModelReset.wp_proof

/-- **`pbWatchProgressReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbWatchProgressReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbWatchProgressReqC (GF := GF)) pbWatchProgressReqO :=
  pbMarshalFailOk_of_total _ _ pbWatchProgressReqC_codecOk_linked
    pbWatchProgressReqC_ownedOk_linked (fun _ => trivial)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbWatchProgressReqC_codecOk_linked
#print axioms pbWatchProgressReqC_ownedOk_linked
#print axioms pbWatchProgressReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
