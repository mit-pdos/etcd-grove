/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.WatchCancelRequest`, closed** (#37 S4.3, 2026-12-03):
`pbWatchCancelReqC_codecOk` and `pbWatchCancelReqC_ownedOk` (`PbWatchCancelRequestCodecOk.lean`) applied to the proofs of
`WatchCancelRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`WatchCancelRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchCancelRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCancelRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCancelRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCancelRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCancelRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCancelRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCancelRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCancelRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCancelRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCancelRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCancelRequest__PbModelReset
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

theorem WatchCancelRequest.wp_PbModelSize : WatchCancelRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  WatchCancelRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem WatchCancelRequest.wp_PbModelSizeOwned : WatchCancelRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  WatchCancelRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem WatchCancelRequest.wp_PbModelAppend : WatchCancelRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  WatchCancelRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp

theorem WatchCancelRequest.wp_PbModelDecodeField : WatchCancelRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  WatchCancelRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem WatchCancelRequest.wp_PbModelDecode : WatchCancelRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  WatchCancelRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp WatchCancelRequest.wp_PbModelDecodeField

theorem WatchCancelRequest.wp_PbModelUnmarshal : WatchCancelRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  WatchCancelRequest.PbModelUnmarshal.wp_proof WatchCancelRequest.wp_PbModelDecode

theorem WatchCancelRequest.wp_PbModelClone : WatchCancelRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  WatchCancelRequest.PbModelClone.wp_proof WatchCancelRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.WatchCancelRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbWatchCancelReqC_codecOk_linked : PbCodecOk (pbWatchCancelReqC (GF := GF)) :=
  pbWatchCancelReqC_codecOk WatchCancelRequest.wp_PbModelSize WatchCancelRequest.wp_PbModelAppend
    WatchCancelRequest.PbModelIsInit.wp_proof WatchCancelRequest.PbModelIsNil.wp_proof WatchCancelRequest.wp_PbModelUnmarshal
    WatchCancelRequest.wp_PbModelClone

/-- **`etcdserverpb.WatchCancelRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbWatchCancelReqC_ownedOk_linked : PbOwnedOk (pbWatchCancelReqC (GF := GF)) pbWatchCancelReqO :=
  pbWatchCancelReqC_ownedOk WatchCancelRequest.wp_PbModelSizeOwned WatchCancelRequest.wp_PbModelAppend
    WatchCancelRequest.PbModelIsInit.wp_proof WatchCancelRequest.PbModelIsNil.wp_proof WatchCancelRequest.wp_PbModelUnmarshal
    WatchCancelRequest.PbModelReset.wp_proof

/-- **`pbWatchCancelReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbWatchCancelReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbWatchCancelReqC (GF := GF)) pbWatchCancelReqO :=
  pbMarshalFailOk_of_total _ _ pbWatchCancelReqC_codecOk_linked
    pbWatchCancelReqC_ownedOk_linked (fun _ => trivial)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbWatchCancelReqC_codecOk_linked
#print axioms pbWatchCancelReqC_ownedOk_linked
#print axioms pbWatchCancelReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
