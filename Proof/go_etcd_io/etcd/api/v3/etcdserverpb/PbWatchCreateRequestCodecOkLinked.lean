/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.WatchCreateRequest`, closed** (#37 S4.3 batch G, 2026-12-04):
`pbWatchCreateReqC_codecOk` and `pbWatchCreateReqC_ownedOk` (`PbWatchCreateRequestCodecOk.lean`) applied to the proofs of
`WatchCreateRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`WatchCreateRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchCreateRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelReset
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

theorem WatchCreateRequest.wp_PbModelSize : WatchCreateRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  WatchCreateRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp models_lab.pbcodec.EncodeBool.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem WatchCreateRequest.wp_PbModelSizeOwned : WatchCreateRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  WatchCreateRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    models_lab.pbcodec.EncodeBool.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem WatchCreateRequest.wp_PbModelAppend : WatchCreateRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  WatchCreateRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp models_lab.pbcodec.AppendBytes.wp models_lab.pbcodec.EncodeBool.wp

theorem WatchCreateRequest.wp_PbModelDecodeField : WatchCreateRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  WatchCreateRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.ConsumeBytes.wp models_lab.pbcodec.CopyBytesOrNil.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem WatchCreateRequest.wp_PbModelDecode : WatchCreateRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  WatchCreateRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp WatchCreateRequest.wp_PbModelDecodeField

theorem WatchCreateRequest.wp_PbModelUnmarshal : WatchCreateRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  WatchCreateRequest.PbModelUnmarshal.wp_proof WatchCreateRequest.wp_PbModelDecode

theorem WatchCreateRequest.wp_PbModelClone : WatchCreateRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  WatchCreateRequest.PbModelClone.wp_proof WatchCreateRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.WatchCreateRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbWatchCreateReqC_codecOk_linked : PbCodecOk (pbWatchCreateReqC (GF := GF)) :=
  pbWatchCreateReqC_codecOk WatchCreateRequest.wp_PbModelSize WatchCreateRequest.wp_PbModelAppend
    WatchCreateRequest.PbModelIsInit.wp_proof WatchCreateRequest.PbModelIsNil.wp_proof WatchCreateRequest.wp_PbModelUnmarshal
    WatchCreateRequest.wp_PbModelClone

/-- **`etcdserverpb.WatchCreateRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbWatchCreateReqC_ownedOk_linked : PbOwnedOk (pbWatchCreateReqC (GF := GF)) pbWatchCreateReqO :=
  pbWatchCreateReqC_ownedOk WatchCreateRequest.wp_PbModelSizeOwned WatchCreateRequest.wp_PbModelAppend
    WatchCreateRequest.PbModelIsInit.wp_proof WatchCreateRequest.PbModelIsNil.wp_proof WatchCreateRequest.wp_PbModelUnmarshal
    WatchCreateRequest.PbModelReset.wp_proof

/-- **`pbWatchCreateReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbWatchCreateReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbWatchCreateReqC (GF := GF)) pbWatchCreateReqO :=
  pbMarshalFailOk_of_total _ _ pbWatchCreateReqC_codecOk_linked
    pbWatchCreateReqC_ownedOk_linked (fun _ => trivial)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbWatchCreateReqC_codecOk_linked
#print axioms pbWatchCreateReqC_ownedOk_linked
#print axioms pbWatchCreateReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
