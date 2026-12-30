/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.WatchRequest`, closed** (#37 S4.3 batch G, 2026-12-04):
`pbWatchReqC_codecOk` and `pbWatchReqC_ownedOk` (`PbWatchRequestCodecOk.lean`) applied to the proofs of
`WatchRequest`'s generated methods, themselves applied to the proofs of their callees (the three members' linked
methods, `PbWatch{Create,Cancel,Progress}RequestCodecOkLinked.lean`; `models.lab`'s `pbcodec`, linked in
`Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither rests on an axiom of this
repository (`#print axioms`: Lean's only). A linking module; nothing imports it. (`WatchRequest`'s methods are
linked here only: no `Link.lean` reaches them until a client's proof calls `proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchCreateRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchCancelRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchProgressRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelReset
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

theorem WatchRequest.wp_PbModelSize : WatchRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  WatchRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32
    WatchCreateRequest.wp_PbModelSize WatchCancelRequest.wp_PbModelSize WatchProgressRequest.wp_PbModelSize

theorem WatchRequest.wp_PbModelSizeOwned : WatchRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  WatchRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32
    WatchCreateRequest.wp_PbModelSize WatchCancelRequest.wp_PbModelSize WatchProgressRequest.wp_PbModelSize

theorem WatchRequest.wp_PbModelAppend : WatchRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  WatchRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp
    WatchCreateRequest.wp_PbModelSize WatchCancelRequest.wp_PbModelSize WatchProgressRequest.wp_PbModelSize
    WatchCreateRequest.wp_PbModelAppend WatchCancelRequest.wp_PbModelAppend WatchProgressRequest.wp_PbModelAppend

theorem WatchRequest.wp_PbModelDecodeField : WatchRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  WatchRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp models_lab.pbcodec.SkipField.wp
    models_lab.pbcodec.AppendTag.wp
    WatchCreateRequest.wp_PbModelDecode WatchCancelRequest.wp_PbModelDecode WatchProgressRequest.wp_PbModelDecode

theorem WatchRequest.wp_PbModelDecode : WatchRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  WatchRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp WatchRequest.wp_PbModelDecodeField

theorem WatchRequest.wp_PbModelUnmarshal : WatchRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  WatchRequest.PbModelUnmarshal.wp_proof WatchRequest.wp_PbModelDecode

theorem WatchRequest.wp_PbModelMergeFrom : WatchRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG) :=
  WatchRequest.PbModelMergeFrom.wp_proof WatchCreateRequest.PbModelMergeFrom.wp_proof
    WatchCancelRequest.PbModelMergeFrom.wp_proof WatchProgressRequest.PbModelMergeFrom.wp_proof

theorem WatchRequest.wp_PbModelClone : WatchRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  WatchRequest.PbModelClone.wp_proof WatchRequest.wp_PbModelMergeFrom

/-- **`etcdserverpb.WatchRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbWatchReqC_codecOk_linked : PbCodecOk (pbWatchReqC (GF := GF)) :=
  pbWatchReqC_codecOk WatchRequest.wp_PbModelSize WatchRequest.wp_PbModelAppend
    WatchRequest.PbModelIsInit.wp_proof WatchRequest.PbModelIsNil.wp_proof WatchRequest.wp_PbModelUnmarshal
    WatchRequest.wp_PbModelClone

/-- **`etcdserverpb.WatchRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbWatchReqC_ownedOk_linked : PbOwnedOk (pbWatchReqC (GF := GF)) pbWatchReqO :=
  pbWatchReqC_ownedOk WatchRequest.wp_PbModelSizeOwned WatchRequest.wp_PbModelAppend
    WatchRequest.PbModelIsInit.wp_proof WatchRequest.PbModelIsNil.wp_proof WatchRequest.wp_PbModelUnmarshal
    WatchRequest.PbModelReset.wp_proof

/-- **`pbWatchReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbWatchReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbWatchReqC (GF := GF)) pbWatchReqO :=
  pbMarshalFailOk_of_total _ _ pbWatchReqC_codecOk_linked
    pbWatchReqC_ownedOk_linked (fun _ => trivial)

theorem WatchRequest.wp_PbModelAppendExact : WatchRequest.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  WatchRequest.PbModelAppend.wp_proofExact models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp
    WatchCreateRequest.wp_PbModelSize WatchCancelRequest.wp_PbModelSize WatchProgressRequest.wp_PbModelSize
    WatchCreateRequest.wp_PbModelAppend WatchCancelRequest.wp_PbModelAppend WatchProgressRequest.wp_PbModelAppend

/-- **`etcdserverpb.WatchRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbWatchReqC_exactOk_linked : PbExactOk (pbWatchReqC (GF := GF)) pbWatchReqO
    (fun c => (pbWatchReqC (GF := GF)).data.marshals ((pbWatchReqC (GF := GF)).data.modelOf c)) :=
  pbWatchReqC_exactOk WatchRequest.wp_PbModelSize WatchRequest.wp_PbModelSizeOwned WatchRequest.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbWatchReqC_codecOk_linked
#print axioms pbWatchReqC_ownedOk_linked
#print axioms pbWatchReqC_exactOk_linked
#print axioms pbWatchReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
