/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.WatchResponse`, closed** (#37 S4.3 batch G, by the S4.1 recipe,
2026-12-04): `pbWatchRespC_codecOk` and `pbWatchRespC_ownedOk` (`PbWatchResponseCodecOk.lean`) applied to the proofs
of `WatchResponse`'s generated methods and of its sub-messages' (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`; `mvccpb.Event`, linked in `mvccpb/PbEventCodecOkLinked.lean`), over `models.lab`'s
`pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`). Neither rests on an axiom of
this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbEventCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse__PbModelReset
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchResponseMarshalFailOk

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
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

open models_lab.pbcodec in
theorem WatchResponse.wp_PbModelSize : WatchResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  WatchResponse.PbModelSize.wp_proof SizeVarint.wp EncodeBool.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize Event.wp_PbModelSize

open models_lab.pbcodec in
theorem WatchResponse.wp_PbModelSizeOwned : WatchResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  WatchResponse.PbModelSize.wp_proofOwned SizeVarint.wp EncodeBool.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize Event.wp_PbModelSize

open models_lab.pbcodec in
theorem WatchResponse.wp_PbModelSizeOwnedV : WatchResponse.PbModelSize.specOwnedV (GF := GF) (hG := hG) :=
  WatchResponse.PbModelSize.wp_proofOwnedV SizeVarint.wp EncodeBool.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize Event.wp_PbModelSize

open models_lab.pbcodec in
theorem WatchResponse.wp_PbModelAppend : WatchResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  WatchResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp EncodeBool.wp
    ResponseHeader.wp_PbModelSize ResponseHeader.wp_PbModelAppend Event.wp_PbModelSize Event.wp_PbModelAppend

open models_lab.pbcodec in
theorem WatchResponse.wp_PbModelUnmarshal : WatchResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  WatchResponse.PbModelUnmarshal.wp_proof
    (WatchResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (WatchResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ConsumeVarint.wp ValidUTF8.wp Event.wp_PbModelDecode))

theorem WatchResponse.wp_PbModelClone : WatchResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  WatchResponse.PbModelClone.wp_proof
    (WatchResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof Event.wp_PbModelMergeFrom)

/-- **`etcdserverpb.WatchResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbWatchRespC_codecOk_linked : PbCodecOk (pbWatchRespC (GF := GF)) :=
  pbWatchRespC_codecOk WatchResponse.wp_PbModelSize WatchResponse.wp_PbModelAppend
    WatchResponse.PbModelIsInit.wp_proof WatchResponse.PbModelIsNil.wp_proof WatchResponse.wp_PbModelUnmarshal
    WatchResponse.wp_PbModelClone

/-- **`etcdserverpb.WatchResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbWatchRespC_ownedOk_linked : PbOwnedOk (pbWatchRespC (GF := GF)) pbWatchRespO :=
  pbWatchRespC_ownedOk WatchResponse.wp_PbModelSizeOwned WatchResponse.wp_PbModelAppend
    WatchResponse.PbModelIsInit.wp_proof WatchResponse.PbModelIsNil.wp_proof WatchResponse.wp_PbModelUnmarshal
    WatchResponse.PbModelReset.wp_proof

open models_lab.pbcodec in
theorem WatchResponse.wp_PbModelAppendFail : WatchResponse.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  WatchResponse.PbModelAppend.wp_proofFail AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp EncodeBool.wp
    ResponseHeader.wp_PbModelSize ResponseHeader.wp_PbModelAppend Event.wp_PbModelSize Event.wp_PbModelAppend

/-- **`etcdserverpb.WatchResponse`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`), over its methods' linked proofs. -/
theorem pbWatchRespC_marshalFailOk_linked : PbMarshalFailOk (pbWatchRespC (GF := GF)) pbWatchRespO :=
  pbWatchRespC_marshalFailOk WatchResponse.wp_PbModelSize WatchResponse.wp_PbModelAppendFail
    WatchResponse.PbModelIsInit.wp_proof

open models_lab.pbcodec in
theorem WatchResponse.wp_PbModelAppendExact : WatchResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  WatchResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp EncodeBool.wp
    ResponseHeader.wp_PbModelSize ResponseHeader.wp_PbModelAppend Event.wp_PbModelSize Event.wp_PbModelAppendExact

/-- **`etcdserverpb.WatchResponse`'s generated marshal writes the content's encoding at every size**
(`PbExactSeqOk`), over the linked proofs. -/
theorem pbWatchRespC_exactSeqOk_linked :
    PbExactSeqOk (pbWatchRespC (GF := GF)) pbWatchRespO (fun _ => True) :=
  pbWatchRespC_exactSeqOk WatchResponse.wp_PbModelSize WatchResponse.wp_PbModelSizeOwned
    WatchResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbWatchRespC_codecOk_linked
#print axioms pbWatchRespC_ownedOk_linked
#print axioms pbWatchRespC_marshalFailOk_linked
#print axioms pbWatchRespC_exactSeqOk_linked

end EtcdGrove
end Perennial
