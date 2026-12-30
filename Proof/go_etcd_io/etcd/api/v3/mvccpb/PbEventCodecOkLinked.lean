/-
**`PbCodecOk` and `PbOwnedOk` at `mvccpb.Event`, closed** (#37 S4.3 batch G, 2026-12-04):
`pbEventC_codecOk` and `pbEventC_ownedOk` (`PbEventCodecOk.lean`) applied to the proofs of
`Event`'s generated methods and of its sub-messages' (`mvccpb.KeyValue`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbEventCodecOk
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelReset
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
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

open models_lab.pbcodec in
theorem Event.kv_wp_PbModelSize : mvccpb.KeyValue.PbModelSize.spec (GF := GF) (hG := hG) :=
  mvccpb.KeyValue.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

open models_lab.pbcodec in
theorem Event.kv_wp_PbModelAppend : mvccpb.KeyValue.PbModelAppend.spec (GF := GF) (hG := hG) :=
  mvccpb.KeyValue.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp AppendBytes.wp

open models_lab.pbcodec in
theorem Event.kv_wp_PbModelDecode : mvccpb.KeyValue.PbModelDecode.spec (GF := GF) (hG := hG) :=
  mvccpb.KeyValue.PbModelDecode.wp_proof ConsumeFieldTag.wp
    (mvccpb.KeyValue.PbModelDecodeField.wp_proof ConsumeVarint.wp ConsumeBytes.wp CopyBytesOrNil.wp
      SkipField.wp AppendTag.wp)

open models_lab.pbcodec in
theorem Event.wp_PbModelSize : mvccpb.Event.PbModelSize.spec (GF := GF) (hG := hG) :=
  mvccpb.Event.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 Event.kv_wp_PbModelSize

open models_lab.pbcodec in
theorem Event.wp_PbModelSizeOwned : mvccpb.Event.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  mvccpb.Event.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 Event.kv_wp_PbModelSize

open models_lab.pbcodec in
theorem Event.wp_PbModelAppend : mvccpb.Event.PbModelAppend.spec (GF := GF) (hG := hG) :=
  mvccpb.Event.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp Event.kv_wp_PbModelSize
    Event.kv_wp_PbModelAppend

open models_lab.pbcodec in
theorem Event.wp_PbModelAppendExact : mvccpb.Event.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  mvccpb.Event.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp Event.kv_wp_PbModelSize
    Event.kv_wp_PbModelAppend

open models_lab.pbcodec in
theorem Event.wp_PbModelDecode : mvccpb.Event.PbModelDecode.spec (GF := GF) (hG := hG) :=
  mvccpb.Event.PbModelDecode.wp_proof ConsumeFieldTag.wp
    (mvccpb.Event.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
      ConsumeVarint.wp Event.kv_wp_PbModelDecode)

theorem Event.wp_PbModelUnmarshal : mvccpb.Event.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  mvccpb.Event.PbModelUnmarshal.wp_proof Event.wp_PbModelDecode

theorem Event.wp_PbModelMergeFrom : mvccpb.Event.PbModelMergeFrom.spec (GF := GF) (hG := hG) :=
  mvccpb.Event.PbModelMergeFrom.wp_proof mvccpb.KeyValue.PbModelMergeFrom.wp_proof

theorem Event.wp_PbModelClone : mvccpb.Event.PbModelClone.spec (GF := GF) (hG := hG) :=
  mvccpb.Event.PbModelClone.wp_proof Event.wp_PbModelMergeFrom

/-- **`mvccpb.Event`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbEventC_codecOk_linked : PbCodecOk (pbEventC (GF := GF)) :=
  pbEventC_codecOk Event.wp_PbModelSize Event.wp_PbModelAppend
    mvccpb.Event.PbModelIsInit.wp_proof mvccpb.Event.PbModelIsNil.wp_proof Event.wp_PbModelUnmarshal
    Event.wp_PbModelClone

/-- **`mvccpb.Event`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbEventC_ownedOk_linked : PbOwnedOk (pbEventC (GF := GF)) pbEventO :=
  pbEventC_ownedOk Event.wp_PbModelSizeOwned Event.wp_PbModelAppend
    mvccpb.Event.PbModelIsInit.wp_proof mvccpb.Event.PbModelIsNil.wp_proof Event.wp_PbModelUnmarshal
    mvccpb.Event.PbModelReset.wp_proof

/-- **`pbEventC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbEventC_marshalFailOk_linked :
    PbMarshalFailOk (pbEventC (GF := GF)) pbEventO :=
  pbMarshalFailOk_of_total _ _ pbEventC_codecOk_linked
    pbEventC_ownedOk_linked (fun _ => trivial)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbEventC_codecOk_linked
#print axioms pbEventC_ownedOk_linked
#print axioms pbEventC_marshalFailOk_linked

end EtcdGrove
end Perennial
