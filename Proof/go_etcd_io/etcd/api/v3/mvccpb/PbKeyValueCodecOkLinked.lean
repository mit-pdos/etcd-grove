/-
**`PbCodecOk` and `PbOwnedOk` at `mvccpb.KeyValue`, closed** (2026-12-28): `PbKeyValueCodecOk.lean`'s contracts
applied to the proofs of `KeyValue`'s generated methods, themselves applied to the proofs of their callees
(`models.lab`'s `pbcodec`, `sync/atomic`). None rests on an axiom of this repository (`#print axioms`: Lean's only).
mvcc's `Link.lean` passes them to `proto.Marshal`'s and `proto.Unmarshal`'s proofs.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbKeyValueCodecOk
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelReset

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
theorem KeyValue.wp_PbModelSize : mvccpb.KeyValue.PbModelSize.spec (GF := GF) (hG := hG) :=
  mvccpb.KeyValue.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

open models_lab.pbcodec in
theorem KeyValue.wp_PbModelSizeOwned : mvccpb.KeyValue.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  mvccpb.KeyValue.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

open models_lab.pbcodec in
theorem KeyValue.wp_PbModelAppend : mvccpb.KeyValue.PbModelAppend.spec (GF := GF) (hG := hG) :=
  mvccpb.KeyValue.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp AppendBytes.wp

open models_lab.pbcodec in
theorem KeyValue.wp_PbModelUnmarshal : mvccpb.KeyValue.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  mvccpb.KeyValue.PbModelUnmarshal.wp_proof (mvccpb.KeyValue.PbModelDecode.wp_proof ConsumeFieldTag.wp
    (mvccpb.KeyValue.PbModelDecodeField.wp_proof ConsumeVarint.wp ConsumeBytes.wp CopyBytesOrNil.wp
      SkipField.wp AppendTag.wp))

/-- **`mvccpb.KeyValue`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbKvC_codecOk_linked : PbCodecOk (pbKvC (GF := GF)) :=
  pbKvC_codecOk KeyValue.wp_PbModelSize KeyValue.wp_PbModelAppend
    mvccpb.KeyValue.PbModelIsInit.wp_proof mvccpb.KeyValue.PbModelIsNil.wp_proof KeyValue.wp_PbModelUnmarshal
    (mvccpb.KeyValue.PbModelClone.wp_proof mvccpb.KeyValue.PbModelMergeFrom.wp_proof)

/-- **An owned `mvccpb.KeyValue` marshals, its slices the caller's**, over the linked proofs. -/
theorem pbKvC_ownedMarshalOk_linked (q : KvOwnSl) : PbOwnedMarshalOk (pbKvC (GF := GF)) (pbKvOAt q) :=
  pbKvC_ownedMarshalOkAt KeyValue.wp_PbModelSizeOwned KeyValue.wp_PbModelAppend
    mvccpb.KeyValue.PbModelIsInit.wp_proof mvccpb.KeyValue.PbModelIsNil.wp_proof q

/-- **`mvccpb.KeyValue`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbKvC_ownedOk_linked : PbOwnedOk (pbKvC (GF := GF)) pbKvO :=
  pbKvC_ownedOk KeyValue.wp_PbModelSizeOwned KeyValue.wp_PbModelAppend
    mvccpb.KeyValue.PbModelIsInit.wp_proof mvccpb.KeyValue.PbModelIsNil.wp_proof KeyValue.wp_PbModelUnmarshal
    mvccpb.KeyValue.PbModelReset.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbKvC_codecOk_linked
#print axioms pbKvC_ownedMarshalOk_linked
#print axioms pbKvC_ownedOk_linked

end EtcdGrove
end Perennial
