/-
The linked proofs of `PbCodecOk`, `PbOwnedOk` and `PbExactOk` for `etcdserverpb.SnapshotResponse`
use the generated methods, the header proofs from `PbPutResponseCodecOkLinked.lean`,
the shared `models.lab/pbcodec` results and Perennial's `sync/atomic` proofs.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSnapshotResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse__PbModelReset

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
theorem SnapshotResponse.wp_PbModelSize : SnapshotResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  SnapshotResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem SnapshotResponse.wp_PbModelSizeOwned : SnapshotResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  SnapshotResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem SnapshotResponse.wp_PbModelAppend : SnapshotResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  SnapshotResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp AppendBytes.wp AppendString.wp ValidString.wp
    ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem SnapshotResponse.wp_PbModelUnmarshal : SnapshotResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  SnapshotResponse.PbModelUnmarshal.wp_proof
    (SnapshotResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (SnapshotResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ConsumeVarint.wp ValidUTF8.wp CopyBytesOrNil.wp))

theorem SnapshotResponse.wp_PbModelClone : SnapshotResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  SnapshotResponse.PbModelClone.wp_proof
    (SnapshotResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.SnapshotResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbSnapshotRespC_codecOk_linked : PbCodecOk (pbSnapshotRespC (GF := GF)) :=
  pbSnapshotRespC_codecOk SnapshotResponse.wp_PbModelSize SnapshotResponse.wp_PbModelAppend
    SnapshotResponse.PbModelIsInit.wp_proof SnapshotResponse.PbModelIsNil.wp_proof SnapshotResponse.wp_PbModelUnmarshal
    SnapshotResponse.wp_PbModelClone

/-- **`etcdserverpb.SnapshotResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbSnapshotRespC_ownedOk_linked : PbOwnedOk (pbSnapshotRespC (GF := GF)) pbSnapshotRespO :=
  pbSnapshotRespC_ownedOk SnapshotResponse.wp_PbModelSizeOwned SnapshotResponse.wp_PbModelAppend
    SnapshotResponse.PbModelIsInit.wp_proof SnapshotResponse.PbModelIsNil.wp_proof SnapshotResponse.wp_PbModelUnmarshal
    SnapshotResponse.PbModelReset.wp_proof

open models_lab.pbcodec in
theorem SnapshotResponse.wp_PbModelAppendExact : SnapshotResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  SnapshotResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp AppendBytes.wp AppendString.wp ValidString.wp
    ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- The generated snapshot reply marshaler satisfies the exact encoding contract. -/
theorem pbSnapshotRespC_exactOk_linked : PbExactOk (pbSnapshotRespC (GF := GF)) pbSnapshotRespO
    (fun c => (pbSnapshotRespC (GF := GF)).data.marshals ((pbSnapshotRespC (GF := GF)).data.modelOf c)) :=
  pbSnapshotRespC_exactOk SnapshotResponse.wp_PbModelSize SnapshotResponse.wp_PbModelSizeOwned SnapshotResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbSnapshotRespC_codecOk_linked
#print axioms pbSnapshotRespC_ownedOk_linked
#print axioms pbSnapshotRespC_exactOk_linked

end EtcdGrove
end Perennial
