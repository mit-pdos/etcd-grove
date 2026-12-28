/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.RequestOp` and `etcdserverpb.TxnRequest`, closed** (#37 S4.3
batch E, 2026-12-03): `pbReqOpC_codecOk`/`pbReqOpC_ownedOk` (`PbRequestOpCodecOk.lean`) and
`pbTxnReqC_codecOk`/`pbTxnReqC_ownedOk` (`PbTxnRequestCodecOk.lean`) applied to the proofs of both types'
generated methods (the four recursive groups, `etc/recursive-groups.txt`, each module declaring its members'
`wp_proof`s) and of their sub-messages' (`RangeRequest`, `PutRequest`, `DeleteRangeRequest`, `Compare`, linked
in their `Pb<T>CodecOkLinked.lean`), over `models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and
`sync/atomic` (Perennial's `Link`). None rests on an axiom of this repository (`#print axioms`: Lean's only).
A linking module; nothing imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRequestOpCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompareCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelReset
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__PbModelReset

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

open models_lab.pbcodec in
theorem RequestOp.wp_PbModelSize : RequestOp.PbModelSize.spec (GF := GF) (hG := hG) :=
  RequestOp.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 RangeRequest.wp_PbModelSize PutRequest.wp_PbModelSize
    DeleteRangeRequest.wp_PbModelSize Compare.wp_PbModelSize

open models_lab.pbcodec in
theorem TxnRequest.wp_PbModelSize : TxnRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  TxnRequest.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 RangeRequest.wp_PbModelSize PutRequest.wp_PbModelSize
    DeleteRangeRequest.wp_PbModelSize Compare.wp_PbModelSize

open models_lab.pbcodec in
theorem RequestOp.wp_PbModelSizeOwned : RequestOp.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  RequestOp.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 RangeRequest.wp_PbModelSize PutRequest.wp_PbModelSize
    DeleteRangeRequest.wp_PbModelSize TxnRequest.wp_PbModelSize

open models_lab.pbcodec in
theorem TxnRequest.wp_PbModelSizeOwned : TxnRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  TxnRequest.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 Compare.wp_PbModelSize RequestOp.wp_PbModelSize

open models_lab.pbcodec in
theorem RequestOp.wp_PbModelAppend : RequestOp.PbModelAppend.spec (GF := GF) (hG := hG) :=
  RequestOp.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp RangeRequest.wp_PbModelSize
    PutRequest.wp_PbModelSize DeleteRangeRequest.wp_PbModelSize Compare.wp_PbModelSize RequestOp.wp_PbModelSize
    TxnRequest.wp_PbModelSize RangeRequest.wp_PbModelAppend PutRequest.wp_PbModelAppend
    DeleteRangeRequest.wp_PbModelAppend Compare.wp_PbModelAppend

open models_lab.pbcodec in
theorem TxnRequest.wp_PbModelAppend : TxnRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  TxnRequest.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp RangeRequest.wp_PbModelSize
    PutRequest.wp_PbModelSize DeleteRangeRequest.wp_PbModelSize Compare.wp_PbModelSize RequestOp.wp_PbModelSize
    TxnRequest.wp_PbModelSize RangeRequest.wp_PbModelAppend PutRequest.wp_PbModelAppend
    DeleteRangeRequest.wp_PbModelAppend Compare.wp_PbModelAppend

open models_lab.pbcodec in
theorem TxnRequest.wp_PbModelAppendExact : TxnRequest.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  TxnRequest.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp RangeRequest.wp_PbModelSize
    PutRequest.wp_PbModelSize DeleteRangeRequest.wp_PbModelSize Compare.wp_PbModelSize RequestOp.wp_PbModelSize
    TxnRequest.wp_PbModelSize RangeRequest.wp_PbModelAppend PutRequest.wp_PbModelAppend
    DeleteRangeRequest.wp_PbModelAppend Compare.wp_PbModelAppend

open models_lab.pbcodec in
theorem RequestOp.wp_PbModelDecode : RequestOp.PbModelDecode.spec (GF := GF) (hG := hG) :=
  RequestOp.PbModelDecode.wp_proof ConsumeFieldTag.wp ConsumeBytes.wp SkipField.wp AppendTag.wp
    RangeRequest.wp_PbModelDecode PutRequest.wp_PbModelDecode DeleteRangeRequest.wp_PbModelDecode
    Compare.wp_PbModelDecode

open models_lab.pbcodec in
theorem TxnRequest.wp_PbModelDecode : TxnRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  TxnRequest.PbModelDecode.wp_proof ConsumeFieldTag.wp ConsumeBytes.wp SkipField.wp AppendTag.wp
    RangeRequest.wp_PbModelDecode PutRequest.wp_PbModelDecode DeleteRangeRequest.wp_PbModelDecode
    Compare.wp_PbModelDecode

open models_lab.pbcodec in
theorem RequestOp.wp_PbModelDecodeField : RequestOp.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  RequestOp.PbModelDecodeField.wp_proof ConsumeFieldTag.wp ConsumeBytes.wp SkipField.wp AppendTag.wp
    RangeRequest.wp_PbModelDecode PutRequest.wp_PbModelDecode DeleteRangeRequest.wp_PbModelDecode
    Compare.wp_PbModelDecode

open models_lab.pbcodec in
theorem TxnRequest.wp_PbModelDecodeField : TxnRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  TxnRequest.PbModelDecodeField.wp_proof ConsumeFieldTag.wp ConsumeBytes.wp SkipField.wp AppendTag.wp
    RangeRequest.wp_PbModelDecode PutRequest.wp_PbModelDecode DeleteRangeRequest.wp_PbModelDecode
    Compare.wp_PbModelDecode

theorem RequestOp.wp_PbModelMergeFrom : RequestOp.PbModelMergeFrom.spec (GF := GF) (hG := hG) :=
  RequestOp.PbModelMergeFrom.wp_proof RangeRequest.PbModelMergeFrom.wp_proof PutRequest.PbModelMergeFrom.wp_proof
    DeleteRangeRequest.PbModelMergeFrom.wp_proof Compare.PbModelMergeFrom.wp_proof

theorem TxnRequest.wp_PbModelMergeFrom : TxnRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG) :=
  TxnRequest.PbModelMergeFrom.wp_proof RangeRequest.PbModelMergeFrom.wp_proof PutRequest.PbModelMergeFrom.wp_proof
    DeleteRangeRequest.PbModelMergeFrom.wp_proof Compare.PbModelMergeFrom.wp_proof

theorem RequestOp.wp_PbModelUnmarshal : RequestOp.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  RequestOp.PbModelUnmarshal.wp_proof RequestOp.wp_PbModelDecode

theorem TxnRequest.wp_PbModelUnmarshal : TxnRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  TxnRequest.PbModelUnmarshal.wp_proof TxnRequest.wp_PbModelDecode

theorem RequestOp.wp_PbModelClone : RequestOp.PbModelClone.spec (GF := GF) (hG := hG) :=
  RequestOp.PbModelClone.wp_proof RequestOp.wp_PbModelMergeFrom

theorem TxnRequest.wp_PbModelClone : TxnRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  TxnRequest.PbModelClone.wp_proof TxnRequest.wp_PbModelMergeFrom

/-- **`etcdserverpb.RequestOp`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbReqOpC_codecOk_linked : PbCodecOk (pbReqOpC (GF := GF)) :=
  pbReqOpC_codecOk RequestOp.wp_PbModelSize RequestOp.wp_PbModelAppend RequestOp.PbModelIsInit.wp_proof
    RequestOp.PbModelIsNil.wp_proof RequestOp.wp_PbModelUnmarshal RequestOp.wp_PbModelClone

/-- **`etcdserverpb.RequestOp`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbReqOpC_ownedOk_linked : PbOwnedOk (pbReqOpC (GF := GF)) pbReqOpO :=
  pbReqOpC_ownedOk RequestOp.wp_PbModelSizeOwned RequestOp.wp_PbModelAppend RequestOp.PbModelIsInit.wp_proof
    RequestOp.PbModelIsNil.wp_proof RequestOp.wp_PbModelUnmarshal RequestOp.PbModelReset.wp_proof

/-- **`etcdserverpb.TxnRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbTxnReqC_codecOk_linked : PbCodecOk (pbTxnReqC (GF := GF)) :=
  pbTxnReqC_codecOk TxnRequest.wp_PbModelSize TxnRequest.wp_PbModelAppend TxnRequest.PbModelIsInit.wp_proof
    TxnRequest.PbModelIsNil.wp_proof TxnRequest.wp_PbModelUnmarshal TxnRequest.wp_PbModelClone

/-- **`etcdserverpb.TxnRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbTxnReqC_ownedOk_linked : PbOwnedOk (pbTxnReqC (GF := GF)) pbTxnReqO :=
  pbTxnReqC_ownedOk TxnRequest.wp_PbModelSizeOwned TxnRequest.wp_PbModelAppend TxnRequest.PbModelIsInit.wp_proof
    TxnRequest.PbModelIsNil.wp_proof TxnRequest.wp_PbModelUnmarshal TxnRequest.PbModelReset.wp_proof

/-- **`etcdserverpb.TxnRequest`'s generated marshal writes the content's encoding at every size** (`PbExactSeqOk`),
over its linked proofs. -/
theorem pbTxnReqC_exactSeqOk_linked : PbExactSeqOk (pbTxnReqC (GF := GF)) pbTxnReqO (fun _ => True) :=
  pbTxnReqC_exactSeqOk TxnRequest.wp_PbModelSize TxnRequest.wp_PbModelSizeOwned TxnRequest.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbReqOpC_codecOk_linked
#print axioms pbReqOpC_ownedOk_linked
#print axioms pbTxnReqC_codecOk_linked
#print axioms pbTxnReqC_ownedOk_linked
#print axioms pbTxnReqC_exactSeqOk_linked

end EtcdGrove
end Perennial
