/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.ResponseOp` and `etcdserverpb.TxnResponse`, closed** (#37 S4.3
batch E, 2026-12-03): `pbRespOpC_codecOk`/`pbRespOpC_ownedOk` (`PbResponseOpCodecOk.lean`) and
`pbTxnRespC_codecOk`/`pbTxnRespC_ownedOk` (`PbTxnResponseCodecOk.lean`) applied to the proofs of both types'
generated methods (the four recursive groups, `etc/recursive-groups.txt`, each module declaring its members'
`wp_proof`s) and of their sub-messages' (`RangeResponse`, `PutResponse`, `DeleteRangeResponse`, `ResponseHeader`, linked
in their `Pb<T>CodecOkLinked.lean`, or their own proofs applied here), over `models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and
`sync/atomic` (Perennial's `Link`). None rests on an axiom of this repository (`#print axioms`: Lean's only).
A linking module; nothing imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbResponseOpCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelReset
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelReset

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
theorem ResponseOp.wp_PbModelSize : ResponseOp.PbModelSize.spec (GF := GF) (hG := hG) :=
  ResponseOp.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 RangeResponse.wp_PbModelSize PutResponse.wp_PbModelSize
    DeleteRangeResponse.wp_PbModelSize EncodeBool.wp ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem TxnResponse.wp_PbModelSize : TxnResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  TxnResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 RangeResponse.wp_PbModelSize PutResponse.wp_PbModelSize
    DeleteRangeResponse.wp_PbModelSize EncodeBool.wp ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem ResponseOp.wp_PbModelSizeOwned : ResponseOp.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  ResponseOp.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 RangeResponse.wp_PbModelSize PutResponse.wp_PbModelSize
    DeleteRangeResponse.wp_PbModelSize TxnResponse.wp_PbModelSize

open models_lab.pbcodec in
theorem TxnResponse.wp_PbModelSizeOwned : TxnResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  TxnResponse.PbModelSize.wp_proofOwned SizeVarint.wp EncodeBool.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize ResponseOp.wp_PbModelSize

open models_lab.pbcodec in
theorem ResponseOp.wp_PbModelAppend : ResponseOp.PbModelAppend.spec (GF := GF) (hG := hG) :=
  ResponseOp.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp EncodeBool.wp RangeResponse.wp_PbModelSize
    PutResponse.wp_PbModelSize DeleteRangeResponse.wp_PbModelSize ResponseHeader.wp_PbModelSize
    ResponseOp.wp_PbModelSize TxnResponse.wp_PbModelSize RangeResponse.wp_PbModelAppend PutResponse.wp_PbModelAppend
    DeleteRangeResponse.wp_PbModelAppend ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem TxnResponse.wp_PbModelAppend : TxnResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  TxnResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp EncodeBool.wp RangeResponse.wp_PbModelSize
    PutResponse.wp_PbModelSize DeleteRangeResponse.wp_PbModelSize ResponseHeader.wp_PbModelSize
    ResponseOp.wp_PbModelSize TxnResponse.wp_PbModelSize RangeResponse.wp_PbModelAppend PutResponse.wp_PbModelAppend
    DeleteRangeResponse.wp_PbModelAppend ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem TxnResponse.wp_PbModelAppendExact : TxnResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  TxnResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp EncodeBool.wp RangeResponse.wp_PbModelSize
    PutResponse.wp_PbModelSize DeleteRangeResponse.wp_PbModelSize ResponseHeader.wp_PbModelSize
    ResponseOp.wp_PbModelSize TxnResponse.wp_PbModelSize ResponseHeader.wp_PbModelAppend
    RangeResponse.wp_PbModelAppendExact PutResponse.wp_PbModelAppendExact DeleteRangeResponse.wp_PbModelAppendExact

open models_lab.pbcodec in
theorem ResponseOp.wp_PbModelDecode : ResponseOp.PbModelDecode.spec (GF := GF) (hG := hG) :=
  ResponseOp.PbModelDecode.wp_proof ConsumeFieldTag.wp ConsumeBytes.wp SkipField.wp AppendTag.wp
    (RangeResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (RangeResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ConsumeVarint.wp mvccpb.KeyValue.wp_PbModelDecode))
    (PutResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (PutResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode mvccpb.KeyValue.wp_PbModelDecode))
    (DeleteRangeResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (DeleteRangeResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ConsumeVarint.wp mvccpb.KeyValue.wp_PbModelDecode))
    ConsumeVarint.wp ResponseHeader.wp_PbModelDecode

open models_lab.pbcodec in
theorem TxnResponse.wp_PbModelDecode : TxnResponse.PbModelDecode.spec (GF := GF) (hG := hG) :=
  TxnResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp ConsumeBytes.wp SkipField.wp AppendTag.wp
    (RangeResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (RangeResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ConsumeVarint.wp mvccpb.KeyValue.wp_PbModelDecode))
    (PutResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (PutResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode mvccpb.KeyValue.wp_PbModelDecode))
    (DeleteRangeResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (DeleteRangeResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ConsumeVarint.wp mvccpb.KeyValue.wp_PbModelDecode))
    ConsumeVarint.wp ResponseHeader.wp_PbModelDecode

open models_lab.pbcodec in
theorem ResponseOp.wp_PbModelDecodeField : ResponseOp.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  ResponseOp.PbModelDecodeField.wp_proof ConsumeFieldTag.wp ConsumeBytes.wp SkipField.wp AppendTag.wp
    (RangeResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (RangeResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ConsumeVarint.wp mvccpb.KeyValue.wp_PbModelDecode))
    (PutResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (PutResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode mvccpb.KeyValue.wp_PbModelDecode))
    (DeleteRangeResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (DeleteRangeResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ConsumeVarint.wp mvccpb.KeyValue.wp_PbModelDecode))
    ConsumeVarint.wp ResponseHeader.wp_PbModelDecode

open models_lab.pbcodec in
theorem TxnResponse.wp_PbModelDecodeField : TxnResponse.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  TxnResponse.PbModelDecodeField.wp_proof ConsumeFieldTag.wp ConsumeBytes.wp SkipField.wp AppendTag.wp
    (RangeResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (RangeResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ConsumeVarint.wp mvccpb.KeyValue.wp_PbModelDecode))
    (PutResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (PutResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode mvccpb.KeyValue.wp_PbModelDecode))
    (DeleteRangeResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (DeleteRangeResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ConsumeVarint.wp mvccpb.KeyValue.wp_PbModelDecode))
    ConsumeVarint.wp ResponseHeader.wp_PbModelDecode

theorem ResponseOp.wp_PbModelMergeFrom : ResponseOp.PbModelMergeFrom.spec (GF := GF) (hG := hG) :=
  ResponseOp.PbModelMergeFrom.wp_proof
    (RangeResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof
      mvccpb.KeyValue.PbModelMergeFrom.wp_proof)
    (PutResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof
      mvccpb.KeyValue.PbModelMergeFrom.wp_proof)
    (DeleteRangeResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof
      mvccpb.KeyValue.PbModelMergeFrom.wp_proof)
    ResponseHeader.PbModelMergeFrom.wp_proof

theorem TxnResponse.wp_PbModelMergeFrom : TxnResponse.PbModelMergeFrom.spec (GF := GF) (hG := hG) :=
  TxnResponse.PbModelMergeFrom.wp_proof
    (RangeResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof
      mvccpb.KeyValue.PbModelMergeFrom.wp_proof)
    (PutResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof
      mvccpb.KeyValue.PbModelMergeFrom.wp_proof)
    (DeleteRangeResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof
      mvccpb.KeyValue.PbModelMergeFrom.wp_proof)
    ResponseHeader.PbModelMergeFrom.wp_proof

theorem ResponseOp.wp_PbModelUnmarshal : ResponseOp.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  ResponseOp.PbModelUnmarshal.wp_proof ResponseOp.wp_PbModelDecode

theorem TxnResponse.wp_PbModelUnmarshal : TxnResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  TxnResponse.PbModelUnmarshal.wp_proof TxnResponse.wp_PbModelDecode

theorem ResponseOp.wp_PbModelClone : ResponseOp.PbModelClone.spec (GF := GF) (hG := hG) :=
  ResponseOp.PbModelClone.wp_proof ResponseOp.wp_PbModelMergeFrom

theorem TxnResponse.wp_PbModelClone : TxnResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  TxnResponse.PbModelClone.wp_proof TxnResponse.wp_PbModelMergeFrom

/-- **`etcdserverpb.ResponseOp`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbRespOpC_codecOk_linked : PbCodecOk (pbRespOpC (GF := GF)) :=
  pbRespOpC_codecOk ResponseOp.wp_PbModelSize ResponseOp.wp_PbModelAppend ResponseOp.PbModelIsInit.wp_proof
    ResponseOp.PbModelIsNil.wp_proof ResponseOp.wp_PbModelUnmarshal ResponseOp.wp_PbModelClone

/-- **`etcdserverpb.ResponseOp`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbRespOpC_ownedOk_linked : PbOwnedOk (pbRespOpC (GF := GF)) pbRespOpO :=
  pbRespOpC_ownedOk ResponseOp.wp_PbModelSizeOwned ResponseOp.wp_PbModelAppend ResponseOp.PbModelIsInit.wp_proof
    ResponseOp.PbModelIsNil.wp_proof ResponseOp.wp_PbModelUnmarshal ResponseOp.PbModelReset.wp_proof

/-- **`etcdserverpb.TxnResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbTxnRespC_codecOk_linked : PbCodecOk (pbTxnRespC (GF := GF)) :=
  pbTxnRespC_codecOk TxnResponse.wp_PbModelSize TxnResponse.wp_PbModelAppend TxnResponse.PbModelIsInit.wp_proof
    TxnResponse.PbModelIsNil.wp_proof TxnResponse.wp_PbModelUnmarshal TxnResponse.wp_PbModelClone

/-- **`etcdserverpb.TxnResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbTxnRespC_ownedOk_linked : PbOwnedOk (pbTxnRespC (GF := GF)) pbTxnRespO :=
  pbTxnRespC_ownedOk TxnResponse.wp_PbModelSizeOwned TxnResponse.wp_PbModelAppend TxnResponse.PbModelIsInit.wp_proof
    TxnResponse.PbModelIsNil.wp_proof TxnResponse.wp_PbModelUnmarshal TxnResponse.PbModelReset.wp_proof

/-- **`etcdserverpb.TxnResponse`'s generated marshal writes the content's encoding at every size** (`PbExactSeqOk`),
over its linked proofs. -/
theorem pbTxnRespC_exactSeqOk_linked : PbExactSeqOk (pbTxnRespC (GF := GF)) pbTxnRespO (fun _ => True) :=
  pbTxnRespC_exactSeqOk TxnResponse.wp_PbModelSize TxnResponse.wp_PbModelSizeOwned TxnResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbRespOpC_codecOk_linked
#print axioms pbRespOpC_ownedOk_linked
#print axioms pbTxnRespC_codecOk_linked
#print axioms pbTxnRespC_ownedOk_linked
#print axioms pbTxnRespC_exactSeqOk_linked

end EtcdGrove
end Perennial
