/-
**`PbCodecOk` at QuePaxa's `client.ClientBatch`, closed** (#37 S5, 2026-12-03, pb37-h-cb):
`pbClientBatchC_codecOk` (`PbClientBatchCodecOk.lean`) applied to the proofs of `ClientBatch`'s and
`ClientBatch_SingleMessage`'s generated methods, over `models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`)
and `sync/atomic` (Perennial's `Link`). It rests on no axiom of this repository (`#print axioms`: Lean's only).
A linking module; nothing imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import QuePaxa.Proof.raxos.proto.client.PbClientBatchCodecOk
public import QuePaxa.Proof.raxos.proto.client.ClientBatch_SingleMessage__PbModelSize
public import QuePaxa.Proof.raxos.proto.client.ClientBatch_SingleMessage__PbModelAppend
public import QuePaxa.Proof.raxos.proto.client.ClientBatch_SingleMessage__PbModelDecodeField
public import QuePaxa.Proof.raxos.proto.client.ClientBatch_SingleMessage__PbModelDecode
public import QuePaxa.Proof.raxos.proto.client.ClientBatch_SingleMessage__PbModelMergeFrom
public import QuePaxa.Proof.raxos.proto.client.ClientBatch__PbModelSize
public import QuePaxa.Proof.raxos.proto.client.ClientBatch__PbModelAppend
public import QuePaxa.Proof.raxos.proto.client.ClientBatch__PbModelIsInit
public import QuePaxa.Proof.raxos.proto.client.ClientBatch__PbModelIsNil
public import QuePaxa.Proof.raxos.proto.client.ClientBatch__PbModelDecodeField
public import QuePaxa.Proof.raxos.proto.client.ClientBatch__PbModelDecode
public import QuePaxa.Proof.raxos.proto.client.ClientBatch__PbModelUnmarshal
public import QuePaxa.Proof.raxos.proto.client.ClientBatch__PbModelMergeFrom
public import QuePaxa.Proof.raxos.proto.client.ClientBatch__PbModelClone

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Perennial.raxos.msg Perennial.EtcdGrove

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.proto.client.Assumptions]
variable [models_lab.pbcodec.Assumptions]

open models_lab.pbcodec in
theorem raxos.proto.client.ClientBatch_SingleMessage.wp_PbModelSize :
    raxos.proto.client.ClientBatch_SingleMessage.PbModelSize.spec (GF := GF) (hG := hG) :=
  raxos.proto.client.ClientBatch_SingleMessage.PbModelSize.wp_proof SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

open models_lab.pbcodec in
theorem raxos.proto.client.ClientBatch_SingleMessage.wp_PbModelAppend :
    raxos.proto.client.ClientBatch_SingleMessage.PbModelAppend.spec (GF := GF) (hG := hG) :=
  raxos.proto.client.ClientBatch_SingleMessage.PbModelAppend.wp_proof AppendTag.wp AppendString.wp
    ValidString.wp

open models_lab.pbcodec in
theorem raxos.proto.client.ClientBatch_SingleMessage.wp_PbModelDecode :
    raxos.proto.client.ClientBatch_SingleMessage.PbModelDecode.spec (GF := GF) (hG := hG) :=
  raxos.proto.client.ClientBatch_SingleMessage.PbModelDecode.wp_proof ConsumeFieldTag.wp
    (raxos.proto.client.ClientBatch_SingleMessage.PbModelDecodeField.wp_proof ConsumeBytes.wp ValidUTF8.wp
      SkipField.wp AppendTag.wp)

open models_lab.pbcodec in
theorem raxos.proto.client.ClientBatch.wp_PbModelSize :
    raxos.proto.client.ClientBatch.PbModelSize.spec (GF := GF) (hG := hG) :=
  raxos.proto.client.ClientBatch.PbModelSize.wp_proof SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32
    raxos.proto.client.ClientBatch_SingleMessage.wp_PbModelSize

open models_lab.pbcodec in
theorem raxos.proto.client.ClientBatch.wp_PbModelAppend :
    raxos.proto.client.ClientBatch.PbModelAppend.spec (GF := GF) (hG := hG) :=
  raxos.proto.client.ClientBatch.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp AppendString.wp
    ValidString.wp raxos.proto.client.ClientBatch_SingleMessage.wp_PbModelSize
    raxos.proto.client.ClientBatch_SingleMessage.wp_PbModelAppend

open models_lab.pbcodec in
theorem raxos.proto.client.ClientBatch.wp_PbModelUnmarshal :
    raxos.proto.client.ClientBatch.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  raxos.proto.client.ClientBatch.PbModelUnmarshal.wp_proof
    (raxos.proto.client.ClientBatch.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (raxos.proto.client.ClientBatch.PbModelDecodeField.wp_proof ConsumeVarint.wp ConsumeBytes.wp ValidUTF8.wp
        SkipField.wp AppendTag.wp raxos.proto.client.ClientBatch_SingleMessage.wp_PbModelDecode))

theorem raxos.proto.client.ClientBatch.wp_PbModelClone :
    raxos.proto.client.ClientBatch.PbModelClone.spec (GF := GF) (hG := hG) :=
  raxos.proto.client.ClientBatch.PbModelClone.wp_proof
    (raxos.proto.client.ClientBatch.PbModelMergeFrom.wp_proof
      raxos.proto.client.ClientBatch_SingleMessage.PbModelMergeFrom.wp_proof)

/-- **`client.ClientBatch`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbClientBatchC_codecOk_linked : PbCodecOk (pbClientBatchC (GF := GF)) :=
  pbClientBatchC_codecOk raxos.proto.client.ClientBatch.wp_PbModelSize
    raxos.proto.client.ClientBatch.wp_PbModelAppend raxos.proto.client.ClientBatch.PbModelIsInit.wp_proof
    raxos.proto.client.ClientBatch.PbModelIsNil.wp_proof raxos.proto.client.ClientBatch.wp_PbModelUnmarshal
    raxos.proto.client.ClientBatch.wp_PbModelClone

end linked

-- the axioms of the check: Lean's only
#print axioms pbClientBatchC_codecOk_linked

end Perennial
