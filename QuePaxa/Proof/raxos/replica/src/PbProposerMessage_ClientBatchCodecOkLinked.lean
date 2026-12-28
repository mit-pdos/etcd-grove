/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.ProposerMessage_ClientBatch`, closed** (#37 S4 QuePaxa, 2026-12-04, Decisions' files renamed (from etcdserverpb.LeaseLeasesResponse's), by the S4.1 recipe, 2026-12-03):
`pbQpPmBatchC_codecOk` and `pbQpPmBatchC_ownedOk` (`PbProposerMessage_ClientBatchCodecOk.lean`) applied to the proofs of
`ProposerMessage_ClientBatch`'s generated methods and of its elements' (`ProposerMessage_ClientBatch_SingleMessage`, in
`PbProposerMessage_ClientBatch_SingleMessageCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_ClientBatchCodecOk
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_ClientBatch_SingleMessageCodecOkLinked
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_ClientBatch__PbModelSize
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_ClientBatch__PbModelAppend
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_ClientBatch__PbModelIsInit
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_ClientBatch__PbModelIsNil
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_ClientBatch__PbModelDecodeField
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_ClientBatch__PbModelDecode
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_ClientBatch__PbModelUnmarshal
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_ClientBatch__PbModelMergeFrom
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_ClientBatch__PbModelClone
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_ClientBatch__PbModelReset

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI EtcdPb QpxPb

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.replica.src.Assumptions]
variable [models_lab.pbcodec.Assumptions]

open models_lab.pbcodec in
theorem QpxProposerMessage_ClientBatch.wp_PbModelSize : QpxProposerMessage_ClientBatch.PbModelSize.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_ClientBatch.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32
    QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelSize

open models_lab.pbcodec in
theorem QpxProposerMessage_ClientBatch.wp_PbModelSizeOwned : QpxProposerMessage_ClientBatch.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  QpxProposerMessage_ClientBatch.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32
    QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelSize

open models_lab.pbcodec in
theorem QpxProposerMessage_ClientBatch.wp_PbModelAppend : QpxProposerMessage_ClientBatch.PbModelAppend.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_ClientBatch.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp
    QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelSize QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelAppend
    AppendString.wp ValidString.wp

open models_lab.pbcodec in
theorem QpxProposerMessage_ClientBatch.wp_PbModelAppendFail : QpxProposerMessage_ClientBatch.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  QpxProposerMessage_ClientBatch.PbModelAppend.wp_proofFail AppendTag.wp AppendVarint.wp
    QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelSize QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelAppend QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelAppendFail
    AppendString.wp ValidString.wp

open models_lab.pbcodec in
theorem QpxProposerMessage_ClientBatch.wp_PbModelAppendExact : QpxProposerMessage_ClientBatch.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  QpxProposerMessage_ClientBatch.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp
    QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelSize QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelAppend QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelAppendFail
    AppendString.wp ValidString.wp

open models_lab.pbcodec in
theorem QpxProposerMessage_ClientBatch.wp_PbModelDecode : QpxProposerMessage_ClientBatch.PbModelDecode.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_ClientBatch.PbModelDecode.wp_proof ConsumeFieldTag.wp
    (QpxProposerMessage_ClientBatch.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
      QpxProposerMessage_ClientBatch_SingleMessage.wp_PbModelDecode ConsumeVarint.wp ValidUTF8.wp)

theorem QpxProposerMessage_ClientBatch.wp_PbModelUnmarshal : QpxProposerMessage_ClientBatch.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_ClientBatch.PbModelUnmarshal.wp_proof QpxProposerMessage_ClientBatch.wp_PbModelDecode

theorem QpxProposerMessage_ClientBatch.wp_PbModelMergeFrom : QpxProposerMessage_ClientBatch.PbModelMergeFrom.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_ClientBatch.PbModelMergeFrom.wp_proof QpxProposerMessage_ClientBatch_SingleMessage.PbModelMergeFrom.wp_proof

theorem QpxProposerMessage_ClientBatch.wp_PbModelClone : QpxProposerMessage_ClientBatch.PbModelClone.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_ClientBatch.PbModelClone.wp_proof QpxProposerMessage_ClientBatch.wp_PbModelMergeFrom

/-- **`raxos.replica.src.ProposerMessage_ClientBatch`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbQpPmBatchC_codecOk_linked : PbCodecOk (pbQpPmBatchC (GF := GF)) :=
  pbQpPmBatchC_codecOk QpxProposerMessage_ClientBatch.wp_PbModelSize QpxProposerMessage_ClientBatch.wp_PbModelAppend
    QpxProposerMessage_ClientBatch.PbModelIsInit.wp_proof QpxProposerMessage_ClientBatch.PbModelIsNil.wp_proof QpxProposerMessage_ClientBatch.wp_PbModelUnmarshal
    QpxProposerMessage_ClientBatch.wp_PbModelClone

/-- **`raxos.replica.src.ProposerMessage_ClientBatch`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbQpPmBatchC_ownedOk_linked : PbOwnedOk (pbQpPmBatchC (GF := GF)) pbQpPmBatchO :=
  pbQpPmBatchC_ownedOk QpxProposerMessage_ClientBatch.wp_PbModelSizeOwned QpxProposerMessage_ClientBatch.wp_PbModelAppend
    QpxProposerMessage_ClientBatch.PbModelIsInit.wp_proof QpxProposerMessage_ClientBatch.PbModelIsNil.wp_proof QpxProposerMessage_ClientBatch.wp_PbModelUnmarshal
    QpxProposerMessage_ClientBatch.PbModelReset.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbQpPmBatchC_codecOk_linked
#print axioms pbQpPmBatchC_ownedOk_linked

end EtcdGrove
end Perennial
