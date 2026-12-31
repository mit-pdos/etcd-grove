/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.ProposerMessage_Proposal`, closed** (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx4, `DecideResponse`'s files with `RecorderResponse.Proposal`'s scalars and strings before the elements, 2026-12-03):
`pbQpPmPropC_codecOk` and `pbQpPmPropC_ownedOk` (`PbProposerMessage_ProposalCodecOk.lean`) applied to the proofs of
`ProposerMessage_Proposal`'s generated methods and of its elements' (`ProposerMessage_ClientBatch`, in
`PbProposerMessage_ClientBatchCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_ProposalCodecOk
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_ClientBatchCodecOkLinked
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_Proposal__PbModelSize
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_Proposal__PbModelAppend
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_Proposal__PbModelIsInit
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_Proposal__PbModelIsNil
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_Proposal__PbModelDecodeField
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_Proposal__PbModelDecode
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_Proposal__PbModelUnmarshal
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_Proposal__PbModelMergeFrom
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_Proposal__PbModelClone
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_Proposal__PbModelReset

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
theorem QpxProposerMessage_Proposal.wp_PbModelSize : QpxProposerMessage_Proposal.PbModelSize.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_Proposal.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32
    QpxProposerMessage_ClientBatch.wp_PbModelSize

open models_lab.pbcodec in
theorem QpxProposerMessage_Proposal.wp_PbModelSizeOwned : QpxProposerMessage_Proposal.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  QpxProposerMessage_Proposal.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32
    QpxProposerMessage_ClientBatch.wp_PbModelSize

open models_lab.pbcodec in
theorem QpxProposerMessage_Proposal.wp_PbModelAppend : QpxProposerMessage_Proposal.PbModelAppend.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_Proposal.PbModelAppend.wp_proof AppendTag.wp AppendString.wp ValidString.wp AppendVarint.wp
    QpxProposerMessage_ClientBatch.wp_PbModelSize QpxProposerMessage_ClientBatch.wp_PbModelAppend

open models_lab.pbcodec in
theorem QpxProposerMessage_Proposal.wp_PbModelAppendFail : QpxProposerMessage_Proposal.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  QpxProposerMessage_Proposal.PbModelAppend.wp_proofFail AppendTag.wp AppendString.wp ValidString.wp AppendVarint.wp
    QpxProposerMessage_ClientBatch.wp_PbModelSize QpxProposerMessage_ClientBatch.wp_PbModelAppend QpxProposerMessage_ClientBatch.wp_PbModelAppendFail

open models_lab.pbcodec in
theorem QpxProposerMessage_Proposal.wp_PbModelAppendExact :
    QpxProposerMessage_Proposal.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  QpxProposerMessage_Proposal.PbModelAppend.wp_proofExact AppendTag.wp AppendString.wp ValidString.wp AppendVarint.wp
    QpxProposerMessage_ClientBatch.wp_PbModelSize QpxProposerMessage_ClientBatch.wp_PbModelAppendExact

open models_lab.pbcodec in
theorem QpxProposerMessage_Proposal.wp_PbModelDecodeField :
    QpxProposerMessage_Proposal.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_Proposal.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp ValidUTF8.wp
    ConsumeVarint.wp QpxProposerMessage_ClientBatch.wp_PbModelDecode

open models_lab.pbcodec in
theorem QpxProposerMessage_Proposal.wp_PbModelDecode : QpxProposerMessage_Proposal.PbModelDecode.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_Proposal.PbModelDecode.wp_proof ConsumeFieldTag.wp QpxProposerMessage_Proposal.wp_PbModelDecodeField

theorem QpxProposerMessage_Proposal.wp_PbModelUnmarshal : QpxProposerMessage_Proposal.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_Proposal.PbModelUnmarshal.wp_proof QpxProposerMessage_Proposal.wp_PbModelDecode

theorem QpxProposerMessage_Proposal.wp_PbModelMergeFrom :
    QpxProposerMessage_Proposal.PbModelMergeFrom.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_Proposal.PbModelMergeFrom.wp_proof QpxProposerMessage_ClientBatch.wp_PbModelMergeFrom

theorem QpxProposerMessage_Proposal.wp_PbModelClone : QpxProposerMessage_Proposal.PbModelClone.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_Proposal.PbModelClone.wp_proof QpxProposerMessage_Proposal.wp_PbModelMergeFrom

/-- **`raxos.replica.src.ProposerMessage_Proposal`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbQpPmPropC_codecOk_linked : PbCodecOk (pbQpPmPropC (GF := GF)) :=
  pbQpPmPropC_codecOk QpxProposerMessage_Proposal.wp_PbModelSize QpxProposerMessage_Proposal.wp_PbModelAppend
    QpxProposerMessage_Proposal.PbModelIsInit.wp_proof QpxProposerMessage_Proposal.PbModelIsNil.wp_proof QpxProposerMessage_Proposal.wp_PbModelUnmarshal
    QpxProposerMessage_Proposal.wp_PbModelClone

/-- **`raxos.replica.src.ProposerMessage_Proposal`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbQpPmPropC_ownedOk_linked : PbOwnedOk (pbQpPmPropC (GF := GF)) pbQpPmPropO :=
  pbQpPmPropC_ownedOk QpxProposerMessage_Proposal.wp_PbModelSizeOwned QpxProposerMessage_Proposal.wp_PbModelAppend
    QpxProposerMessage_Proposal.PbModelIsInit.wp_proof QpxProposerMessage_Proposal.PbModelIsNil.wp_proof QpxProposerMessage_Proposal.wp_PbModelUnmarshal
    QpxProposerMessage_Proposal.PbModelReset.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbQpPmPropC_codecOk_linked
#print axioms pbQpPmPropC_ownedOk_linked

end EtcdGrove
end Perennial
