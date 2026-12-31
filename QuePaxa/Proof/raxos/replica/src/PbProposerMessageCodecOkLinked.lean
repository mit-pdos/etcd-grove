/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.ProposerMessage`, closed** (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx5):
`pbQpPmC_codecOk` and `pbQpPmC_ownedOk` (`PbProposerMessageCodecOk.lean`) applied to the proofs of `ProposerMessage`'s
generated methods, of its `Proposal`'s (`raxos.replica.src.ProposerMessage_Proposal`, linked in
`PbProposerMessage_ProposalCodecOkLinked.lean`) and of its `DecidedSlot`s' (linked in
`PbProposerMessage_DecidedSlotCodecOkLinked.lean`), over `models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`)
and `sync/atomic` (Perennial's `Link`). Neither rests on an axiom of this repository (`#print axioms`: Lean's only).
The last of the QuePaxa `Consensus` messages (#37 stage S4 at QuePaxa). A linking module; nothing imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessageCodecOk
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_ProposalCodecOkLinked
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_DecidedSlotCodecOkLinked
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage__PbModelSize
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage__PbModelAppend
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage__PbModelIsInit
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage__PbModelIsNil
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage__PbModelDecodeField
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage__PbModelDecode
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage__PbModelUnmarshal
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage__PbModelMergeFrom
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage__PbModelClone
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage__PbModelReset
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessageMarshalFailOk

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
theorem QpxProposerMessage.wp_PbModelSize : QpxProposerMessage.PbModelSize.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 QpxProposerMessage_Proposal.wp_PbModelSize
    QpxProposerMessage_DecidedSlot.wp_PbModelSize

open models_lab.pbcodec in
theorem QpxProposerMessage.wp_PbModelSizeOwned : QpxProposerMessage.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  QpxProposerMessage.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 QpxProposerMessage_Proposal.wp_PbModelSize
    QpxProposerMessage_DecidedSlot.wp_PbModelSize

open models_lab.pbcodec in
theorem QpxProposerMessage.wp_PbModelAppend : QpxProposerMessage.PbModelAppend.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp
    QpxProposerMessage_Proposal.wp_PbModelSize QpxProposerMessage_Proposal.wp_PbModelAppend
    QpxProposerMessage_DecidedSlot.wp_PbModelSize QpxProposerMessage_DecidedSlot.wp_PbModelAppend

open models_lab.pbcodec in
theorem QpxProposerMessage.wp_PbModelDecode : QpxProposerMessage.PbModelDecode.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage.PbModelDecode.wp_proof ConsumeFieldTag.wp
    (QpxProposerMessage.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
      ConsumeVarint.wp QpxProposerMessage_Proposal.wp_PbModelDecode QpxProposerMessage_DecidedSlot.wp_PbModelDecode)

theorem QpxProposerMessage.wp_PbModelUnmarshal : QpxProposerMessage.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage.PbModelUnmarshal.wp_proof QpxProposerMessage.wp_PbModelDecode

theorem QpxProposerMessage.wp_PbModelMergeFrom : QpxProposerMessage.PbModelMergeFrom.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage.PbModelMergeFrom.wp_proof QpxProposerMessage_Proposal.wp_PbModelMergeFrom
    QpxProposerMessage_DecidedSlot.PbModelMergeFrom.wp_proof

theorem QpxProposerMessage.wp_PbModelClone : QpxProposerMessage.PbModelClone.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage.PbModelClone.wp_proof QpxProposerMessage.wp_PbModelMergeFrom

/-- **`raxos.replica.src.ProposerMessage`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbQpPmC_codecOk_linked : PbCodecOk (pbQpPmC (GF := GF)) :=
  pbQpPmC_codecOk QpxProposerMessage.wp_PbModelSize QpxProposerMessage.wp_PbModelAppend
    QpxProposerMessage.PbModelIsInit.wp_proof QpxProposerMessage.PbModelIsNil.wp_proof
    QpxProposerMessage.wp_PbModelUnmarshal QpxProposerMessage.wp_PbModelClone

/-- **`raxos.replica.src.ProposerMessage`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbQpPmC_ownedOk_linked : PbOwnedOk (pbQpPmC (GF := GF)) pbQpPmO :=
  pbQpPmC_ownedOk QpxProposerMessage.wp_PbModelSizeOwned QpxProposerMessage.wp_PbModelAppend
    QpxProposerMessage.PbModelIsInit.wp_proof QpxProposerMessage.PbModelIsNil.wp_proof
    QpxProposerMessage.wp_PbModelUnmarshal QpxProposerMessage.PbModelReset.wp_proof

open models_lab.pbcodec in
theorem QpxProposerMessage.wp_PbModelAppendFail : QpxProposerMessage.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  QpxProposerMessage.PbModelAppend.wp_proofFail AppendTag.wp AppendVarint.wp
    QpxProposerMessage_Proposal.wp_PbModelSize QpxProposerMessage_Proposal.wp_PbModelAppend QpxProposerMessage_Proposal.wp_PbModelAppendFail
    QpxProposerMessage_DecidedSlot.wp_PbModelSize QpxProposerMessage_DecidedSlot.wp_PbModelAppend QpxProposerMessage_DecidedSlot.wp_PbModelAppendFail

/-- **`raxos.replica.src.ProposerMessage`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`), over its methods' linked proofs. -/
theorem pbQpPmC_marshalFailOk_linked : PbMarshalFailOk (pbQpPmC (GF := GF)) pbQpPmO :=
  pbQpPmC_marshalFailOk QpxProposerMessage.wp_PbModelSize QpxProposerMessage.wp_PbModelAppendFail
    QpxProposerMessage.PbModelIsInit.wp_proof

open models_lab.pbcodec in
theorem QpxProposerMessage.wp_PbModelAppendExact : QpxProposerMessage.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  QpxProposerMessage.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp
    QpxProposerMessage_Proposal.wp_PbModelSize QpxProposerMessage_Proposal.wp_PbModelAppendExact
    QpxProposerMessage_DecidedSlot.wp_PbModelSize QpxProposerMessage_DecidedSlot.wp_PbModelAppend
    QpxProposerMessage_DecidedSlot.wp_PbModelAppendFail

/-- **`raxos.replica.src.ProposerMessage`'s generated marshal writes the content's encoding at every size**
(`PbExactSeqOk`), over its methods' linked proofs. -/
theorem pbQpPmC_exactSeqOk_linked : PbExactSeqOk (pbQpPmC (GF := GF)) pbQpPmO (fun _ => True) :=
  pbQpPmC_exactSeqOk QpxProposerMessage.wp_PbModelSize QpxProposerMessage.wp_PbModelSizeOwned
    QpxProposerMessage.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbQpPmC_codecOk_linked
#print axioms pbQpPmC_ownedOk_linked
#print axioms pbQpPmC_marshalFailOk_linked
#print axioms pbQpPmC_exactSeqOk_linked

end EtcdGrove
end Perennial
