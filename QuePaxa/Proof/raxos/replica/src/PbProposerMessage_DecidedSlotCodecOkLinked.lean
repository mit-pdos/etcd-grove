/-
**`PbCodecOk` and `PbOwnedOk` at `raxos.replica.src.ProposerMessage_DecidedSlot`, closed** (#37 S4 QuePaxa, 2026-12-04, Decisions_DecidedSlot's files renamed):
`pbQpPmSlotC_codecOk` and `pbQpPmSlotC_ownedOk` (`PbProposerMessage_DecidedSlotCodecOk.lean`) applied to the proofs of
`ProposerMessage_DecidedSlot`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`ProposerMessage_DecidedSlot`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_DecidedSlotCodecOk
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_DecidedSlot__PbModelSize
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_DecidedSlot__PbModelAppend
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_DecidedSlot__PbModelIsInit
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_DecidedSlot__PbModelIsNil
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_DecidedSlot__PbModelDecodeField
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_DecidedSlot__PbModelDecode
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_DecidedSlot__PbModelUnmarshal
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_DecidedSlot__PbModelMergeFrom
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_DecidedSlot__PbModelClone
public import QuePaxa.Proof.raxos.replica.src.ProposerMessage_DecidedSlot__PbModelReset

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

theorem QpxProposerMessage_DecidedSlot.wp_PbModelSize : QpxProposerMessage_DecidedSlot.PbModelSize.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_DecidedSlot.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem QpxProposerMessage_DecidedSlot.wp_PbModelSizeOwned : QpxProposerMessage_DecidedSlot.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  QpxProposerMessage_DecidedSlot.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem QpxProposerMessage_DecidedSlot.wp_PbModelAppend : QpxProposerMessage_DecidedSlot.PbModelAppend.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_DecidedSlot.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp models_lab.pbcodec.AppendVarint.wp

open models_lab.pbcodec in
theorem QpxProposerMessage_DecidedSlot.wp_PbModelAppendFail : QpxProposerMessage_DecidedSlot.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  QpxProposerMessage_DecidedSlot.PbModelAppend.wp_proofFail models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp models_lab.pbcodec.AppendVarint.wp

theorem QpxProposerMessage_DecidedSlot.wp_PbModelDecodeField : QpxProposerMessage_DecidedSlot.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_DecidedSlot.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp
    models_lab.pbcodec.ConsumeVarint.wp

theorem QpxProposerMessage_DecidedSlot.wp_PbModelDecode : QpxProposerMessage_DecidedSlot.PbModelDecode.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_DecidedSlot.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp QpxProposerMessage_DecidedSlot.wp_PbModelDecodeField

theorem QpxProposerMessage_DecidedSlot.wp_PbModelUnmarshal : QpxProposerMessage_DecidedSlot.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_DecidedSlot.PbModelUnmarshal.wp_proof QpxProposerMessage_DecidedSlot.wp_PbModelDecode

theorem QpxProposerMessage_DecidedSlot.wp_PbModelClone : QpxProposerMessage_DecidedSlot.PbModelClone.spec (GF := GF) (hG := hG) :=
  QpxProposerMessage_DecidedSlot.PbModelClone.wp_proof QpxProposerMessage_DecidedSlot.PbModelMergeFrom.wp_proof

/-- **`raxos.replica.src.ProposerMessage_DecidedSlot`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbQpPmSlotC_codecOk_linked : PbCodecOk (pbQpPmSlotC (GF := GF)) :=
  pbQpPmSlotC_codecOk QpxProposerMessage_DecidedSlot.wp_PbModelSize QpxProposerMessage_DecidedSlot.wp_PbModelAppend
    QpxProposerMessage_DecidedSlot.PbModelIsInit.wp_proof QpxProposerMessage_DecidedSlot.PbModelIsNil.wp_proof QpxProposerMessage_DecidedSlot.wp_PbModelUnmarshal
    QpxProposerMessage_DecidedSlot.wp_PbModelClone

/-- **`raxos.replica.src.ProposerMessage_DecidedSlot`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbQpPmSlotC_ownedOk_linked : PbOwnedOk (pbQpPmSlotC (GF := GF)) pbQpPmSlotO :=
  pbQpPmSlotC_ownedOk QpxProposerMessage_DecidedSlot.wp_PbModelSizeOwned QpxProposerMessage_DecidedSlot.wp_PbModelAppend
    QpxProposerMessage_DecidedSlot.PbModelIsInit.wp_proof QpxProposerMessage_DecidedSlot.PbModelIsNil.wp_proof QpxProposerMessage_DecidedSlot.wp_PbModelUnmarshal
    QpxProposerMessage_DecidedSlot.PbModelReset.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbQpPmSlotC_codecOk_linked
#print axioms pbQpPmSlotC_ownedOk_linked

end EtcdGrove
end Perennial
