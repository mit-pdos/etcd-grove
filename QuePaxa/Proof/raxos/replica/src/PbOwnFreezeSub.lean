/-
**The freeze laws of QuePaxa's owned sub-messages** (#37 for grpc's #81 K-a S6, 7424210101 and 7424970976;
2026-12-04, pb37-h-intro; as `PbOwnFreeze.lean`'s for the top-level messages): `RecorderResponse_Proposal`,
`DecideResponse_ClientBatch` and its `SingleMessage`, `ProposerMessage_Proposal`, `ProposerMessage_ClientBatch` and its
`SingleMessage`, `ProposerMessage_DecidedSlot`, `Decisions_DecidedSlot`:
`<t>OwnC_freeze : O.ownC l c ⊢ |={E}=> I.data.roC l c`, any mask, no premise, over the instances' exported predicates
only. A producer builds each from a struct literal (`<t>OwnC_intro`, in the type's own file), freezes it here, and
hands the `roC` to its parent's intro law (`qpRrOwnC_intro`, `qpDecRespOwnC_intro`, `qpPmOwnC_intro`,
`qpDecsOwnC_intro`, and the batches' and proposal's own), whose owned form holds its children frozen (`roC`). In a
module of its own, so that the instances' importers are not rebuilt.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMsgAllocFrac
public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponse
public import QuePaxa.Proof.raxos.replica.src.PbDecideResponse
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage
public import QuePaxa.Proof.raxos.replica.src.PbDecisions

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

namespace QpxPb
open EtcdPb QpxPb

section freeze
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- **An owned `RecorderResponse_Proposal` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem qpRrPropOwnC_freeze (l : Loc) (c : QpRrPropC) (E : CoPset) :
    (pbQpRrPropO (GF := GF)).ownC l c ⊢ |={E}=> (pbQpRrPropC (GF := GF)).data.roC l c := by
  show qpRrPropOwnC l c ⊢ |={E}=> qpRrPropRoC l c
  unfold qpRrPropOwnC qpRrPropOwnAt qpRrPropOwnV qpRrPropRoC qpRrPropCells qpRrPropFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%dHi, Hi⟩, ⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc', us, pr, pi, ti, s1⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, hu0⟩ := Hv
  subst h1 h2 h3
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Priority with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ProposerId with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ThreadId with #F3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Ids with #F4
  imod ownSlice_persist _ _ _ $$ Hi with #Hi
  imod pbMsg_alloc_frac raxos.replica.src.RecorderResponse_Proposal l st _ us c.uf du E
    (by show ufWire (pbSchemaOf raxos.replica.src.RecorderResponse_Proposal.ty) c.uf
        rw [pbSchemaOf_qpRrProp]; exact ufWire_toNil hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists s1
    iframe F1 F2 F3 F4 Hi
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `DecideResponse_ClientBatch_SingleMessage` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem qpDrSingleOwnC_freeze (l : Loc) (c : QpDrSingleC) (E : CoPset) :
    (pbQpDrSingleO (GF := GF)).ownC l c ⊢ |={E}=> (pbQpDrSingleC (GF := GF)).data.roC l c := by
  show qpDrSingleOwnC l c ⊢ |={E}=> qpDrSingleRoC l c
  unfold qpDrSingleOwnC qpDrSingleOwnAt qpDrSingleOwnV qpDrSingleRoC qpDrSingleCells qpDrSingleFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc', us, ms⟩
  simp only at Hv
  obtain ⟨h1, hu0⟩ := Hv
  subst h1
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Message with #F1
  imod pbMsg_alloc_frac raxos.replica.src.DecideResponse_ClientBatch_SingleMessage l st _ us c.uf du E
    (by show ufWire (pbSchemaOf raxos.replica.src.DecideResponse_ClientBatch_SingleMessage.ty) c.uf
        rw [pbSchemaOf_qpDrSingle]; exact ufWire_toNil hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexact F1
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `DecideResponse_ClientBatch` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem qpDrBatchOwnC_freeze (l : Loc) (c : QpDrBatchC) (E : CoPset) :
    (pbQpDrBatchO (GF := GF)).ownC l c ⊢ |={E}=> (pbQpDrBatchC (GF := GF)).data.roC l c := by
  show qpDrBatchOwnC l c ⊢ |={E}=> qpDrBatchRoC l c
  unfold qpDrBatchOwnC qpDrBatchOwnP qpDrBatchRoC qpDrBatchSubs
  iintro ⟨%sc, %ss, %ps, %v, Hl, %Hv, ⟨%ds, Hps⟩, Hms, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc', us, se, ss', id⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, h4, hu0⟩ := Hv
  subst h1 h2 h3 h4
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Sender with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Messages with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Id with #F3
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imod pbMsg_alloc_frac raxos.replica.src.DecideResponse_ClientBatch l st _ us c.uf du E
    (by show ufWire (pbSchemaOf raxos.replica.src.DecideResponse_ClientBatch.ty) c.uf
        rw [pbSchemaOf_qpDrBatch]; exact ufWire_toNil hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hms]
  · iexists ss', ps
    iframe F1 F2 F3 Hps Hms
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `ProposerMessage_ClientBatch_SingleMessage` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem qpPmSingleOwnC_freeze (l : Loc) (c : QpPmSingleC) (E : CoPset) :
    (pbQpPmSingleO (GF := GF)).ownC l c ⊢ |={E}=> (pbQpPmSingleC (GF := GF)).data.roC l c := by
  show qpPmSingleOwnC l c ⊢ |={E}=> qpPmSingleRoC l c
  unfold qpPmSingleOwnC qpPmSingleOwnAt qpPmSingleOwnV qpPmSingleRoC qpPmSingleCells qpPmSingleFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc', us, ms⟩
  simp only at Hv
  obtain ⟨h1, hu0⟩ := Hv
  subst h1
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Message with #F1
  imod pbMsg_alloc_frac raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage l st _ us c.uf du E
    (by show ufWire (pbSchemaOf raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage.ty) c.uf
        rw [pbSchemaOf_qpPmSingle]; exact ufWire_toNil hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexact F1
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `ProposerMessage_ClientBatch` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem qpPmBatchOwnC_freeze (l : Loc) (c : QpPmBatchC) (E : CoPset) :
    (pbQpPmBatchO (GF := GF)).ownC l c ⊢ |={E}=> (pbQpPmBatchC (GF := GF)).data.roC l c := by
  show qpPmBatchOwnC l c ⊢ |={E}=> qpPmBatchRoC l c
  unfold qpPmBatchOwnC qpPmBatchOwnP qpPmBatchRoC qpPmBatchSubs
  iintro ⟨%sc, %ss, %ps, %v, Hl, %Hv, ⟨%ds, Hps⟩, Hms, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc', us, se, ss', id⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, h4, hu0⟩ := Hv
  subst h1 h2 h3 h4
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Sender with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Messages with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Id with #F3
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imod pbMsg_alloc_frac raxos.replica.src.ProposerMessage_ClientBatch l st _ us c.uf du E
    (by show ufWire (pbSchemaOf raxos.replica.src.ProposerMessage_ClientBatch.ty) c.uf
        rw [pbSchemaOf_qpPmBatch]; exact ufWire_toNil hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hms]
  · iexists ss', ps
    iframe F1 F2 F3 Hps Hms
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `ProposerMessage_DecidedSlot` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem qpPmSlotOwnC_freeze (l : Loc) (c : QpPmSlotC) (E : CoPset) :
    (pbQpPmSlotO (GF := GF)).ownC l c ⊢ |={E}=> (pbQpPmSlotC (GF := GF)).data.roC l c := by
  show qpPmSlotOwnC l c ⊢ |={E}=> qpPmSlotRoC l c
  unfold qpPmSlotOwnC qpPmSlotOwnAt qpPmSlotOwnV qpPmSlotRoC qpPmSlotCells qpPmSlotFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%dHi, Hi⟩, ⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc', us, ix, s1, pr⟩
  simp only at Hv
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Index with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Ids with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Proposer with #F3
  imod ownSlice_persist _ _ _ $$ Hi with #Hi
  imod pbMsg_alloc_frac raxos.replica.src.ProposerMessage_DecidedSlot l st _ us c.uf du E
    (by show ufWire (pbSchemaOf raxos.replica.src.ProposerMessage_DecidedSlot.ty) c.uf
        rw [pbSchemaOf_qpPmSlot]; exact ufWire_toNil hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists s1
    iframe F1 F2 F3 Hi
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `Decisions_DecidedSlot` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem qpDecSlotOwnC_freeze (l : Loc) (c : QpDecSlotC) (E : CoPset) :
    (pbQpDecSlotO (GF := GF)).ownC l c ⊢ |={E}=> (pbQpDecSlotC (GF := GF)).data.roC l c := by
  show qpDecSlotOwnC l c ⊢ |={E}=> qpDecSlotRoC l c
  unfold qpDecSlotOwnC qpDecSlotOwnAt qpDecSlotOwnV qpDecSlotRoC qpDecSlotCells qpDecSlotFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%dHi, Hi⟩, ⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc', us, ix, s1, pr⟩
  simp only at Hv
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Index with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Ids with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Proposer with #F3
  imod ownSlice_persist _ _ _ $$ Hi with #Hi
  imod pbMsg_alloc_frac raxos.replica.src.Decisions_DecidedSlot l st _ us c.uf du E
    (by show ufWire (pbSchemaOf raxos.replica.src.Decisions_DecidedSlot.ty) c.uf
        rw [pbSchemaOf_qpDecSlot]; exact ufWire_toNil hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists s1
    iframe F1 F2 F3 Hi
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `ProposerMessage_Proposal` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem qpPmPropOwnC_freeze (l : Loc) (c : QpPmPropC) (E : CoPset) :
    (pbQpPmPropO (GF := GF)).ownC l c ⊢ |={E}=> (pbQpPmPropC (GF := GF)).data.roC l c := by
  show qpPmPropOwnC l c ⊢ |={E}=> qpPmPropRoC l c
  unfold qpPmPropOwnC qpPmPropOwnP qpPmPropRoC qpPmPropSubs qpPmPropFields
  iintro ⟨%sc, %ss, %ps, %v, Hl, %Hv, %Hw, ⟨%di, Hi⟩, ⟨%ds, Hps⟩, Hbs, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc', us, pr, pi, ti, s1, ss'⟩
  simp only at Hv Hw
  obtain ⟨h1, h2, hu0⟩ := Hv
  obtain ⟨h3, h4, h5⟩ := Hw
  subst h1 h2 h3 h4 h5
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Priority with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ProposerId with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ThreadId with #F3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Ids with #F4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ClientBatches with #F5
  imod ownSlice_persist _ _ _ $$ Hi with #Hi
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imod pbMsg_alloc_frac raxos.replica.src.ProposerMessage_Proposal l st _ us c.uf du E
    (by show ufWire (pbSchemaOf raxos.replica.src.ProposerMessage_Proposal.ty) c.uf
        rw [pbSchemaOf_qpPmProp]; exact ufWire_toNil hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hbs]
  · iexists s1, ss', ps
    iframe F1 F2 F3 F4 F5 Hi Hps Hbs
  iframe Hpb
  ipureintro; exact hu0

end freeze

end QpxPb
end EtcdGrove
end Perennial
