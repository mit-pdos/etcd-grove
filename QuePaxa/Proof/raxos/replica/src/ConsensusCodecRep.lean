/-
**What the instances' frozen sub-messages give of QuePaxa's old representations** (#81 K-a2, step S6
preparation, 2026-12-04; survey rows 39-44, blocker E): for each nested message of the `Consensus` service, the
old `rep*` **without its runtime invariant** (`rep*F`: the program's fields `fields*` read with `dq`, no
unknown fields, the values; the sub-messages' `rep*F` in turn), and the laws taking an instance's frozen
sub-message (`qp*RoC`) with no unknown fields to it (`qp*RoC_F`). The old `rep*` at `.discard` also hold `inv
pbRtN (rt* l)` (QuePaxa's sealed invariant on the runtime fields `state`/`sizeCache`, `Msg.lean`), which no
instance predicate gives: an `roC` keeps those fields in protobuf's `pbMsg` invariant (`pbN`) instead. So the
consumers of the old `recv` keep their proofs at the switch only where they read the program's fields, which is
what `rep*F` holds (`MSG-REBASE.md` in the helper's notes: the rebase that would remove the difference).
-/
module

public import QuePaxa.Proof.raxos.Msg
public import QuePaxa.Proof.raxos.replica.src.PerTypeConsensusDefs
public import QuePaxa.Proof.raxos.MsgFields
public import QuePaxa.Proof.raxos.replica.src.ConsensusCodecBase
public import QuePaxa.Proof.raxos.replica.src.PbDecisions_DecidedSlot
public import QuePaxa.Proof.raxos.replica.src.PbDecideResponse_ClientBatch
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_Proposal
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_DecidedSlot

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.raxos.msg

open Iris Iris.BI Perennial.EtcdGrove Perennial.EtcdGrove.QpxPb
open Perennial.raxos.pure (Batch)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- A slice holding no bytes has length `0`. -/
theorem ownSlice_nil_len (us : GoSlice) (dq : DFrac) :
    (us ↦*{dq} ([] : List w8) : IProp GF) ⊢ ⌜us.len = W64 0⌝ := by
  iintro H
  ihave %Hl := ownSlice_len _ _ _ $$ H
  ipureintro
  simp only [List.length_nil] at Hl
  obtain ⟨h1, h2⟩ := Hl
  word

open Iris.ProofMode in
/-- **Frozen sub-messages, element by element, give an old `repList`** (of their values), given each
element's law. -/
theorem repList_of_bigSepL2 {A C : Type} (rep : Loc → DFrac → A → IProp GF) (R : Loc → C → IProp GF)
    (f : C → A) (P : C → Prop) (hR : ∀ p k, P k → R p k ⊢ rep p .discard (f k)) :
    ∀ (ps : List Loc) (ks : List C), (∀ k ∈ ks, P k) →
      ([∗list] p;k ∈ ps;ks, R p k) ⊢ repList rep ps .discard (ks.map f)
  | [], ks, _ => by
    iintro H
    ihave %Hl := BigSepL2.bigSepL2_length $$ H
    have : ks = [] := List.eq_nil_of_length_eq_zero (by simpa using Hl.symm)
    subst this
    unfold repList
    isplitr
    · ipureintro; rfl
    · iapply BigSepL.bigSepL_nil.2; iempintro
  | _ :: _, [], _ => by
    iintro H
    ihave %Hl := BigSepL2.bigSepL2_length $$ H
    simp at Hl
  | p :: ps, k :: ks, hP => by
    iintro H
    icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨Hx, Hs⟩
    ihave Hr := repList_of_bigSepL2 rep R f P hR ps ks (fun y hy => hP y (List.mem_cons_of_mem _ hy)) $$ Hs
    ihave Hx := (hR p k (hP k List.mem_cons_self)) $$ Hx
    unfold repList
    icases Hr with ⟨%Hl, Hr⟩
    isplitr
    · ipureintro; simp [Hl]
    iapply (BigSepL.bigSepL_cons (Φ := fun i q => iprop(∃ y, ⌜((k :: ks).map f)[i]? = some y⌝ ∗ rep q .discard y))).2
    isplitl [Hx]
    · iexists (f k); iframe; ipureintro; rfl
    iapply BigSepL.bigSepL_mono (Φ := fun i q => iprop(∃ y, ⌜(ks.map f)[i]? = some y⌝ ∗ rep q .discard y))
      (fun {i q} _ => by
        iintro ⟨%y, %Hy, H⟩
        iexists y; iframe; ipureintro; simpa using Hy) $$ Hr

/-! ## `Decisions.DecidedSlot` -/

/-- `repDecSlot` without its runtime invariant. -/
def repDecSlotF (l : Loc) (dq : DFrac) (d : DSlot) : IProp GF :=
  iprop(∃ x : raxos.replica.src.Decisions_DecidedSlot,
    fieldsDecSlot l dq x ∗ ⌜x.unknownFields'.len = W64 0⌝ ∗
    ⌜sint.Z x.Index' = d.index ∧ sint.Z x.Proposer' = d.proposer⌝ ∗
    x.Ids' ↦*{dq} d.ids)

open Iris.ProofMode in
theorem qpDecSlotRoC_F (p : Loc) (k : QpDecSlotC) (h : k.uf = []) :
    qpDecSlotRoC (GF := GF) p k ⊢ repDecSlotF p .discard (qpDecSlotToM k) := by
  simp only [qpDecSlotToM]
  unfold qpDecSlotRoC qpDecSlotCells qpDecSlotFields pbMsg repDecSlotF
  rw [h]
  iintro ⟨%Hn, ⟨%s1, ⟨#H1, #H2, #H3⟩, #HIs⟩, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩
  ihave %Hl := ownSlice_nil_len us _ $$ HUs
  iexists (raxos.replica.src.Decisions_DecidedSlot.mk
    (zero_val raxos.replica.src.Decisions_DecidedSlot).state'
    (zero_val raxos.replica.src.Decisions_DecidedSlot).sizeCache' us k.index s1 k.proposer)
  unfold fieldsDecSlot
  isplitl
  · isplitr
    · ipureintro; exact Hn
    isplitr
    · iexact HU
    isplitr
    · iexact H1
    isplitr
    · iexact H2
    isplitr
    · iexact H3
    · itrivial
  isplitr
  · ipureintro; exact Hl
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  · iexact HIs

/-! ## `DecideResponse.ClientBatch` and its single messages -/

/-- `repDRSingle` without its runtime invariant. -/
def repDRSingleF (l : Loc) (dq : DFrac) (m : GoString) : IProp GF :=
  iprop(∃ x : raxos.replica.src.DecideResponse_ClientBatch_SingleMessage,
    fieldsDRSingle l dq x ∗ ⌜x.unknownFields'.len = W64 0⌝ ∗ ⌜x.Message' = m⌝)

/-- `repDRBatch` without its runtime invariants. -/
def repDRBatchF (l : Loc) (dq : DFrac) (b : Batch) : IProp GF :=
  iprop(∃ (x : raxos.replica.src.DecideResponse_ClientBatch) (ps : List Loc),
    fieldsDRBatch l dq x ∗ ⌜x.unknownFields'.len = W64 0⌝ ∗ ⌜sint.Z x.Sender' = b.sender ∧ x.Id' = b.id⌝ ∗
    x.Messages' ↦*{dq} ps ∗ repList repDRSingleF ps dq b.cmds)

open Iris.ProofMode in
theorem qpDrSingleRoC_F (p : Loc) (k : QpDrSingleC) (h : k.uf = []) :
    qpDrSingleRoC (GF := GF) p k ⊢ repDRSingleF p .discard k.name := by
  unfold qpDrSingleRoC qpDrSingleCells qpDrSingleFields pbMsg repDRSingleF
  rw [h]
  iintro ⟨%Hn, #H1, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩
  ihave %Hl := ownSlice_nil_len us _ $$ HUs
  iexists (raxos.replica.src.DecideResponse_ClientBatch_SingleMessage.mk
    (zero_val raxos.replica.src.DecideResponse_ClientBatch_SingleMessage).state'
    (zero_val raxos.replica.src.DecideResponse_ClientBatch_SingleMessage).sizeCache' us k.name)
  unfold fieldsDRSingle
  isplitl
  · isplitr
    · ipureintro; exact Hn
    isplitr
    · iexact HU
    isplitr
    · iexact H1
    · itrivial
  isplitr
  · ipureintro; exact Hl
  · ipureintro; rfl

open Iris.ProofMode in
theorem qpDrBatchRoC_F (p : Loc) (k : QpDrBatchC) (h : qpDrBatchNoUf k) :
    qpDrBatchRoC (GF := GF) p k ⊢ repDRBatchF p .discard (qpDrBatchToM k) := by
  simp only [qpDrBatchToM]
  unfold qpDrBatchRoC qpDrBatchSubs pbMsg repDRBatchF
  rw [h.1]
  iintro ⟨%Hn, ⟨%ss, %ps, #H1, #H2, #H3, #Hps, #Hk⟩, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩
  ihave %Hl := ownSlice_nil_len us _ $$ HUs
  ihave Hr := repList_of_bigSepL2 repDRSingleF qpDrSingleRoC (·.name) (fun s => s.uf = [])
    (fun p k hk => qpDrSingleRoC_F p k hk) ps k.msgs h.2 $$ Hk
  iexists (raxos.replica.src.DecideResponse_ClientBatch.mk
    (zero_val raxos.replica.src.DecideResponse_ClientBatch).state'
    (zero_val raxos.replica.src.DecideResponse_ClientBatch).sizeCache' us k.sender ss k.id), ps
  unfold fieldsDRBatch
  isplitr
  · isplitr
    · ipureintro; exact Hn
    isplitr
    · iexact HU
    isplitr
    · iexact H1
    isplitr
    · iexact H3
    isplitr
    · iexact H2
    · itrivial
  isplitr
  · ipureintro; exact Hl
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  isplitr
  · iexact Hps
  · iexact Hr

/-! ## `ProposerMessage`'s sub-messages -/

/-- `repPMSingle` without its runtime invariant. -/
def repPMSingleF (l : Loc) (dq : DFrac) (m : GoString) : IProp GF :=
  iprop(∃ x : raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage,
    fieldsPMSingle l dq x ∗ ⌜x.unknownFields'.len = W64 0⌝ ∗ ⌜x.Message' = m⌝)

/-- `repPMBatch` without its runtime invariants. -/
def repPMBatchF (l : Loc) (dq : DFrac) (b : Batch) : IProp GF :=
  iprop(∃ (x : raxos.replica.src.ProposerMessage_ClientBatch) (ps : List Loc),
    fieldsPMBatch l dq x ∗ ⌜x.unknownFields'.len = W64 0⌝ ∗ ⌜sint.Z x.Sender' = b.sender ∧ x.Id' = b.id⌝ ∗
    x.Messages' ↦*{dq} ps ∗ repList repPMSingleF ps dq b.cmds)

/-- `repPMSlot` without its runtime invariant. -/
def repPMSlotF (l : Loc) (dq : DFrac) (d : DSlot) : IProp GF :=
  iprop(∃ x : raxos.replica.src.ProposerMessage_DecidedSlot,
    fieldsPMSlot l dq x ∗ ⌜x.unknownFields'.len = W64 0⌝ ∗
    ⌜sint.Z x.Index' = d.index ∧ sint.Z x.Proposer' = d.proposer⌝ ∗
    x.Ids' ↦*{dq} d.ids)

/-- `repProp` without its runtime invariants. -/
def repPropF (l : Loc) (dq : DFrac) (p : Prop') : IProp GF :=
  iprop(∃ (x : raxos.replica.src.ProposerMessage_Proposal) (bps : List Loc),
    fieldsProp l dq x ∗ ⌜x.unknownFields'.len = W64 0⌝ ∗
    ⌜sint.Z x.Priority' = p.prio ∧ sint.Z x.ProposerId' = p.pid ∧ sint.Z x.ThreadId' = p.tid⌝ ∗
    x.Ids' ↦*{dq} p.ids ∗ x.ClientBatches' ↦*{dq} bps ∗ repList repPMBatchF bps dq p.batches)

open Iris.ProofMode in
theorem qpPmSingleRoC_F (p : Loc) (k : QpPmSingleC) (h : k.uf = []) :
    qpPmSingleRoC (GF := GF) p k ⊢ repPMSingleF p .discard k.name := by
  unfold qpPmSingleRoC qpPmSingleCells qpPmSingleFields pbMsg repPMSingleF
  rw [h]
  iintro ⟨%Hn, #H1, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩
  ihave %Hl := ownSlice_nil_len us _ $$ HUs
  iexists (raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage.mk
    (zero_val raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage).state'
    (zero_val raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage).sizeCache' us k.name)
  unfold fieldsPMSingle
  isplitl
  · isplitr
    · ipureintro; exact Hn
    isplitr
    · iexact HU
    isplitr
    · iexact H1
    · itrivial
  isplitr
  · ipureintro; exact Hl
  · ipureintro; rfl

open Iris.ProofMode in
theorem qpPmBatchRoC_F (p : Loc) (k : QpPmBatchC) (h : qpPmBatchNoUf k) :
    qpPmBatchRoC (GF := GF) p k ⊢ repPMBatchF p .discard (qpPmBatchToM k) := by
  simp only [qpPmBatchToM]
  unfold qpPmBatchRoC qpPmBatchSubs pbMsg repPMBatchF
  rw [h.1]
  iintro ⟨%Hn, ⟨%ss, %ps, #H1, #H2, #H3, #Hps, #Hk⟩, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩
  ihave %Hl := ownSlice_nil_len us _ $$ HUs
  ihave Hr := repList_of_bigSepL2 repPMSingleF qpPmSingleRoC (·.name) (fun s => s.uf = [])
    (fun p k hk => qpPmSingleRoC_F p k hk) ps k.msgs h.2 $$ Hk
  iexists (raxos.replica.src.ProposerMessage_ClientBatch.mk
    (zero_val raxos.replica.src.ProposerMessage_ClientBatch).state'
    (zero_val raxos.replica.src.ProposerMessage_ClientBatch).sizeCache' us k.sender ss k.id), ps
  unfold fieldsPMBatch
  isplitr
  · isplitr
    · ipureintro; exact Hn
    isplitr
    · iexact HU
    isplitr
    · iexact H1
    isplitr
    · iexact H3
    isplitr
    · iexact H2
    · itrivial
  isplitr
  · ipureintro; exact Hl
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  isplitr
  · iexact Hps
  · iexact Hr

open Iris.ProofMode in
theorem qpPmSlotRoC_F (p : Loc) (k : QpPmSlotC) (h : k.uf = []) :
    qpPmSlotRoC (GF := GF) p k ⊢ repPMSlotF p .discard (qpPmSlotToM k) := by
  simp only [qpPmSlotToM]
  unfold qpPmSlotRoC qpPmSlotCells qpPmSlotFields pbMsg repPMSlotF
  rw [h]
  iintro ⟨%Hn, ⟨%s1, ⟨#H1, #H2, #H3⟩, #HIs⟩, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩
  ihave %Hl := ownSlice_nil_len us _ $$ HUs
  iexists (raxos.replica.src.ProposerMessage_DecidedSlot.mk
    (zero_val raxos.replica.src.ProposerMessage_DecidedSlot).state'
    (zero_val raxos.replica.src.ProposerMessage_DecidedSlot).sizeCache' us k.index s1 k.proposer)
  unfold fieldsPMSlot
  isplitl
  · isplitr
    · ipureintro; exact Hn
    isplitr
    · iexact HU
    isplitr
    · iexact H1
    isplitr
    · iexact H2
    isplitr
    · iexact H3
    · itrivial
  isplitr
  · ipureintro; exact Hl
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  · iexact HIs

open Iris.ProofMode in
theorem qpPmPropRoC_F (p : Loc) (k : QpPmPropC) (h : qpPmPropNoUf k) :
    qpPmPropRoC (GF := GF) p k ⊢ repPropF p .discard (qpPmPropToM k) := by
  simp only [qpPmPropToM]
  unfold qpPmPropRoC qpPmPropSubs qpPmPropFields pbMsg repPropF
  rw [h.1]
  iintro ⟨%Hn, ⟨%s1, %ss, %ps, ⟨#H1, #H2, #H3, #H4⟩, #HIs, #H5, #Hps, #Hk⟩, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩
  ihave %Hl := ownSlice_nil_len us _ $$ HUs
  ihave Hr := repList_of_bigSepL2 repPMBatchF qpPmBatchRoC qpPmBatchToM qpPmBatchNoUf
    (fun p k hk => qpPmBatchRoC_F p k hk) ps k.batches h.2 $$ Hk
  iexists (raxos.replica.src.ProposerMessage_Proposal.mk
    (zero_val raxos.replica.src.ProposerMessage_Proposal).state'
    (zero_val raxos.replica.src.ProposerMessage_Proposal).sizeCache' us k.priority k.proposerId k.threadId s1 ss),
    ps
  unfold fieldsProp
  isplitr
  · isplitr
    · ipureintro; exact Hn
    isplitr
    · iexact HU
    isplitr
    · iexact H1
    isplitr
    · iexact H2
    isplitr
    · iexact H3
    isplitr
    · iexact H4
    isplitr
    · iexact H5
    · itrivial
  isplitr
  · ipureintro; exact Hl
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl⟩
  isplitr
  · iexact HIs
  isplitr
  · iexact Hps
  · iexact Hr

/-! ## The consumers' views of the messages (#81 S-B: what the grpc models' reader laws give) -/

/-- `repRRProp` without its runtime invariant: a `*RecorderResponse_Proposal` at `l` holding `p`, its
program's fields. -/
def repRRPropF (l : Loc) (dq : DFrac) (p : RRProp) : IProp GF :=
  iprop(∃ x : raxos.replica.src.RecorderResponse_Proposal,
    fieldsRRProp l dq x ∗ ⌜x.unknownFields'.len = W64 0⌝ ∗
    ⌜sint.Z x.Priority' = p.prio ∧ sint.Z x.ProposerId' = p.pid ∧ sint.Z x.ThreadId' = p.tid⌝ ∗
    x.Ids' ↦*{dq} p.ids)

/-- **The recorder's view of a decoded `*ProposerMessage`** (`repPM` without its runtime invariants, at
every level). -/
def repPMF (l : Loc) (dq : DFrac) (m : PM) : IProp GF :=
  iprop(∃ (x : raxos.replica.src.ProposerMessage) (sps : List Loc), fieldsPM l dq x ∗
    ⌜x.unknownFields'.len = W64 0⌝ ∗
    ⌜sint.Z x.Sender' = m.sender ∧ sint.Z x.Index' = m.index ∧ sint.Z x.S' = m.s⌝ ∗
    (match m.p with
     | none => iprop(⌜x.P' = null⌝)
     | some p => repPropF x.P' dq p) ∗
    x.DecidedSlots' ↦*{dq} sps ∗ repList repPMSlotF sps dq m.slots)

/-- **The recorder's view of a decoded `*DecideRequest`** (`repDReq` without its runtime invariant). -/
def repDReqF (l : Loc) (dq : DFrac) (ids : List GoString) : IProp GF :=
  iprop(∃ x : raxos.replica.src.DecideRequest,
    fieldsDReq l dq x ∗ ⌜x.unknownFields'.len = W64 0⌝ ∗ x.Ids' ↦*{dq} ids)

/-- **The recorder's view of a decoded `*Decisions`** (`repDecs` without its runtime invariants). -/
def repDecsF (l : Loc) (dq : DFrac) (ds : List DSlot) : IProp GF :=
  iprop(∃ (x : raxos.replica.src.Decisions) (ps : List Loc),
    fieldsDecs l dq x ∗ ⌜x.unknownFields'.len = W64 0⌝ ∗ x.DecidedSlots' ↦*{dq} ps ∗
    repList repDecSlotF ps dq ds)

/-- **The proposer's view of a decoded `*DecideResponse`** (`repDResp` without its runtime invariants). -/
def repDRespF (l : Loc) (dq : DFrac) (bs : List Batch) : IProp GF :=
  iprop(∃ (x : raxos.replica.src.DecideResponse) (ps : List Loc),
    fieldsDResp l dq x ∗ ⌜x.unknownFields'.len = W64 0⌝ ∗ x.ClientBatches' ↦*{dq} ps ∗
    repList repDRBatchF ps dq bs)

/-- **The proposer's copy of a decoded `*RecorderResponse`** (`repRRc` without its proposals' runtime
invariants): the whole top-level struct read-only, its proposals' fields. -/
def rrCopyF (l : Loc) (r : RR) : IProp GF :=
  iprop(∃ x : raxos.replica.src.RecorderResponse, l ↦□ x ∗
    ⌜x.unknownFields'.len = W64 0⌝ ∗ ⌜sint.Z x.S' = r.s ∧ x.ClientBatchesNotFound' = r.notFound⌝ ∗
    repOpt repRRPropF x.F' .discard r.f ∗ repOpt repRRPropF x.M' .discard r.m)

instance repDecSlotF_persistentC (l : Loc) (d : DSlot) :
    Persistent (repDecSlotF (GF := GF) l .discard d) := by unfold repDecSlotF; infer_instance
instance repDRSingleF_persistentC (l : Loc) (m : GoString) :
    Persistent (repDRSingleF (GF := GF) l .discard m) := by unfold repDRSingleF; infer_instance
instance repDRBatchF_persistentC (l : Loc) (b : Batch) :
    Persistent (repDRBatchF (GF := GF) l .discard b) := by unfold repDRBatchF; infer_instance
instance repPMSingleF_persistentC (l : Loc) (m : GoString) :
    Persistent (repPMSingleF (GF := GF) l .discard m) := by unfold repPMSingleF; infer_instance
instance repPMBatchF_persistentC (l : Loc) (b : Batch) :
    Persistent (repPMBatchF (GF := GF) l .discard b) := by unfold repPMBatchF; infer_instance
instance repPMSlotF_persistentC (l : Loc) (d : DSlot) :
    Persistent (repPMSlotF (GF := GF) l .discard d) := by unfold repPMSlotF; infer_instance
instance repPropF_persistentC (l : Loc) (p : Prop') :
    Persistent (repPropF (GF := GF) l .discard p) := by unfold repPropF; infer_instance
instance repRRPropF_persistentC (l : Loc) (p : RRProp) :
    Persistent (repRRPropF (GF := GF) l .discard p) := by unfold repRRPropF; infer_instance
instance repPMF_persistentC (l : Loc) (m : PM) :
    Persistent (repPMF (GF := GF) l .discard m) := by
  unfold repPMF; cases m.p <;> infer_instance
instance repDReqF_persistentC (l : Loc) (ids : List GoString) :
    Persistent (repDReqF (GF := GF) l .discard ids) := by unfold repDReqF; infer_instance
instance repDecsF_persistentC (l : Loc) (ds : List DSlot) :
    Persistent (repDecsF (GF := GF) l .discard ds) := by unfold repDecsF; infer_instance
instance repDRespF_persistentC (l : Loc) (bs : List Batch) :
    Persistent (repDRespF (GF := GF) l .discard bs) := by unfold repDRespF; infer_instance
instance rrCopyF_persistent (l : Loc) (r : RR) :
    Persistent (rrCopyF (GF := GF) l r) := by unfold rrCopyF; infer_instance

end defs

end Perennial.raxos.msg
