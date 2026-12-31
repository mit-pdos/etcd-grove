/-
**`raxos.replica.src.ProposerMessage` as a protobuf message type at its wire content** (#37 S4 QuePaxa, 2026-12-04,
pb37-h-qpx5; `PbRecorderResponse.lean`'s optional sub-message (one, `P`, a `ProposerMessage_Proposal`, frozen with
its elements as `PbDecideResponse.lean` freezes its `ClientBatch`es) and `int64`s (`Sender`, `Index`, `S`), with
`PbDecisions.lean`'s repeated `DecidedSlot`s (always frozen, `qpPmSlotRoC`)). A content **marshals** iff its
`Proposal` (if present) marshals and every `DecidedSlot`'s strings are UTF-8 (`qpPmMarshals`).

- **The carrier**: the level's scalars and its two pointer fields frozen, the `Proposal`'s frozen fields
  (`optQpPmPropFz`, its elements' included) and the element pointers `↦*□` with each element's frozen fields
  (`qpPmSlotFz`): timeless, and two carriers agree structurally.
- **The witness** `qpPmFresh l c`: the level's flag, the `Proposal`'s and every element's (`qpPmSubFresh`).
- **Owned** (`qpPmOwnP l c sc pk ss ps`): the struct at `1`, its `Proposal` pointer (a frozen `Proposal`), its
  slice `ss` holding the element pointers `ps` at some fraction (frozen elements), its unknown fields at some
  fraction.
- **Decoded** (`qpPmDecSt`): the struct, its `Proposal` and every element owned whole, the slice owned with its
  capacity (the decoder appends to it); `qpPmDecSt_freeze` freezes the `Proposal` (`qpPmPropDecSt_freezeRo`, its
  elements first) and the elements (`qpPmSlotsDec_freeze`).
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessageWire
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_Proposal
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_DecidedSlot

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

instance [GooseExts] [GoGlobalContext] : PbGoType raxos.replica.src.ProposerMessage :=
  ⟨raxos.replica.src.ProposerMessage.ty⟩

theorem pbSchemaOf_qpPmProp [GooseExts] [GoGlobalContext] :
    pbSchemaOf raxos.replica.src.ProposerMessage_Proposal.ty = [] := by
  unfold pbSchemaOf raxos.replica.src.ProposerMessage_Proposal.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_qpPmSlot [GooseExts] [GoGlobalContext] :
    pbSchemaOf raxos.replica.src.ProposerMessage_DecidedSlot.ty = [] := by
  unfold pbSchemaOf raxos.replica.src.ProposerMessage_DecidedSlot.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

namespace QpxPb
open EtcdPb QpxPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ### The `ProposerMessage_Proposal` sub-message (as `RecorderResponse`'s `Proposal`s, holding frozen
`ClientBatch`es of its own) -/

/-- A frozen `Proposal` at `p`, or nil. -/
def optQpPmProp (p : Loc) : Option QpPmPropC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some k => qpPmPropRoC p k

instance optQpPmProp_persistent (p : Loc) (o : Option QpPmPropC) : Persistent (optQpPmProp (GF := GF) p o) := by
  cases o <;> unfold optQpPmProp <;> infer_instance

/-- **A `Proposal`'s frozen fields, its elements' frozen fields and its unknown fields** (its frozen object without
the hidden-field invariants: timeless, what the parent's carrier holds). -/
def qpPmPropFz (p : Loc) (k : QpPmPropC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ qpPmPropCells p k ∗
    ∃ us : GoSlice, p.[raxos.replica.src.ProposerMessage_Proposal, go!"unknownFields"] ↦□ us ∗ us ↦*□ k.uf)

def optQpPmPropFz (p : Loc) : Option QpPmPropC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some k => qpPmPropFz p k

instance optQpPmPropFz_persistent (p : Loc) (o : Option QpPmPropC) :
    Persistent (optQpPmPropFz (GF := GF) p o) := by
  cases o <;> unfold optQpPmPropFz <;> try unfold qpPmPropFz
  all_goals infer_instance

instance optQpPmPropFz_timeless (p : Loc) (o : Option QpPmPropC) : Timeless (optQpPmPropFz (GF := GF) p o) := by
  cases o <;> unfold optQpPmPropFz <;> try unfold qpPmPropFz
  all_goals infer_instance

open Iris.ProofMode in
theorem qpPmPropRoC_fz (p : Loc) (k : QpPmPropC) : qpPmPropRoC (GF := GF) p k ⊢ qpPmPropFz p k := by
  unfold qpPmPropRoC qpPmPropFz pbMsg qpPmPropSubs qpPmPropCells
  iintro ⟨%Hp, ⟨%s1, %ss, %ps, #Hf, #HB1, #H3, #H4, #Hk⟩, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩
  isplitr
  · ipureintro; exact Hp
  isplitr
  · iexists s1, ss, ps
    iframe Hf HB1 H3 H4
    iapply qpPmBatchesRoC_fz; iexact Hk
  iexists us
  isplitr
  · iexact HU
  iexact HUs

open Iris.ProofMode in
theorem optQpPmProp_fz (p : Loc) (o : Option QpPmPropC) : optQpPmProp (GF := GF) p o ⊢ optQpPmPropFz p o := by
  cases o <;> simp only [optQpPmProp, optQpPmPropFz]
  · iintro H; iexact H
  · exact qpPmPropRoC_fz _ _

open Iris.ProofMode in
theorem optQpPmPropFz_agree (p : Loc) (o1 o2 : Option QpPmPropC) :
    optQpPmPropFz (GF := GF) p o1 ⊢ optQpPmPropFz p o2 -∗ ⌜o1 = o2⌝ := by
  cases o1 <;> cases o2 <;> unfold optQpPmPropFz
  · iintro _ _; ipureintro; rfl
  · unfold qpPmPropFz; iintro %h ⟨%h', -⟩; exact absurd h h'
  · unfold qpPmPropFz; iintro ⟨%h', -⟩ %h; exact absurd h h'
  · rename_i c1 c2
    unfold qpPmPropFz
    iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
    ihave %Ha := qpPmPropCells_agree _ c1 c2 $$ H1 H2
    ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
    subst hu
    ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
    ipureintro
    obtain ⟨a1, a2, a3, a4, a5⟩ := Ha
    rcases c1 with ⟨_, _, _, _, _, _⟩
    rcases c2 with ⟨_, _, _, _, _, _⟩
    simp_all

/-- A `Proposal` being decoded at `p`, or nil. -/
def optQpPmPropDec (p : Loc) : Option QpPmPropC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some k => qpPmPropDecSt p k

open Iris.ProofMode in
/-- **A decoded `Proposal`, frozen** (its unknown fields valid at every level): its `ClientBatch`es frozen first
(`qpPmBatchesDec_freeze`), then its fields persisted and its invariant allocated. -/
theorem qpPmPropDecSt_freezeRo (l : Loc) (c : QpPmPropC) (hu : qpPmPropUfValid c) (E : CoPset) :
    qpPmPropDecSt (GF := GF) l c ⊢ |={E}=> qpPmPropRoC l c := by
  obtain ⟨hu0, hu2⟩ := hu
  unfold qpPmPropDecSt qpPmPropRoC qpPmPropSubs qpPmPropFields
  iintro ⟨%v, Hl, %Hv, HB1, -, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩
  imod (qpPmBatchesDec_freeze ps E c.batches hu2) $$ Hks with #Hks
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc, us, a1, a2, a3, ids, bs⟩
  simp only at Hv ⊢
  obtain ⟨h1, h2, h3⟩ := Hv
  subst h1 h2 h3
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Priority with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ProposerId with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ThreadId with #H3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Ids with #H4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ClientBatches with #H5
  imod ownSlice_persist _ _ _ $$ HB1 with #HB1
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imod pbMsg_alloc raxos.replica.src.ProposerMessage_Proposal l st sc us c.uf E
    (by show ufWire (pbSchemaOf raxos.replica.src.ProposerMessage_Proposal.ty) c.uf
        rw [pbSchemaOf_qpPmProp]; exact qpUfWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists ids, bs, ps
    iframe H1 H2 H3 H4 H5 HB1 Hps Hks
  isplitr
  · iexact Hpb
  ipureintro; exact hu0

/-- An optional `Proposal` field's store: a pointer to the sub-message's store, or nil. -/
def optQpPmPropTree : Option QpPmPropC → VTree
  | none => .leaf #(null : Loc)
  | some k => .ptr raxos.replica.src.ProposerMessage_Proposal.ty (qpPmPropTree k)

/-! ### A `ProposerMessage_DecidedSlot` element (as `PbDecisions.lean`'s `qpDecSlotFz`) -/

/-- **A `ProposerMessage_DecidedSlot`'s frozen fields and unknown fields** (its frozen object without the
hidden-field invariant: timeless, what the parent's carrier holds). -/
def qpPmSlotFz (p : Loc) (k : QpPmSlotC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ qpPmSlotCells p k ∗
    ∃ us : GoSlice, p.[raxos.replica.src.ProposerMessage_DecidedSlot, go!"unknownFields"] ↦□ us ∗ us ↦*□ k.uf)

open Iris.ProofMode in
theorem qpPmSlotRoC_fz (p : Loc) (k : QpPmSlotC) : qpPmSlotRoC (GF := GF) p k ⊢ qpPmSlotFz p k := by
  unfold qpPmSlotRoC qpPmSlotFz pbMsg
  iintro ⟨%Hp, #Hc, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩
  isplitr
  · ipureintro; exact Hp
  isplitr
  · iexact Hc
  iexists us
  isplitr
  · iexact HU
  iexact HUs

open Iris.ProofMode in
/-- **A decoded `ProposerMessage_DecidedSlot`, frozen** (its unknown fields valid). -/
theorem qpPmSlotDecSt_freeze (l : Loc) (c : QpPmSlotC) (hu : ufWire qpPmSlotSchema c.uf) (E : CoPset) :
    qpPmSlotDecSt (GF := GF) l c ⊢ |={E}=> qpPmSlotRoC l c := by
  unfold qpPmSlotDecSt qpPmSlotRoC qpPmSlotCells qpPmSlotFields
  iintro ⟨%v, Hl, %Hv, HB1, -, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc, us, a1, ids, a3⟩
  simp only at Hv ⊢
  obtain ⟨h1, h3⟩ := Hv
  subst h1 h3
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Index with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Ids with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Proposer with #H3
  imod ownSlice_persist _ _ _ $$ HB1 with #HB1
  imod pbMsg_alloc raxos.replica.src.ProposerMessage_DecidedSlot l st sc us c.uf E
    (by show ufWire (pbSchemaOf raxos.replica.src.ProposerMessage_DecidedSlot.ty) c.uf
        rw [pbSchemaOf_qpPmSlot]; exact qpUfWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists ids
    iframe H1 H2 H3 HB1
  isplitr
  · iexact Hpb
  ipureintro; exact hu

/-! ### Lists of `ProposerMessage_DecidedSlot`s (as `Decisions`' lists of `Decisions_DecidedSlot`s) -/

instance qpPmSlotFz_persistent (p : Loc) (k : QpPmSlotC) : Persistent (qpPmSlotFz (GF := GF) p k) := by
  unfold qpPmSlotFz; infer_instance

instance qpPmSlotFz_timeless (p : Loc) (k : QpPmSlotC) : Timeless (qpPmSlotFz (GF := GF) p k) := by
  unfold qpPmSlotFz qpPmSlotCells qpPmSlotFields; infer_instance

open Iris.ProofMode in
theorem qpPmSlotFz_agree (p : Loc) (k1 k2 : QpPmSlotC) : qpPmSlotFz (GF := GF) p k1 ⊢ qpPmSlotFz p k2 -∗ ⌜k1 = k2⌝ := by
  unfold qpPmSlotFz
  iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
  ihave %Ha := qpPmSlotCells_agree _ k1 k2 $$ H1 H2
  ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst hu
  ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
  ipureintro
  obtain ⟨a1, a2, a3⟩ := Ha
  rcases k1 with ⟨_, _, _, _⟩
  rcases k2 with ⟨_, _, _, _⟩
  simp_all

open Iris.ProofMode in
/-- Two frozen element lists at the same pointers agree. -/
theorem qpPmSlotsFz_agree (ps : List Loc) : ∀ ks1 ks2 : List QpPmSlotC,
    ([∗list] p;k ∈ ps;ks1, qpPmSlotFz (GF := GF) p k) ⊢ ([∗list] p;k ∈ ps;ks2, qpPmSlotFz p k) -∗ ⌜ks1 = ks2⌝ := by
  induction ps with
  | nil =>
    intro ks1 ks2
    iintro H1 H2
    ihave %h1 := BigSepL2.bigSepL2_nil_inv_left $$ H1
    ihave %h2 := BigSepL2.bigSepL2_nil_inv_left $$ H2
    ipureintro; rw [h1, h2]
  | cons p ps ih =>
    intro ks1 ks2
    iintro H1 H2
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H1 with ⟨%k1, %ks1', %e1, H1, H1s⟩
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H2 with ⟨%k2, %ks2', %e2, H2, H2s⟩
    ihave %a := qpPmSlotFz_agree p k1 k2 $$ H1 H2
    ihave %b := ih ks1' ks2' $$ H1s H2s
    ipureintro; subst e1 e2 a b; rfl

open Iris.ProofMode in
/-- Frozen elements give their frozen fields. -/
theorem qpPmSlotsRoC_fz (ps : List Loc) (ks : List QpPmSlotC) :
    ([∗list] p;k ∈ ps;ks, qpPmSlotRoC (GF := GF) p k) ⊢ [∗list] p;k ∈ ps;ks, qpPmSlotFz p k := by
  apply BigSepL2.bigSepL2_mono
  intro _ p k _ _
  exact qpPmSlotRoC_fz p k

open Iris.ProofMode in
/-- Frozen elements' unknown fields are valid. -/
theorem qpPmSlotsRoC_valid (ps : List Loc) : ∀ ks : List QpPmSlotC,
    ([∗list] p;k ∈ ps;ks, qpPmSlotRoC (GF := GF) p k) ⊢ ⌜∀ k ∈ ks, ufWire qpPmSlotSchema k.uf⌝ := by
  induction ps with
  | nil =>
    intro ks
    iintro H
    ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H
    ipureintro; subst h; intro k hk; cases hk
  | cons p ps ih =>
    intro ks
    iintro H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%k, %ks', %e, H1, Hs⟩
    ihave %a := ih ks' $$ Hs
    iunfold qpPmSlotRoC at H1
    icases H1 with ⟨-, -, -, %Hu⟩
    ipureintro; subst e
    intro k' hk'
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact Hu
    · exact a k' hk'

open Iris.ProofMode in
/-- **Decoded elements frozen** (an update, as `qpPmSlotDecSt_freeze`). -/
theorem qpPmSlotsDec_freeze (ps : List Loc) (E : CoPset) : ∀ ks : List QpPmSlotC, (∀ k ∈ ks, ufWire qpPmSlotSchema k.uf) →
    ([∗list] p;k ∈ ps;ks, qpPmSlotDecSt (GF := GF) p k) ⊢ |={E}=> [∗list] p;k ∈ ps;ks, qpPmSlotRoC p k := by
  induction ps with
  | nil =>
    intro ks _
    iintro H
    ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H
    subst h
    imodintro
    iapply BigSepL2.bigSepL2_nil.2; itrivial
  | cons p ps ih =>
    intro ks hu
    iintro H
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H with ⟨%k, %ks', %e, H1, Hs⟩
    subst e
    imod (qpPmSlotDecSt_freeze p k (hu k (List.mem_cons_self ..)) E) $$ H1 with H1
    imod (ih ks' (fun k' hk' => hu k' (List.mem_cons_of_mem _ hk'))) $$ Hs with Hs
    imodintro
    iapply BigSepL2.bigSepL2_cons.2
    iframe

/-! ### The level -/

/-- **The level's visible fields frozen, with its `Proposal`'s and its elements' frozen fields** (the carrier). -/
def qpPmCells (l : Loc) (c : QpPmC) : IProp GF :=
  iprop(∃ (pk : Loc) (ss : GoSlice) (ps : List Loc),
    l.[raxos.replica.src.ProposerMessage, go!"Sender"] ↦□ c.sender ∗
    l.[raxos.replica.src.ProposerMessage, go!"Index"] ↦□ c.index ∗
    l.[raxos.replica.src.ProposerMessage, go!"P"] ↦□ pk ∗
    l.[raxos.replica.src.ProposerMessage, go!"S"] ↦□ c.s ∗
    l.[raxos.replica.src.ProposerMessage, go!"DecidedSlots"] ↦□ ss ∗ ss ↦*□ ps ∗
    optQpPmPropFz pk c.p ∗ [∗list] p;k ∈ ps;c.slots, qpPmSlotFz p k)

/-- **The level's visible fields frozen, with its frozen `Proposal` and its frozen elements.** -/
def qpPmSubs (l : Loc) (c : QpPmC) : IProp GF :=
  iprop(∃ (pk : Loc) (ss : GoSlice) (ps : List Loc),
    l.[raxos.replica.src.ProposerMessage, go!"Sender"] ↦□ c.sender ∗
    l.[raxos.replica.src.ProposerMessage, go!"Index"] ↦□ c.index ∗
    l.[raxos.replica.src.ProposerMessage, go!"P"] ↦□ pk ∗
    l.[raxos.replica.src.ProposerMessage, go!"S"] ↦□ c.s ∗
    l.[raxos.replica.src.ProposerMessage, go!"DecidedSlots"] ↦□ ss ∗ ss ↦*□ ps ∗
    optQpPmProp pk c.p ∗ [∗list] p;k ∈ ps;c.slots, qpPmSlotRoC p k)

instance qpPmCells_persistent (l : Loc) (c : QpPmC) : Persistent (qpPmCells (GF := GF) l c) := by
  unfold qpPmCells; infer_instance

instance qpPmSubs_persistent (l : Loc) (c : QpPmC) : Persistent (qpPmSubs (GF := GF) l c) := by
  unfold qpPmSubs; infer_instance

instance qpPmCells_timeless (l : Loc) (c : QpPmC) : Timeless (qpPmCells (GF := GF) l c) := by
  unfold qpPmCells; infer_instance

open Iris.ProofMode in
theorem qpPmCells_agree (l : Loc) (c1 c2 : QpPmC) :
    qpPmCells (GF := GF) l c1 ⊢ qpPmCells l c2 -∗
      ⌜c1.sender = c2.sender ∧ c1.index = c2.index ∧ c1.p = c2.p ∧ c1.s = c2.s ∧ c1.slots = c2.slots⌝ := by
  unfold qpPmCells
  iintro ⟨%pk, %ss, %ps, H0, H1, H2, H3, H4, H5, Hk, Hs⟩ ⟨%pk', %ss', %ps', H0', H1', H2', H3', H4', H5', Hk', Hs'⟩
  ihave %e0 := typedPointsto_agree_wand _ _ _ _ _ $$ H0 H0'
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ H2 H2'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  ihave %e4 := typedPointsto_agree_wand _ _ _ _ _ $$ H4 H4'
  subst e2 e4
  ihave %e5 := ownSlice_agree _ _ _ _ _ $$ H5 H5'
  subst e5
  ihave %a1 := optQpPmPropFz_agree _ _ _ $$ Hk Hk'
  ihave %a2 := qpPmSlotsFz_agree _ _ _ $$ Hs Hs'
  ipureintro; exact ⟨e0, e1, a1, e3, a2⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_qpPm [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF raxos.replica.src.ProposerMessage where
  cells l uf n := iprop(∃ c : QpPmC, qpPmCells l c ∗ ⌜c.uf = uf ∧ qpPmSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := qpPmCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    unfold qpPmSize
    rw [Ha.1, Ha.2.1, Ha.2.2.1, Ha.2.2.2.1, Ha.2.2.2.2, h1.1, h2.1]

theorem pbCells_qpPm [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raxos.replica.src.ProposerMessage l uf n =
      iprop(∃ c : QpPmC, qpPmCells l c ∗ ⌜c.uf = uf ∧ qpPmSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*ProposerMessage` holding exactly `c`.** -/
def qpPmRoC (l : Loc) (c : QpPmC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ qpPmSubs l c ∗ pbMsg raxos.replica.src.ProposerMessage l c.uf ∗
    ⌜ufWire qpPmSchema c.uf⌝)

instance qpPmRoC_persistent (l : Loc) (c : QpPmC) : Persistent (qpPmRoC (GF := GF) l c) := by
  unfold qpPmRoC; infer_instance

/-- The present `Proposal`'s size caches and the elements' fresh, for good. -/
def qpPmSubFresh (pk : Loc) (ps : List Loc) (c : QpPmC) : IProp GF :=
  iprop((match c.p with | none => True | some k => qpPmPropFresh pk k) ∗
    [∗list] p;k ∈ ps;c.slots, guardF (qpPmSlotSize k) (qpPmSlotFresh p k))

instance qpPmSubFresh_persistent (pk : Loc) (ps : List Loc) (c : QpPmC) :
    Persistent (qpPmSubFresh (GF := GF) pk ps c) := by
  unfold qpPmSubFresh
  rcases c with ⟨_, _, _ | _, _, _, _⟩ <;> simp only <;> infer_instance

/-- **The size caches of the frozen message, its `Proposal` and its elements fresh, for good** (`pbQpPmC`'s
`PbCodecOk` witness). -/
def qpPmFresh (l : Loc) (c : QpPmC) : IProp GF :=
  iprop(guardF (qpPmSize c) (pbFresh raxos.replica.src.ProposerMessage l c.uf (qpPmSize c)) ∗
    ∃ (pk : Loc) (ss : GoSlice) (ps : List Loc), l.[raxos.replica.src.ProposerMessage, go!"P"] ↦□ pk ∗
      l.[raxos.replica.src.ProposerMessage, go!"DecidedSlots"] ↦□ ss ∗ ss ↦*□ ps ∗ qpPmSubFresh pk ps c)

instance qpPmFresh_persistent (l : Loc) (c : QpPmC) : Persistent (qpPmFresh (GF := GF) l c) := by
  unfold qpPmFresh; infer_instance

open Iris.ProofMode in
theorem qpPmRoC_cells (l : Loc) (c : QpPmC) :
    qpPmRoC (GF := GF) l c ⊢ pbCells raxos.replica.src.ProposerMessage l c.uf (qpPmSize c) := by
  rw [pbCells_qpPm]
  unfold qpPmRoC qpPmSubs
  iintro ⟨-, ⟨%pk, %ss, %ps, #H0, #H1, #H2, #H3, #H4, #H5, #Hk, #Hs⟩, -, -⟩
  iexists c
  isplitl
  · unfold qpPmCells
    iexists pk, ss, ps
    iframe H0 H1 H2 H3 H4 H5
    isplitl
    · iapply optQpPmProp_fz; iexact Hk
    · iapply qpPmSlotsRoC_fz; iexact Hs
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*ProposerMessage` holding `c`**, its cache `sc`, its frozen `Proposal` at `pk`, its slice `ss` of
frozen elements `ps`. -/
def qpPmOwnP (l : Loc) (c : QpPmC) (sc : w32) (pk : Loc) (ss : GoSlice) (ps : List Loc) : IProp GF :=
  iprop(∃ v : raxos.replica.src.ProposerMessage, l ↦ v ∗
    ⌜v.Sender' = c.sender ∧ v.Index' = c.index ∧ v.P' = pk ∧ v.S' = c.s ∧ v.DecidedSlots' = ss ∧
      v.sizeCache' = sc ∧ ufWire qpPmSchema c.uf⌝ ∗
    optQpPmProp pk c.p ∗ (∃ ds, ss ↦*{ds} ps) ∗ ([∗list] p;k ∈ ps;c.slots, qpPmSlotRoC p k) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*ProposerMessage` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def qpPmOwnC (l : Loc) (c : QpPmC) : IProp GF :=
  iprop(∃ (sc : w32) (pk : Loc) (ss : GoSlice) (ps : List Loc), qpPmOwnP l c sc pk ss ps)

/-- An owned `*ProposerMessage` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def qpPmOwnFresh (l : Loc) (c : QpPmC) : IProp GF :=
  iprop(∃ (pk : Loc) (ss : GoSlice) (ps : List Loc),
    qpPmOwnP l c (cacheStore (qpPmSize c)) pk ss ps ∗ qpPmSubFresh pk ps c)

/-- Any owned `*ProposerMessage`. -/
def qpPmAny (l : Loc) : IProp GF := iprop(∃ v : raxos.replica.src.ProposerMessage, l ↦ v)

/-- **A `*ProposerMessage` at `l` holding `c` while it is decoded or merged into**, its `Proposal` and its elements
owned whole, its slice with its capacity. -/
def qpPmDecSt (l : Loc) (c : QpPmC) : IProp GF :=
  iprop(∃ v : raxos.replica.src.ProposerMessage,
    l ↦ v ∗ ⌜v.Sender' = c.sender ∧ v.Index' = c.index ∧ v.S' = c.s⌝ ∗ optQpPmPropDec v.P' c.p ∗
    (∃ ps : List Loc, v.DecidedSlots' ↦* ps ∗ ownSliceCap Loc v.DecidedSlots' (DFrac.own 1) ∗
      [∗list] p;k ∈ ps;c.slots, qpPmSlotDecSt p k) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its `Proposal` and its elements frozen**: the owned object. -/
theorem qpPmDecSt_freeze (l : Loc) (c : QpPmC) (hu : qpPmUfValid c) (E : CoPset) :
    qpPmDecSt (GF := GF) l c ⊢ |={E}=> qpPmOwnC l c := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  unfold qpPmDecSt qpPmOwnC qpPmOwnP
  iintro ⟨%v, Hl, %Ht, Hk, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩
  ihave Hk' : |={E}=> optQpPmProp (GF := GF) v.P' c.p $$ [Hk]
  · cases hk : c.p with
    | none => simp only [optQpPmPropDec, optQpPmProp]; iintro; iexact Hk
    | some k =>
      simp only [optQpPmPropDec, optQpPmProp]
      iapply (qpPmPropDecSt_freezeRo _ k (hu1 k hk) E)
      iexact Hk
  imod Hk' with Hk
  imod (qpPmSlotsDec_freeze ps E c.slots hu2) $$ Hks with Hks
  imodintro
  iexists v.sizeCache', v.P', v.DecidedSlots', ps, v
  iframe Hl Hk Hks
  isplitr
  · ipureintro; exact ⟨Ht.1, Ht.2.1, rfl, Ht.2.2, rfl, rfl, hu0⟩
  isplitl [Hps]
  · iexists (DFrac.own 1); iexact Hps
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem qpPmDecSt_any (l : Loc) (c : QpPmC) : qpPmDecSt (GF := GF) l c ⊢ qpPmAny l := by
  unfold qpPmDecSt qpPmAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **The store of a `ProposerMessage`**: the `int64`s, the `Proposal` a pointer to its own store
(`qpPmPropTree`) or nil, each element a pointer to its store. The unknown fields are not stored (a program's literal
cannot set them). -/
def qpPmTree (c : QpPmC) : VTree :=
  .strct raxos.replica.src.ProposerMessage.ty
    [(go!"Sender", go.int64), (go!"Index", go.int64),
     (go!"P", go.GoType.PointerType raxos.replica.src.ProposerMessage_Proposal.ty),
     (go!"S", go.int64),
     (go!"DecidedSlots", go.GoType.SliceType (go.GoType.PointerType raxos.replica.src.ProposerMessage_DecidedSlot.ty))]
    [.leaf #c.sender, .leaf #c.index, optQpPmPropTree c.p, .leaf #c.s,
     sliceTree (go.GoType.PointerType raxos.replica.src.ProposerMessage_DecidedSlot.ty)
      (c.slots.map fun k => .ptr raxos.replica.src.ProposerMessage_DecidedSlot.ty (qpPmSlotTree k))]

/-- The levels of a `ProposerMessage`: its own, the present `Proposal`'s (its own and its elements'), each
`DecidedSlot`'s. -/
def qpPmLevels (c : QpPmC) : List (FieldSchema × List w8) :=
  (qpPmSchema, c.uf) ::
    ((match c.p with | none => [] | some k => qpPmPropLevels k) ++ c.slots.map fun k => (qpPmSlotSchema, k.uf))

theorem qpPmLevels_valid (c : QpPmC) :
    (∀ p ∈ qpPmLevels c, ufWire p.1 p.2) ↔ qpPmUfValid c := by
  rcases c with ⟨_, _, _ | k, _, ks, u⟩
  · simp [qpPmLevels, qpPmUfValid, qpPmSlotUfValid]
  · have hk := qpPmPropLevels_valid k
    simp only [qpPmLevels, qpPmUfValid, qpPmSlotUfValid, List.forall_mem_cons, List.mem_append, List.mem_map,
      Option.some.injEq, forall_eq', ← hk]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨h0, fun p hp => h1 p (Or.inl hp), fun k' hk' => ?_⟩
      exact h1 _ (Or.inr ⟨k', hk', rfl⟩)
    · rintro ⟨h0, h1, h2⟩
      refine ⟨h0, fun p hp => ?_⟩
      rcases hp with hp | ⟨k', hk', rfl⟩
      · exact h1 p hp
      · exact h2 k' hk'

open Iris.ProofMode in
theorem qpPmRoC_valid (l : Loc) (c : QpPmC) : qpPmRoC (GF := GF) l c ⊢ ⌜qpPmUfValid c⌝ := by
  unfold qpPmRoC qpPmSubs
  iintro ⟨-, ⟨%pk, %ss, %ps, -, -, -, -, -, -, Hk, Hs⟩, -, %Hu⟩
  ihave %H1 : ⌜∀ k, c.p = some k → qpPmPropUfValid k⌝ $$ [Hk]
  · cases hk : c.p with
    | none => ipureintro; intro k e; cases e
    | some k =>
      simp only [optQpPmProp]
      ihave %H := qpPmPropRoC_valid _ k $$ Hk
      ipureintro; intro k' e; simp only [Option.some.injEq] at e; subst e; exact H
  ihave %H2 := qpPmSlotsRoC_valid ps c.slots $$ Hs
  ipureintro; exact ⟨Hu, H1, H2⟩

open Iris.ProofMode in
/-- **`ProposerMessage` at its wire content: the data** (no axiom). Its model is its content. -/
def pbQpPmM : PbModelC GF where
  ty := raxos.replica.src.ProposerMessage.ty
  M := QpPmC
  ro l m := iprop(∃ c, qpPmRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := qpPmMarshals m
  wire m bs := qpPmDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val raxos.replica.src.ProposerMessage))
  dec l m := iprop(∃ c, qpPmOwnC l c ∗ ⌜id c = m⌝)
  C := QpPmC
  roC := qpPmRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := qpPmLevels
  size := qpPmSize
  tree := qpPmTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := qpPmRoC_valid l c $$ H
    ipureintro
    exact (qpPmLevels_valid c).2 Hu
  decC := qpPmOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`ProposerMessage`'s encoder**: `qpPmEnc`, its `enc_ok` the round trip (a theorem: no axiom). -/
def pbQpPmC : PbTypeC GF where
  data := pbQpPmM
  encd := { enc := qpPmEnc
            enc_ok := fun c hm hu hs =>
              ⟨qpPmDecodeC_enc c ((qpPmLevels_valid c).1 hu) hm hs, qpPmEnc_length c⟩ }

/-- **`ProposerMessage`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbQpPmO : PbOwned (pbQpPmC (GF := GF)) where
  ownC := qpPmOwnC
  ownCFresh := qpPmOwnFresh
  anyC := qpPmAny

@[simp] theorem pbEncC_pbQpPmC (c : QpPmC) : pbEncC (pbQpPmC (GF := GF)) c = qpPmEnc c := rfl
@[simp] theorem pbQpPmC_ty : (pbQpPmC (GF := GF)).data.ty = raxos.replica.src.ProposerMessage.ty := rfl
@[simp] theorem pbQpPmC_roC : (pbQpPmC (GF := GF)).data.roC = qpPmRoC := rfl
@[simp] theorem pbQpPmC_size : (pbQpPmC (GF := GF)).data.size = qpPmSize := rfl
@[simp] theorem pbQpPmC_decC (l : Loc) (c : QpPmC) :
    (pbQpPmC (GF := GF)).data.decC l c = qpPmOwnC l c := rfl
@[simp] theorem pbQpPmC_blank (l : Loc) :
    (pbQpPmC (GF := GF)).data.blank l = iprop(l ↦ (zero_val raxos.replica.src.ProposerMessage)) := rfl
theorem pbQpPmC_marshals (c : QpPmC) :
    (pbQpPmC (GF := GF)).data.marshals ((pbQpPmC (GF := GF)).data.modelOf c) ↔ qpPmMarshals c := .rfl
theorem pbQpPmC_ufValid (c : QpPmC) :
    (pbQpPmC (GF := GF)).data.ufValid c ↔ qpPmUfValid c := qpPmLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with a frozen `Proposal` and frozen elements is an owned `ProposerMessage`** (`ownC`'s intro
law, as `qpRrOwnC_intro` and `qpDecsOwnC_intro`): a sender builds its messages so, their `P` and `DecidedSlots`
frozen first. -/
theorem qpPmOwnC_intro (l : Loc) (v : raxos.replica.src.ProposerMessage) (op : Option QpPmPropC)
    (ps : List Loc) (ks : List QpPmSlotC) (ds du : DFrac) (uf : List w8) (hu : ufWire qpPmSchema uf) :
    l ↦ v ∗ optQpPmProp v.P' op ∗ v.DecidedSlots' ↦*{ds} ps ∗ ([∗list] p;k ∈ ps;ks, qpPmSlotRoC p k) ∗
      v.unknownFields' ↦*{du} uf ⊢
      qpPmOwnC (GF := GF) l ⟨v.Sender', v.Index', op, v.S', ks, uf⟩ := by
  iintro ⟨Hl, Hk, Hps, Hks, Hu⟩
  unfold qpPmOwnC qpPmOwnP
  iexists v.sizeCache', v.P', v.DecidedSlots', ps, v
  iframe Hl Hk Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hu⟩
  isplitl [Hps]
  · iexists ds; iexact Hps
  iexists du; iexact Hu

end defs2

end QpxPb
end EtcdGrove
end Perennial
