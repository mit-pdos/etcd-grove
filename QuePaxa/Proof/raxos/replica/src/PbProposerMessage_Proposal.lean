/-
**`raxos.replica.src.ProposerMessage_Proposal` as a protobuf message type at its wire content** (#37 S4 QuePaxa,
2026-12-04, pb37-h-qpx4; `PbRecorderResponse_Proposal.lean`'s scalars and strings with `PbDecideResponse.lean`'s
repeated message field, its elements `ProposerMessage_ClientBatch`es, each holding `SingleMessage`s of its own):
its frozen, owned and decoded objects, its `PbModelC` data (its model its content), encoder and `PbTypeC` instance
`pbQpPmPropC`, and its owned predicates `pbQpPmPropO` (`PbOwned`). Not registered (`pbModelOf`); `PbCodecOk
pbQpPmPropC` and `PbOwnedOk pbQpPmPropC pbQpPmPropO` are proved (`PbProposerMessage_ProposalCodecOk.lean`). A
content **marshals** iff every element of `Ids` is valid UTF-8 and every element of `ClientBatches` marshals (its
`Id` and its messages valid UTF-8): `qpPmPropMarshals`.

The elements of `ClientBatches` are always **frozen** (`qpPmBatchRoC`), in the frozen message and in the owned one
alike; the decoder and `Clone` freeze the elements they build before handing the message out.

- **The carrier**: the level's visible fields `↦□` (the scalars, `Ids`, `ClientBatches`), the strings `↦*□`, the
  element pointers `↦*□`, each element's frozen fields (`qpPmBatchFz`): timeless, and two carriers agree
  structurally.
- **The witness** `qpPmPropFresh l c`: the level's flag and every element's (`qpPmPropSubFresh`).
- **Owned** (`qpPmPropOwnP l c sc ss ps`): the struct at `1`, its `Ids` and unknown fields at some fractions, its
  slice `ss` holding the element pointers `ps` at some fraction (frozen elements).
- **Decoded** (`qpPmPropDecSt`): the struct and every element owned whole (`qpPmBatchDecSt`), the slices owned
  with their capacities (the decoder appends to them).
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_ProposalWire
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_ClientBatch
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSizeGuard

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

instance [GooseExts] [GoGlobalContext] : PbGoType raxos.replica.src.ProposerMessage_Proposal :=
  ⟨raxos.replica.src.ProposerMessage_Proposal.ty⟩

theorem pbSchemaOf_qpPmBatch [GooseExts] [GoGlobalContext] :
    pbSchemaOf raxos.replica.src.ProposerMessage_ClientBatch.ty = [] := by
  unfold pbSchemaOf raxos.replica.src.ProposerMessage_ClientBatch.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-! ### A `ProposerMessage_ClientBatch` element (as `Decisions`' slot elements, the element holding frozen
`SingleMessage`s of its own) -/

/-- **A `ProposerMessage_ClientBatch`'s frozen fields, its elements' frozen fields and its unknown fields** (its
frozen object without the hidden-field invariants: timeless, what the parent's carrier holds). -/
def qpPmBatchFz (p : Loc) (k : QpPmBatchC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ qpPmBatchCells p k ∗
    ∃ us : GoSlice, p.[raxos.replica.src.ProposerMessage_ClientBatch, go!"unknownFields"] ↦□ us ∗ us ↦*□ k.uf)

open Iris.ProofMode in
theorem qpPmBatchRoC_fz (p : Loc) (k : QpPmBatchC) : qpPmBatchRoC (GF := GF) p k ⊢ qpPmBatchFz p k := by
  unfold qpPmBatchRoC qpPmBatchFz pbMsg qpPmBatchSubs qpPmBatchCells
  iintro ⟨%Hp, ⟨%ss, %ps, #H1, #H2, #H3, #H4, #Hk⟩, ⟨-, ⟨%us, #HU, #HUs⟩, -⟩, -⟩
  isplitr
  · ipureintro; exact Hp
  isplitr
  · iexists ss, ps
    iframe H1 H2 H3 H4
    iapply qpPmSinglesRoC_fz; iexact Hk
  iexists us
  isplitr
  · iexact HU
  iexact HUs

open Iris.ProofMode in
/-- **A decoded `ProposerMessage_ClientBatch`, frozen**: its `SingleMessage`s frozen first
(`qpPmSinglesDec_freeze`), then its fields persisted and its invariant allocated. -/
theorem qpPmBatchDecSt_freezeRo (l : Loc) (c : QpPmBatchC) (hu : qpPmBatchUfValid c) (E : CoPset) :
    qpPmBatchDecSt (GF := GF) l c ⊢ |={E}=> qpPmBatchRoC l c := by
  obtain ⟨hu0, hu2⟩ := hu
  unfold qpPmBatchDecSt qpPmBatchRoC qpPmBatchSubs
  iintro ⟨%v, Hl, %Hv, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩
  imod (qpPmSinglesDec_freeze ps E c.msgs hu2) $$ Hks with #Hks
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc, us, a1, ms, a3⟩
  simp only at Hv ⊢
  obtain ⟨h1, h3⟩ := Hv
  subst h1 h3
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Sender with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Messages with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Id with #H3
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imod pbMsg_alloc raxos.replica.src.ProposerMessage_ClientBatch l st sc us c.uf E
    (by show ufWire (pbSchemaOf raxos.replica.src.ProposerMessage_ClientBatch.ty) c.uf
        rw [pbSchemaOf_qpPmBatch]; exact qpUfWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists ms, ps
    iframe H1 H2 H3 Hps Hks
  isplitr
  · iexact Hpb
  ipureintro; exact hu0

/-! ### Lists of `ProposerMessage_ClientBatch`es -/

instance qpPmBatchFz_persistent (p : Loc) (k : QpPmBatchC) : Persistent (qpPmBatchFz (GF := GF) p k) := by
  unfold qpPmBatchFz; infer_instance

instance qpPmBatchFz_timeless (p : Loc) (k : QpPmBatchC) : Timeless (qpPmBatchFz (GF := GF) p k) := by
  unfold qpPmBatchFz; infer_instance

open Iris.ProofMode in
theorem qpPmBatchFz_agree (p : Loc) (k1 k2 : QpPmBatchC) : qpPmBatchFz (GF := GF) p k1 ⊢ qpPmBatchFz p k2 -∗ ⌜k1 = k2⌝ := by
  unfold qpPmBatchFz
  iintro ⟨-, H1, %us, HU, HUs⟩ ⟨-, H2, %us', HU', HUs'⟩
  ihave %Ha := qpPmBatchCells_agree _ k1 k2 $$ H1 H2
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
theorem qpPmBatchesFz_agree (ps : List Loc) : ∀ ks1 ks2 : List QpPmBatchC,
    ([∗list] p;k ∈ ps;ks1, qpPmBatchFz (GF := GF) p k) ⊢ ([∗list] p;k ∈ ps;ks2, qpPmBatchFz p k) -∗ ⌜ks1 = ks2⌝ := by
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
    ihave %a := qpPmBatchFz_agree p k1 k2 $$ H1 H2
    ihave %b := ih ks1' ks2' $$ H1s H2s
    ipureintro; subst e1 e2 a b; rfl

open Iris.ProofMode in
/-- Frozen elements give their frozen fields. -/
theorem qpPmBatchesRoC_fz (ps : List Loc) (ks : List QpPmBatchC) :
    ([∗list] p;k ∈ ps;ks, qpPmBatchRoC (GF := GF) p k) ⊢ [∗list] p;k ∈ ps;ks, qpPmBatchFz p k := by
  apply BigSepL2.bigSepL2_mono
  intro _ p k _ _
  exact qpPmBatchRoC_fz p k

open Iris.ProofMode in
/-- Frozen elements' unknown fields, at every level, are valid. -/
theorem qpPmBatchesRoC_valid (ps : List Loc) : ∀ ks : List QpPmBatchC,
    ([∗list] p;k ∈ ps;ks, qpPmBatchRoC (GF := GF) p k) ⊢ ⌜∀ k ∈ ks, qpPmBatchUfValid k⌝ := by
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
    ihave %Hu := qpPmBatchRoC_valid p k $$ H1
    ipureintro; subst e
    intro k' hk'
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact Hu
    · exact a k' hk'

open Iris.ProofMode in
/-- **Decoded elements frozen** (an update, as `qpPmBatchDecSt_freezeRo`). -/
theorem qpPmBatchesDec_freeze (ps : List Loc) (E : CoPset) : ∀ ks : List QpPmBatchC, (∀ k ∈ ks, qpPmBatchUfValid k) →
    ([∗list] p;k ∈ ps;ks, qpPmBatchDecSt (GF := GF) p k) ⊢ |={E}=> [∗list] p;k ∈ ps;ks, qpPmBatchRoC p k := by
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
    imod (qpPmBatchDecSt_freezeRo p k (hu k (List.mem_cons_self ..)) E) $$ H1 with H1
    imod (ih ks' (fun k' hk' => hu k' (List.mem_cons_of_mem _ hk'))) $$ Hs with Hs
    imodintro
    iapply BigSepL2.bigSepL2_cons.2
    iframe

/-! ### The carrier -/

/-- **A `*ProposerMessage_Proposal`'s scalar fields and `Ids` at `dq`**: the scalars `c`'s, the `Ids` slice `s1`. -/
def qpPmPropFields (l : Loc) (dq : DFrac) (s1 : GoSlice) (c : QpPmPropC) : IProp GF :=
  iprop(l.[raxos.replica.src.ProposerMessage_Proposal, go!"Priority"] ↦{dq} c.priority ∗
    l.[raxos.replica.src.ProposerMessage_Proposal, go!"ProposerId"] ↦{dq} c.proposerId ∗
    l.[raxos.replica.src.ProposerMessage_Proposal, go!"ThreadId"] ↦{dq} c.threadId ∗
    l.[raxos.replica.src.ProposerMessage_Proposal, go!"Ids"] ↦{dq} s1)

instance qpPmPropFields_persistent (l : Loc) (s1 : GoSlice) (c : QpPmPropC) :
    Persistent (qpPmPropFields (GF := GF) l DFrac.discard s1 c) := by
  unfold qpPmPropFields; infer_instance

/-- **The level's visible fields frozen, with its elements' frozen fields** (the carrier). -/
def qpPmPropCells (l : Loc) (c : QpPmPropC) : IProp GF :=
  iprop(∃ (s1 ss : GoSlice) (ps : List Loc), qpPmPropFields l DFrac.discard s1 c ∗ s1 ↦*□ c.ids ∗
    l.[raxos.replica.src.ProposerMessage_Proposal, go!"ClientBatches"] ↦□ ss ∗ ss ↦*□ ps ∗
    [∗list] p;k ∈ ps;c.batches, qpPmBatchFz p k)

/-- **The level's visible fields frozen, with its frozen elements.** -/
def qpPmPropSubs (l : Loc) (c : QpPmPropC) : IProp GF :=
  iprop(∃ (s1 ss : GoSlice) (ps : List Loc), qpPmPropFields l DFrac.discard s1 c ∗ s1 ↦*□ c.ids ∗
    l.[raxos.replica.src.ProposerMessage_Proposal, go!"ClientBatches"] ↦□ ss ∗ ss ↦*□ ps ∗
    [∗list] p;k ∈ ps;c.batches, qpPmBatchRoC p k)

instance qpPmPropCells_persistent (l : Loc) (c : QpPmPropC) :
    Persistent (qpPmPropCells (GF := GF) l c) := by
  unfold qpPmPropCells; infer_instance

instance qpPmPropSubs_persistent (l : Loc) (c : QpPmPropC) :
    Persistent (qpPmPropSubs (GF := GF) l c) := by
  unfold qpPmPropSubs; infer_instance

instance qpPmPropCells_timeless (l : Loc) (c : QpPmPropC) :
    Timeless (qpPmPropCells (GF := GF) l c) := by
  unfold qpPmPropCells qpPmPropFields; infer_instance

open Iris.ProofMode in
theorem qpPmPropCells_agree (l : Loc) (c1 c2 : QpPmPropC) :
    qpPmPropCells (GF := GF) l c1 ⊢ qpPmPropCells l c2 -∗
      ⌜c1.priority = c2.priority ∧ c1.proposerId = c2.proposerId ∧ c1.threadId = c2.threadId ∧
        c1.ids = c2.ids ∧ c1.batches = c2.batches⌝ := by
  unfold qpPmPropCells qpPmPropFields
  iintro ⟨%s1, %ss, %ps, ⟨HF1, HF2, HF3, HF4⟩, HB1, H3, H4, Hk⟩
    ⟨%s1', %ss', %ps', ⟨HF1', HF2', HF3', HF4'⟩, HB1', H3', H4', Hk'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HF1 HF1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HF2 HF2'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HF3 HF3'
  ihave %h4 := typedPointsto_agree_wand _ _ _ _ _ $$ HF4 HF4'
  subst h4
  ihave %e1 := ownSlice_agree _ _ _ _ _ $$ HB1 HB1'
  ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  subst e3
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ H4 H4'
  subst e4
  ihave %a2 := qpPmBatchesFz_agree _ _ _ $$ Hk Hk'
  ipureintro; exact ⟨h1, h2, h3, e1, a2⟩

theorem qpPmPropSize_congr (c1 c2 : QpPmPropC)
    (h : c1.priority = c2.priority ∧ c1.proposerId = c2.proposerId ∧ c1.threadId = c2.threadId ∧
      c1.ids = c2.ids ∧ c1.batches = c2.batches) (hu : c1.uf = c2.uf) :
    qpPmPropSize c1 = qpPmPropSize c2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold qpPmPropSize
  rw [h1, h2, h3, h4, h5, hu]

end defs

open Iris.ProofMode in
instance pbLevelCells_qpPmProp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF raxos.replica.src.ProposerMessage_Proposal where
  cells l uf n := iprop(∃ c : QpPmPropC, qpPmPropCells l c ∗ ⌜c.uf = uf ∧ qpPmPropSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := qpPmPropCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    exact qpPmPropSize_congr c1 c2 Ha (by rw [h1.1, h2.1])

theorem pbCells_qpPmProp [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) raxos.replica.src.ProposerMessage_Proposal l uf n =
      iprop(∃ c : QpPmPropC, qpPmPropCells l c ∗ ⌜c.uf = uf ∧ qpPmPropSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen `*ProposerMessage_Proposal` holding exactly `c`.** -/
def qpPmPropRoC (l : Loc) (c : QpPmPropC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ qpPmPropSubs l c ∗ pbMsg raxos.replica.src.ProposerMessage_Proposal l c.uf ∗
    ⌜ufWire qpPmPropSchema c.uf⌝)

instance qpPmPropRoC_persistent (l : Loc) (c : QpPmPropC) :
    Persistent (qpPmPropRoC (GF := GF) l c) := by
  unfold qpPmPropRoC; infer_instance

/-- The elements' size caches fresh, for good. -/
def qpPmPropSubFresh (ps : List Loc) (c : QpPmPropC) : IProp GF :=
  iprop([∗list] p;k ∈ ps;c.batches, guardF (qpPmBatchSize k) (qpPmBatchFresh p k))

instance qpPmPropSubFresh_persistent (ps : List Loc) (c : QpPmPropC) :
    Persistent (qpPmPropSubFresh (GF := GF) ps c) := by
  unfold qpPmPropSubFresh; infer_instance

/-- **The size caches of the frozen message and its elements fresh, for good** (`pbQpPmPropC`'s `PbCodecOk`
witness). -/
def qpPmPropFresh (l : Loc) (c : QpPmPropC) : IProp GF :=
  iprop(guardF (qpPmPropSize c) (pbFresh raxos.replica.src.ProposerMessage_Proposal l c.uf (qpPmPropSize c)) ∗
    ∃ (ss : GoSlice) (ps : List Loc), l.[raxos.replica.src.ProposerMessage_Proposal, go!"ClientBatches"] ↦□ ss ∗
      ss ↦*□ ps ∗ qpPmPropSubFresh ps c)

instance qpPmPropFresh_persistent (l : Loc) (c : QpPmPropC) :
    Persistent (qpPmPropFresh (GF := GF) l c) := by
  unfold qpPmPropFresh; infer_instance

open Iris.ProofMode in
theorem qpPmPropRoC_cells (l : Loc) (c : QpPmPropC) :
    qpPmPropRoC (GF := GF) l c ⊢
      pbCells raxos.replica.src.ProposerMessage_Proposal l c.uf (qpPmPropSize c) := by
  rw [pbCells_qpPmProp]
  unfold qpPmPropRoC qpPmPropSubs
  iintro ⟨-, ⟨%s1, %ss, %ps, #Hf, #HB1, #H3, #H4, #Hk⟩, -, -⟩
  iexists c
  isplitl
  · unfold qpPmPropCells
    iexists s1, ss, ps
    iframe Hf HB1 H3 H4
    iapply qpPmBatchesRoC_fz; iexact Hk
  ipureintro; exact ⟨rfl, rfl⟩

/-- **An owned `*ProposerMessage_Proposal` holding `c`**, its cache `sc`, its slice `ss` of frozen elements `ps`. -/
def qpPmPropOwnP (l : Loc) (c : QpPmPropC) (sc : w32) (ss : GoSlice) (ps : List Loc) : IProp GF :=
  iprop(∃ v : raxos.replica.src.ProposerMessage_Proposal, l ↦ v ∗
    ⌜v.ClientBatches' = ss ∧ v.sizeCache' = sc ∧ ufWire qpPmPropSchema c.uf⌝ ∗
    ⌜v.Priority' = c.priority ∧ v.ProposerId' = c.proposerId ∧ v.ThreadId' = c.threadId⌝ ∗
    (∃ d, v.Ids' ↦*{d} c.ids) ∗
    (∃ ds, ss ↦*{ds} ps) ∗ ([∗list] p;k ∈ ps;c.batches, qpPmBatchRoC p k) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*ProposerMessage_Proposal` holding `c` (`PbOwned`'s `ownC`, and the decoded object). -/
def qpPmPropOwnC (l : Loc) (c : QpPmPropC) : IProp GF :=
  iprop(∃ (sc : w32) (ss : GoSlice) (ps : List Loc), qpPmPropOwnP l c sc ss ps)

/-- An owned `*ProposerMessage_Proposal` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def qpPmPropOwnFresh (l : Loc) (c : QpPmPropC) : IProp GF :=
  iprop(∃ (ss : GoSlice) (ps : List Loc),
      qpPmPropOwnP l c (cacheStore (qpPmPropSize c)) ss ps ∗ qpPmPropSubFresh ps c)

/-- Any owned `*ProposerMessage_Proposal`. -/
def qpPmPropAny (l : Loc) : IProp GF := iprop(∃ v : raxos.replica.src.ProposerMessage_Proposal, l ↦ v)

/-- **A `*ProposerMessage_Proposal` at `l` holding `c` while it is decoded or merged into**, its elements and its
slices owned. -/
def qpPmPropDecSt (l : Loc) (c : QpPmPropC) : IProp GF :=
  iprop(∃ v : raxos.replica.src.ProposerMessage_Proposal,
    l ↦ v ∗ ⌜v.Priority' = c.priority ∧ v.ProposerId' = c.proposerId ∧ v.ThreadId' = c.threadId⌝ ∗
    v.Ids' ↦* c.ids ∗ ownSliceCap GoString v.Ids' (DFrac.own 1) ∗
    (∃ ps : List Loc, v.ClientBatches' ↦* ps ∗ ownSliceCap Loc v.ClientBatches' (DFrac.own 1) ∗
      [∗list] p;k ∈ ps;c.batches, qpPmBatchDecSt p k) ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message, its elements frozen**: the owned object. -/
theorem qpPmPropDecSt_freeze (l : Loc) (c : QpPmPropC) (hu : qpPmPropUfValid c) (E : CoPset) :
    qpPmPropDecSt (GF := GF) l c ⊢ |={E}=> qpPmPropOwnC l c := by
  obtain ⟨hu0, hu2⟩ := hu
  unfold qpPmPropDecSt qpPmPropOwnC qpPmPropOwnP
  iintro ⟨%v, Hl, %Hs, HB1, -, ⟨%ps, Hps, -, Hks⟩, HUs, -⟩
  imod (qpPmBatchesDec_freeze ps E c.batches hu2) $$ Hks with Hks
  imodintro
  iexists v.sizeCache', v.ClientBatches', ps, v
  iframe Hl Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu0⟩
  isplitr
  · ipureintro; exact Hs
  isplitl [HB1]
  · iexists (DFrac.own 1); iexact HB1
  isplitl [Hps]
  · iexists (DFrac.own 1); iexact Hps
  iexists (DFrac.own 1); iexact HUs

open Iris.ProofMode in
theorem qpPmPropDecSt_any (l : Loc) (c : QpPmPropC) :
    qpPmPropDecSt (GF := GF) l c ⊢ qpPmPropAny l := by
  unfold qpPmPropDecSt qpPmPropAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

/-- **The store of a `ProposerMessage_Proposal`** (`Store.lean`): the strings a fresh slice, `nil` if none; each
element a pointer to its store. The unknown fields are not stored. -/
def qpPmPropTree (m : QpPmPropC) : VTree :=
  .strct raxos.replica.src.ProposerMessage_Proposal.ty
    [(go!"Priority", go.int64), (go!"ProposerId", go.int64), (go!"ThreadId", go.int64),
     (go!"Ids", go.GoType.SliceType go.string),
     (go!"ClientBatches", go.GoType.SliceType (go.GoType.PointerType raxos.replica.src.ProposerMessage_ClientBatch.ty))]
    [.leaf #m.priority, .leaf #m.proposerId, .leaf #m.threadId, bytesTree go.string m.ids,
     sliceTree (go.GoType.PointerType raxos.replica.src.ProposerMessage_ClientBatch.ty)
      (m.batches.map fun k => .ptr raxos.replica.src.ProposerMessage_ClientBatch.ty (qpPmBatchTree k))]

/-- The levels of a `ProposerMessage_Proposal`: its own, each element's. -/
def qpPmPropLevels (c : QpPmPropC) : List (FieldSchema × List w8) :=
  (qpPmPropSchema, c.uf) :: c.batches.flatMap qpPmBatchLevels

theorem qpPmPropLevels_valid (c : QpPmPropC) :
    (∀ p ∈ qpPmPropLevels c, ufWire p.1 p.2) ↔ qpPmPropUfValid c := by
  rcases c with ⟨x, y, z, ids, ks, u⟩
  simp only [qpPmPropLevels, qpPmPropUfValid, List.forall_mem_cons, ← qpPmBatchLevels_valid]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0, fun k hk p hp => h1 p (List.mem_flatMap.2 ⟨k, hk, hp⟩)⟩
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun p hp => ?_⟩
    obtain ⟨k, hk, hp⟩ := List.mem_flatMap.1 hp
    exact h1 k hk p hp

open Iris.ProofMode in
theorem qpPmPropRoC_valid (l : Loc) (c : QpPmPropC) :
    qpPmPropRoC (GF := GF) l c ⊢ ⌜qpPmPropUfValid c⌝ := by
  unfold qpPmPropRoC qpPmPropSubs
  iintro ⟨-, ⟨%s1, %ss, %ps, -, -, -, -, Hk⟩, -, %Hu⟩
  ihave %H2 := qpPmBatchesRoC_valid ps c.batches $$ Hk
  ipureintro; exact ⟨Hu, H2⟩

open Iris.ProofMode in
/-- **`ProposerMessage_Proposal` at its wire content: the data** (no axiom). Its model is its content. -/
def pbQpPmPropM : PbModelC GF where
  ty := raxos.replica.src.ProposerMessage_Proposal.ty
  M := QpPmPropC
  ro l m := iprop(∃ c, qpPmPropRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals m := qpPmPropMarshals m
  wire m bs := qpPmPropDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val raxos.replica.src.ProposerMessage_Proposal))
  dec l m := iprop(∃ c, qpPmPropOwnC l c ∗ ⌜id c = m⌝)
  C := QpPmPropC
  roC := qpPmPropRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := qpPmPropLevels
  size := qpPmPropSize
  tree := qpPmPropTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := qpPmPropRoC_valid l c $$ H
    ipureintro
    exact (qpPmPropLevels_valid c).2 Hu
  decC := qpPmPropOwnC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`ProposerMessage_Proposal`'s encoder**: `qpPmPropEnc`, its `enc_ok` the round trip (a theorem). -/
def pbQpPmPropC : PbTypeC GF where
  data := pbQpPmPropM
  encd := { enc := qpPmPropEnc
            enc_ok := fun c hm hu hs =>
              ⟨qpPmPropDecodeC_enc c ((qpPmPropLevels_valid c).1 hu) hm hs, qpPmPropEnc_length c⟩ }

/-- **`ProposerMessage_Proposal`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbQpPmPropO : PbOwned (pbQpPmPropC (GF := GF)) where
  ownC := qpPmPropOwnC
  ownCFresh := qpPmPropOwnFresh
  anyC := qpPmPropAny

@[simp] theorem pbEncC_pbQpPmPropC (c : QpPmPropC) :
    pbEncC (pbQpPmPropC (GF := GF)) c = qpPmPropEnc c := rfl
@[simp] theorem pbQpPmPropC_ty :
    (pbQpPmPropC (GF := GF)).data.ty = raxos.replica.src.ProposerMessage_Proposal.ty := rfl
@[simp] theorem pbQpPmPropC_roC : (pbQpPmPropC (GF := GF)).data.roC = qpPmPropRoC := rfl
@[simp] theorem pbQpPmPropC_size : (pbQpPmPropC (GF := GF)).data.size = qpPmPropSize := rfl
@[simp] theorem pbQpPmPropC_decC (l : Loc) (c : QpPmPropC) :
    (pbQpPmPropC (GF := GF)).data.decC l c = qpPmPropOwnC l c := rfl
@[simp] theorem pbQpPmPropC_blank (l : Loc) :
    (pbQpPmPropC (GF := GF)).data.blank l = iprop(l ↦ (zero_val raxos.replica.src.ProposerMessage_Proposal)) := rfl
theorem pbQpPmPropC_marshals (c : QpPmPropC) :
    (pbQpPmPropC (GF := GF)).data.marshals ((pbQpPmPropC (GF := GF)).data.modelOf c) ↔ qpPmPropMarshals c := .rfl
theorem pbQpPmPropC_ufValid (c : QpPmPropC) :
    (pbQpPmPropC (GF := GF)).data.ufValid c ↔ qpPmPropUfValid c := qpPmPropLevels_valid c

open Iris.ProofMode in
/-- **A struct literal with frozen elements is an owned `ProposerMessage_Proposal`** (`ownC`'s intro law): the
elements of its `ClientBatches` frozen first; its `Ids` and unknown fields at any fractions (a literal's unknown
fields are nil: `ownSlice_nil`), the unknown fields valid (`[]` always is). -/
theorem qpPmPropOwnC_intro (l : Loc) (v : raxos.replica.src.ProposerMessage_Proposal)
    (ids : List (List w8)) (ps : List Loc) (ks : List QpPmBatchC) (d1 ds du : DFrac) (uf : List w8)
    (hu : ufWire qpPmPropSchema uf) :
    l ↦ v ∗ v.Ids' ↦*{d1} ids ∗ v.ClientBatches' ↦*{ds} ps ∗ ([∗list] p;k ∈ ps;ks, qpPmBatchRoC p k) ∗
      v.unknownFields' ↦*{du} uf ⊢
      qpPmPropOwnC (GF := GF) l ⟨v.Priority', v.ProposerId', v.ThreadId', ids, ks, uf⟩ := by
  iintro ⟨Hl, HB1, Hps, Hks, Hu⟩
  unfold qpPmPropOwnC qpPmPropOwnP
  iexists v.sizeCache', v.ClientBatches', ps, v
  iframe Hl Hks
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu⟩
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl⟩
  isplitl [HB1]
  · iexists d1; iexact HB1
  isplitl [Hps]
  · iexists ds; iexact Hps
  iexists du; iexact Hu

open Iris.ProofMode in
theorem qpPmPropOwnC_any (l : Loc) (c : QpPmPropC) : qpPmPropOwnC (GF := GF) l c ⊢ qpPmPropAny l := by
  unfold qpPmPropOwnC qpPmPropOwnP qpPmPropAny
  iintro ⟨%sc, %ss, %ps, %v, Hl, -⟩
  iexists v; iexact Hl

end defs2

end QpxPb
end EtcdGrove
end Perennial
