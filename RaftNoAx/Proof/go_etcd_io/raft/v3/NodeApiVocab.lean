-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/NodeApiVocab.lean` (etc/copy-part.py; rerun it, do not edit).
/-
# Raft's node API over an abstract log: the pure vocabulary (2026-10-27)

The records and pure definitions the node API (`InvNode.lean`, the specs) is stated in, which its
implementation (`InvApi.lean`) shares: an entry of the committed log as a client sees it
(`LogEntry`), the fillers and the requested entries (`opsOf`), the bootstrap log (`BootLog`), the
state of a node's `Ready` loop (`NodeDriverState`), a `Ready`'s committed entries
(`committedEntriesAt`). Moved out of the draft unchanged, in its namespace.
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeCtx
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvMemstorage
public import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.CommitWit
public import RaftNoAx.Proof.go_etcd_io.raft.v3.ApiVocab
public import RaftNoAx.Proof.go_etcd_io.raft.v3.NodeApiVocabCore

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- An entry of the committed log as a client sees it. Its index is its position (the `i`-th entry,
from 0, has index `i + 1`). -/
structure LogEntry where
  term : w64
  type : raftpb.EntryType
  data : List w8

/-- The Go record of the entry at index `idx`. -/
def LogEntry.toEntryM (idx : w64) (e : LogEntry) : EntryM := ⟨e.term, idx, e.type, e.data⟩

/-- A raft entry as a client sees it: its index dropped. -/
def LogEntry.ofEntryM (e : EntryM) : LogEntry := ⟨e.Term', e.Type', e.Data'⟩

/-- A raft log as a client sees it (the committed log up to a snapshot, `SnapLoan.dlv`). -/
def strip (L : List EntryM) : List LogEntry := L.map LogEntry.ofEntryM

/-- **A filler**: an empty normal entry. Raft appends these itself: a new leader's entry
(`raft.go:961`), the entry in place of a conf change it refuses (`raft.go:1341`). A client's empty
proposal looks the same, so it is a filler too: an operation must be encoded as non-empty bytes to
take effect as one. (2026-10-27: until then also an empty `ConfChangeV2`, now `isEmptyV2`.) -/
def LogEntry.isFiller (e : LogEntry) : Prop :=
  e.data = [] ∧ e.type = W32 0

instance (e : LogEntry) : Decidable e.isFiller := by unfold LogEntry.isFiller; infer_instance

/-- **A filler is a normal entry** (`EntryNormal`): what etcd's apply loop needs, which panics on an
entry of type `EntryConfChangeV2`. (2026-10-27, in place of the server port's `noConfChangeV2`.) -/
theorem LogEntry.isFiller_normal (e : LogEntry) (h : e.isFiller) : e.type = W32 0 := h.2

/-- **An empty `ConfChangeV2`** (2026-10-29, stage U5): raft's automatic leave of a joint
configuration (`raft.go:742-763`, `confChangeToMsg(nil)`), which no client proposed, has these bytes;
so has a client's explicit `ConfChangeV2{}`, its leave. Either is a leave, committed only where the
configuration in force is joint (`committed_emptyV2_joint`), and neither is a client operation:
`opsOf` leaves it out. -/
def LogEntry.isEmptyV2 (e : LogEntry) : Prop :=
  e.data = [] ∧ e.type = W32 2

instance (e : LogEntry) : Decidable e.isEmptyV2 := by unfold LogEntry.isEmptyV2; infer_instance

/-- **The requested entries** of a log: everything but its fillers and its empty `ConfChangeV2`s
(2026-10-29, stage U5: until then only the fillers were left out). -/
def opsOf (l : List LogEntry) : List LogEntry :=
  l.filter fun e => !decide e.isFiller && !decide e.isEmptyV2

/-- With no entry of type `EntryConfChangeV2` (`2`), the requested entries are the non-fillers. -/
theorem opsOf_noType2 (l : List LogEntry) (h : ∀ e ∈ l, e.type ≠ W32 2) :
    opsOf l = l.filter fun e => !decide e.isFiller := by
  unfold opsOf
  apply List.filter_congr
  intro e he
  have : ¬ e.isEmptyV2 := fun h' => h e he h'.2
  simp [this]

/-- The bootstrap log: a `ConfChangeAddNode` of each peer, its context `ctx`, at term 1, as
`MarshalConfChange` encodes it (`bs`). -/
def BootLog (ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry) : Prop :=
  boot.length = ps.length ∧ (boot.length : Int) < 2 ^ 61 ∧
  ∀ (k : Nat) (e : LogEntry), boot[k]? = some e →
    ∃ id ctx, ps[k]? = some id ∧ ctxs[k]? = some ctx ∧ e.term = W64 1 ∧ e.type = W32 1 ∧
      -- `Bootstrap`'s `ConfChange{Type: ConfChangeAddNode, NodeID: id, Context: ctx}`
      MarshalsConfChange (some (.v1 ⟨W32 0, id, ctx, W64 0⟩)) e.data

/-- (keepfix (c), F2', 2026-11-27) A bootstrap log of a non-empty member list is non-empty: with
`cluster_alloc_bootG`'s `γ.bootLen = boot.length`, a cluster's `0 < γ.bootLen`
(`nodeDriver_hardStateTerm`'s premise). -/
theorem BootLog_length_pos (ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry) :
    BootLog ps ctxs boot → ps ≠ [] → 0 < boot.length := by
  intro ⟨h, _, _⟩ hne
  rw [h]; exact List.length_pos_iff.mpr hne

/-- The Go entries of the log entries `l`, at the indices after `base`. -/
def LogEntry.toEntries (l : List LogEntry) (base : Nat) : List EntryM :=
  l.mapIdx fun i e => e.toEntryM (W64 (base + i + 1))

/-- The state of a node's `Ready` loop. -/
structure NodeDriverState where
  /-- the node's storage (fixed: the `Storage` it was started with), which a `Ready` hands the
  driver entries for, and `Advance` takes the receipt of -/
  storage : Storage
  /-- the committed log delivered so far (fillers included); after a `Ready` with a snapshot, the
  committed log up to the snapshot -/
  delivered : List LogEntry
  /-- the hard state last handed out -/
  hardState : HardStateM
  /-- while a `Ready` is being handled (between receiving it and `Advance`): its entries to persist,
  and its snapshot's loan, if it has one (the storage contract's vocabulary: `readyOut`,
  `advReceipt`) -/
  handling : Option (List EntryM × Option SnapLoan)
  /-- (2026-11-01, durability stage I-8) the storage's key (fixed: the ghost name raft chose at
  the attach, `restartStorage`'s continuation), which the storage bounds `nodeAppliedLb` and
  `nodeCommitLb` are keyed by -/
  key : GName
  /-- (2026-11-01, durability stage I-8) the durable state the node's next batch starts from: the
  client's `raftState` once it entered every batch handed out so far -/
  durable : RaftState
  /-- (2026-11-01, durability stage I-8) the role the last `Ready` with a `SoftState` reported
  (`roleAfter`), the follower's at the start -/
  role : StateType

/-- The state a node's `Ready` loop starts in, at the storage `stor` of key `K`, from a node that
has stored nothing (`RaftState.init`). (2026-11-01, durability stage I-8: the key and the
durable state added.) -/
def NodeDriverState.init (stor : Storage) (K : GName) : NodeDriverState :=
  ⟨stor, [], hsZero, none, K, RaftState.init, W64 0⟩

/-- **At a restart, the storage holds `S`** (candidate 12 §2, with the user's amendment of review
1's R1): its log starts at a point `σ.base` at or above `S.base`, within `S`'s log (the term at
it `S`'s), with `S`'s entries above it, the base at most `S`'s commit; its hard state is `S`'s term
and vote with a commit index anywhere up to `S`'s, possibly below the base; its snapshot, if any, at
an index in `[σ.base, S.commit]`, and present if the base passed `S`'s.

(2026-11-29) The stored commit may be below the base: a snapshot (and the compaction to it) written
before the hard state that covers it, which the fork's fix 2 in `newRaft` raises to the base
(`σ.rcommit`, `σ.rhs`); and the snapshot may be above the stored commit. Until then `σ.b ≤
σ.commit` and the snapshot within `σ.commit`.

The commit may lag `S`'s arbitrarily. Raft's README (step 1) has the client write a `Ready`'s entries
before its hard state, atomically only "if persistent storage supports atomic writes", so a crash
between the two keeps the entries without the commit index that covered them; and `MustSync` lets a
commit-only change go unsynced. The term and vote are `S`'s: a `Ready` that changes them is entered
only once its hard state is durable (README step 2: no message before it). (2026-11-02 to
2026-11-29, #64: also a lower bound `S.wcommit`, the commit of the last batch that wrote the log,
which the restart needed for I1 at its commit; since the campaign guard of the upstream
stale-configuration fix (no two conf entries past `applied`) a restart needs no reconfiguration
fact, `notes/decisions.md`, "A restart at any commit: the campaign guard instead of `wcommit`".)

(2026-11-30, #66 tier 2, the lag disjunct) Or the stored term is below the stored log's last term
(`plogLast σ.base σ.ents`: its last entry's, the base's on an empty log), which is `S`'s, and `S` has
no vote: entries of a new term written before the hard state of that term, which `newRaft`'s step 1
raises to (`raisedTerm`, `raisedVote`: the term the last entry's, no vote). Until then the stored
term and vote were `S`'s, which a client that writes a term or vote change with (or before) its
entries keeps (`StorageHoldsTV`). -/
def StorageHolds (S : RaftState) (σ : StorContents) : Prop :=
  uint.Z S.base.index' ≤ uint.Z σ.base.index' ∧
  plogTermAt S.base S.ents σ.base.index' = some σ.base.term' ∧
  σ.ents = S.entsFrom σ.base ∧
  ((σ.hs.Term' = S.term ∧ σ.hs.Vote' = S.vote) ∨
    (uint.Z σ.hs.Term' < uint.Z (plogLast σ.base σ.ents).term' ∧
      (plogLast σ.base σ.ents).term' = S.term ∧ S.vote = W64 0)) ∧
  σ.b ≤ uint.nat S.commit ∧ σ.commit ≤ uint.nat S.commit ∧
  (∀ sv, σ.snap = some sv →
    σ.b ≤ uint.nat sv.Metadata'.Index' ∧ uint.nat sv.Metadata'.Index' ≤ uint.nat S.commit) ∧
  (S.base.index' ≠ σ.base.index' → σ.snap.isSome)

/-- (2026-11-30) **The term-and-vote form of `StorageHolds`**: `StorageHolds` with the stored term
and vote `S`'s (its form until 2026-11-30), what a client keeps that writes a `Ready` changing the
term or the vote atomically (kvraft, the Antithesis harness). It implies `StorageHolds`
(`StorageHoldsTV.holds`). -/
def StorageHoldsTV (S : RaftState) (σ : StorContents) : Prop :=
  uint.Z S.base.index' ≤ uint.Z σ.base.index' ∧
  plogTermAt S.base S.ents σ.base.index' = some σ.base.term' ∧
  σ.ents = S.entsFrom σ.base ∧
  σ.hs.Term' = S.term ∧ σ.hs.Vote' = S.vote ∧
  σ.b ≤ uint.nat S.commit ∧ σ.commit ≤ uint.nat S.commit ∧
  (∀ sv, σ.snap = some sv →
    σ.b ≤ uint.nat sv.Metadata'.Index' ∧ uint.nat sv.Metadata'.Index' ≤ uint.nat S.commit) ∧
  (S.base.index' ≠ σ.base.index' → σ.snap.isSome)

theorem StorageHoldsTV.holds {S : RaftState} {σ : StorContents} (h : StorageHoldsTV S σ) :
    StorageHolds S σ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, .inl ⟨h4, h5⟩, h6, h7, h8, h9⟩

/-- (2026-11-30) **The hard state raft restarts at** on a storage holding `S`: the stored one at the
restart commit (`σ.rhs`), with `S`'s term and vote (the stored ones, or under `StorageHolds`' lag
disjunct those `newRaft` raises to). -/
def StorContents.rhsAt (σ : StorContents) (S : RaftState) : HardStateM :=
  { σ.rhs with Term' := S.term, Vote' := S.vote }

theorem StorContents.rhsAt_commit (σ : StorContents) (S : RaftState) :
    (σ.rhsAt S).Commit' = σ.rhs.Commit' := rfl

theorem StorContents.rhsAt_term (σ : StorContents) (S : RaftState) : (σ.rhsAt S).Term' = S.term := rfl

theorem StorContents.rhsAt_vote (σ : StorContents) (S : RaftState) : (σ.rhsAt S).Vote' = S.vote := rfl

/-- With the stored term and vote `S`'s, the hard state raft restarts at is `σ.rhs`. -/
theorem StorContents.rhsAt_of_tv {σ : StorContents} {S : RaftState} (ht : σ.hs.Term' = S.term)
    (hv : σ.hs.Vote' = S.vote) : σ.rhsAt S = σ.rhs := by
  unfold StorContents.rhsAt; rw [← ht, ← hv]; rfl

theorem StorageHoldsTV.rhsAt {S : RaftState} {σ : StorContents} (h : StorageHoldsTV S σ) :
    σ.rhsAt S = σ.rhs := StorContents.rhsAt_of_tv h.2.2.2.1 h.2.2.2.2.1

/-- (2026-11-29) **The hard-state-first form of `StorageHolds`**: what a client whose stored commit
never falls below its base keeps (it writes the hard state that covers a snapshot before, or with,
the snapshot; etcd's server's WAL), `StorageHolds`' form until 2026-11-29: the base and the snapshot
at most the stored commit, the stored commit at most `S`'s. It implies `StorageHolds`
(`StorageHoldsHF.holds`); only such clients' own invariants use it. -/
def StorageHoldsHF (S : RaftState) (σ : StorContents) : Prop :=
  uint.Z S.base.index' ≤ uint.Z σ.base.index' ∧
  plogTermAt S.base S.ents σ.base.index' = some σ.base.term' ∧
  σ.ents = S.entsFrom σ.base ∧
  σ.hs.Term' = S.term ∧ σ.hs.Vote' = S.vote ∧
  σ.b ≤ σ.commit ∧ σ.commit ≤ uint.nat S.commit ∧
  (∀ sv, σ.snap = some sv →
    σ.b ≤ uint.nat sv.Metadata'.Index' ∧ uint.nat sv.Metadata'.Index' ≤ σ.commit) ∧
  (S.base.index' ≠ σ.base.index' → σ.snap.isSome)

theorem StorageHoldsHF.holds {S : RaftState} {σ : StorContents} (h : StorageHoldsHF S σ) :
    StorageHolds S σ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, .inl ⟨h4, h5⟩, Nat.le_trans h6 h7, h7,
    fun sv hs => ⟨(h8 sv hs).1, Nat.le_trans (h8 sv hs).2 h7⟩, h9⟩

/-- A `StorageHoldsTV` whose stored commit is at least the base, and whose snapshot is at most the
stored commit, is the hard-state-first form. -/
theorem StorageHoldsHF.of_holds {S : RaftState} {σ : StorContents} (h : StorageHoldsTV S σ)
    (hb : σ.b ≤ σ.commit)
    (hs : ∀ sv, σ.snap = some sv → uint.nat sv.Metadata'.Index' ≤ σ.commit) :
    StorageHoldsHF S σ := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, hb, h7, fun sv h => ⟨(h8 sv h).1, hs sv h⟩, h9⟩

/-- **The `Ready` loop's state after a `Ready`** (until 2026-11-01 spelled out in the receive's
post): by whether it carries a snapshot (its loan `L`), the committed log delivered grows by `ce`
or is the committed log up to the snapshot; the hard state after `h` (`phsNext`); busy with `es`
and the loan; (durability stage I-8) the durable state after the batch (`readyDurable`), the role
its `SoftState` `ss` reports (`roleAfter`). -/
def NodeDriverState.afterReady (st : NodeDriverState) (ce : List LogEntry) (es : List EntryM)
    (h : HardStateM) (L : Option SnapLoan) (ss : Option (w64 × StateType)) : NodeDriverState :=
  { st with
    delivered := (match L with
      | none => st.delivered ++ ce
      | some l => strip l.dlv)
    hardState := phsNext st.hardState h
    handling := some (es, L)
    durable := readyDurable st.durable (phsNext st.hardState h) L es
    role := roleAfter st.role ss }

/-- (2026-11-29, #66 landing point A) **A write point of a `Ready`'s batch**: which of its parts a
durable client that writes the batch as several durable writes has written: its snapshot (`snap`),
its first `k` entries, its hard state's term and vote (`tv`). Writes go forward (`WritePt.le`): a
client calls the cut law (`readyEnterAt_cut`) once per durable write that stops short of the whole
batch, and enters the batch (`readyEnterAt_live`) at the write that completes it. At landing point A
only points with the term and vote not written are cuts (`NodeDriverState.CutOkAt`: a batch that
keeps them); a later stage adds points that write them. -/
structure WritePt where
  snap : Bool
  k : Nat
  tv : Bool

/-- Nothing written: the state before the batch. -/
def WritePt.init : WritePt := ⟨false, 0, false⟩

/-- A write point at or past another. -/
def WritePt.le (wp wp' : WritePt) : Prop :=
  (wp.snap = true → wp'.snap = true) ∧ wp.k ≤ wp'.k ∧ (wp.tv = true → wp'.tv = true)

/-- (#66 landing point A) **The durable state at a write point** of the `Ready` that took the loop
from `st` to `st'` (busy with its entries and snapshot's loan): the batch cut there
(`RaftState.cutAt`: its snapshot, if written, and its first `k` entries, the term and vote
`st`'s; 2026-11-30, S0: with `tv`, the `Ready`'s term and vote, `RaftState.cutAtTV`). At
`WritePt.init`, `st.durable`. (2026-12-01, #66 tier 2, T3: T2 stage 3's `cutStateL` folded in) At a
point that writes neither the term nor the vote of a `Ready` that changes one of them, and writes
something of its batch (where `CutOkLag` cuts), the batch cut there as raft restarts it
(`RaftState.cutLag`: the term raised to the cut log's last term, no vote, when that is above). -/
def NodeDriverState.cutState (st st' : NodeDriverState) (wp : WritePt) : RaftState :=
  match st'.handling with
  | some (es, L) =>
    if wp.tv then
      st.durable.cutAtTV st'.hardState.Term' st'.hardState.Vote'
        (if wp.snap then L.map (·.snap) else none) es wp.k
    else if ¬ (st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote) ∧
        (wp.snap = true ∨ 0 < wp.k) then
      st.durable.cutLag (if wp.snap then L.map (·.snap) else none) es wp.k
    else st.durable.cutAt (if wp.snap then L.map (·.snap) else none) es wp.k
  | none => st.durable

theorem NodeDriverState.cutState_init (st st' : NodeDriverState) :
    st.cutState st' WritePt.init = st.durable := by
  unfold NodeDriverState.cutState WritePt.init
  split <;> simp [RaftState.cutAt]

theorem NodeDriverState.cutState_term (st st' : NodeDriverState) (wp : WritePt)
    (Hkept : st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote)
    (Htv : wp.tv = false) : (st.cutState st' wp).term = st.durable.term := by
  unfold NodeDriverState.cutState
  split
  · rw [Htv]
    simp only [Bool.false_eq_true, ↓reduceIte, Hkept, not_true_eq_false, false_and]
    exact RaftState.cutAt_term _ _ _ _
  · rfl

/-- (#66 landing point A) **A write point the durable state may be cut at**: the `Ready` keeps
the term and the vote (its hard state's are `st`'s durable ones), the point writes neither, its
snapshot is written iff the `Ready` has one (the snapshot goes first: etcd's order), and the batch
is cut part way through its entries (or none of them). (Until 2026-12-01, #66 T3b, also `CutOk`'s
log conditions: the batch's first entry, or its snapshot, not held by the stored log, and its
bounds. The bounds now come from the `Ready`'s hand-out, and a first entry the stored log holds
is cut through the drop witness the `Ready` handed out: a client checks nothing of the log.) -/
def NodeDriverState.CutOkAt (st st' : NodeDriverState) (wp : WritePt) : Prop :=
  wp.tv = false ∧ st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote ∧
  ∃ es L, st'.handling = some (es, L) ∧ wp.snap = L.isSome ∧ (wp.k = 0 ∨ wp.k < es.length)

/-- (2026-11-30, #66/#67 S0) **A write point that writes the `Ready`'s term and vote, which a crash
may leave** (#67's term-first order: the hard state with the new term and vote and the old commit
first, then the entries, then the commit): its snapshot written iff the `Ready` has one, or nothing but
the hard state; part way through its entries (2026-12-01, #66 T3, helper tv: no log check, until then
where `CutOk` allows: where the durable state holds the batch's first entry or snapshot, the `Ready`'s
drop witness justifies the cut, `raft_crash_cutQTVB`). Only a crash moves the durable state
there (`readyEnterAt_crashTV`). (2026-11-30, #66 tier 2: of every `Ready`, term changes included; a
campaign of the new term pending at the point, never sent, is the node's, which the next boot marks
as never won, `winMark`.) The
`Ready`'s vote, at such a point, is not yet entered (an
acknowledgement of an earlier term may precede it in the batch, its entries not written), and the next
boot enters it. A client writing in this order needs no live law between the writes: it enters the
batch at the write that holds all its entries (`readyEnterAt_live`; the commit may lag), and after a
crash moves the durable state from its last recorded point to the one the storage kept. -/
def NodeDriverState.CrashOkTV (st st' : NodeDriverState) (wp : WritePt) : Prop :=
  wp.tv = true ∧
  ∃ es L, st'.handling = some (es, L) ∧
    (wp.snap = L.isSome ∨ (wp.snap = false ∧ wp.k = 0)) ∧
    (wp.k = 0 ∨ wp.k < es.length)

/-- (2026-12-01, #66 tier 2, T2 stage 3) **A write point of a `Ready` that changes the term or the
vote, its hard state not written** (#66's order, entries before the hard state, for every `Ready`):
its snapshot written iff the `Ready` has one, something of the batch written (its snapshot or an
entry), and any point of the batch's entries, all of them included (`k ≤ es.length`: the write before
the hard state's). No log check (2026-12-01, #66 T3: until T3b `CutOkLe`, the batch's first entry new
to the durable state; until helper s, for a `Ready` that changes the term): where the durable state
holds the batch's first entry or snapshot, raft's drop witness, bounded by its term through F3,
justifies the cut (`raft_cutQLagB`). The durable state there is the cut with the term and
vote of the state before the batch, which raft's restart raises to the cut log's last term (no vote)
when that is above it (`NodeDriverState.cutState`, `RaftState.cutLag`). The cut law
`readyEnterAt_cutLag` moves the durable state there, live, and `readyEnterAt_crashCutLag` at a
crash. -/
def NodeDriverState.CutOkLag (st st' : NodeDriverState) (wp : WritePt) : Prop :=
  wp.tv = false ∧
  ¬ (st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote) ∧
  ∃ es L, st'.handling = some (es, L) ∧ wp.snap = L.isSome ∧ (L.isSome ∨ 0 < wp.k) ∧
    wp.k ≤ es.length

/-- At a point `CutOkLag` allows, the lag cut. -/
theorem NodeDriverState.cutState_lag (st st' : NodeDriverState) (wp : WritePt) (es : List EntryM)
    (L : Option SnapLoan) (Hh : st'.handling = some (es, L)) (h : st.CutOkLag st' wp) :
    st.cutState st' wp = st.durable.cutLag (L.map (·.snap)) es wp.k := by
  obtain ⟨Htv, Hn, es', L', Hh', Hsn, Hk, -⟩ := h
  rw [Hh] at Hh'
  cases Hh'
  unfold NodeDriverState.cutState
  rw [Hh]
  have Hc : ¬ (st'.hardState.Term' = st.durable.term ∧ st'.hardState.Vote' = st.durable.vote) ∧
      (wp.snap = true ∨ 0 < wp.k) := by
    refine ⟨Hn, ?_⟩
    cases L with
    | none => right; simpa using Hk
    | some _ => left; simpa using Hsn
  simp only [Htv, Bool.false_eq_true, ↓reduceIte, Hc, not_false_eq_true, and_self]
  cases L with
  | none => cases wp.snap <;> rfl
  | some _ => simp only [Option.isSome_some] at Hsn; simp [Hsn]

/-- (2026-11-01, durability stage II (m); kvdurable's G4, G7–G10, G14, G17) **What a `Ready` is
past, and within**, at the loop's state `st`, by its snapshot's loan: the commit index does not move
back, and is within the durable log after the batch; a snapshot is past the hard state's commit
index last handed out and within the new one; without one, the entries start at most one past the
durable log and past the hard state's commit index, the committed log delivered is within the
commit index, and the committed entries above the durable base are the batch's durable log's.
(2026-11-02, stage II (q); kvdurable's G20) Either way, every entry is of a type of raft's
(`EntryNormal`, `EntryConfChange`, `EntryConfChangeV2`). -/
def ReadyRestFacts (st : NodeDriverState) (ce : List LogEntry) (es : List EntryM) (h : HardStateM) :
    Option SnapLoan → Prop
  | some l =>
    uint.nat st.hardState.Commit' ≤ uint.nat (phsNext st.hardState h).Commit' ∧
    uint.nat (phsNext st.hardState h).Commit' ≤
      (readyDurable st.durable (phsNext st.hardState h) (some l) es).last ∧
    uint.nat st.hardState.Commit' < uint.nat l.snap.Metadata'.Index' ∧
    uint.nat l.snap.Metadata'.Index' ≤ uint.nat (phsNext st.hardState h).Commit' ∧
    (∀ e ∈ es, uint.Z e.Type' ≤ 2) ∧
    (es.Pairwise fun a b => uint.nat a.Term' ≤ uint.nat b.Term' ∧ uint.nat a.Index' < uint.nat b.Index')
  | none =>
    uint.nat st.hardState.Commit' ≤ uint.nat (phsNext st.hardState h).Commit' ∧
    uint.nat (phsNext st.hardState h).Commit' ≤
      (readyDurable st.durable (phsNext st.hardState h) none es).last ∧
    (∀ e0, es.head? = some e0 → uint.nat e0.Index' ≤ st.durable.last + 1) ∧
    (st.delivered ++ ce).length ≤ uint.nat (phsNext st.hardState h).Commit' ∧
    (∀ (j : Nat) (e : LogEntry), ce[j]? = some e →
      uint.nat (readyDurable st.durable (phsNext st.hardState h) none es).base.index' <
        st.delivered.length + 1 + j →
      (readyDurable st.durable (phsNext st.hardState h) none es).ents[st.delivered.length + j -
        uint.nat (readyDurable st.durable (phsNext st.hardState h) none es).base.index']? =
        some (e.toEntryM (W64 (st.delivered.length + 1 + j)))) ∧
    (∀ e0, es.head? = some e0 → uint.nat st.hardState.Commit' < uint.nat e0.Index') ∧
    (∀ e ∈ es, uint.Z e.Type' ≤ 2) ∧
    (es.Pairwise fun a b => uint.nat a.Term' ≤ uint.nat b.Term' ∧ uint.nat a.Index' < uint.nat b.Index')

/-! ### The configuration, abstractly (2026-10-27, for etcd's server: moved from the draft) -/

/-- **A cluster's membership**, as raft's `ConfState` reports it (a `tracker.Config` without the
progress map): the voters, the outgoing voters of a joint configuration, the learners, the learners
to add when the joint configuration is left, and whether it is left automatically. -/
structure Membership where
  voters : GSet w64
  votersOutgoing : GSet w64
  learners : GSet w64
  learnersNext : GSet w64
  autoLeave : Bool

/-- The membership of the voters `vs` only (not joint, no learners): every membership etcd's server
uses. -/
def Membership.simple (vs : GSet w64) : Membership := ⟨vs, ∅, ∅, ∅, false⟩

/-- Every id a membership tracks. (raft-final, 2026-10-29: moved here from `ConfRule.lean`, for
the cluster's names, `UniNames`.) -/
def Membership.ids (m : Membership) : GSet w64 :=
  m.voters ∪ m.votersOutgoing ∪ m.learners ∪ m.learnersNext

/-- **A `ConfState` reports the membership `m`**: its four lists hold `m`'s four sets (in some
order, without repeats), its `AutoLeave` is `m`'s. (Today `confstateOk`.) -/
def confStateIs (cs : ConfStateM) (m : Membership) : Prop :=
  cs.Voters' ≡ₚ elements m.voters ∧ cs.VotersOutgoing' ≡ₚ elements m.votersOutgoing ∧
    cs.Learners' ≡ₚ elements m.learners ∧ cs.LearnersNext' ≡ₚ elements m.learnersNext ∧
    cs.AutoLeave' = m.autoLeave

/-- **A conf-change entry**: of type `EntryConfChange` (1) or `EntryConfChangeV2` (2). -/
def LogEntry.isConfChange (e : LogEntry) : Prop := e.type = W32 1 ∨ e.type = W32 2

/-- No conf-change entry at the positions `[lo, hi)` of the log `l`. (Today `NoConfIn`.) -/
def NoConfChangeIn (l : List LogEntry) (lo hi : Nat) : Prop :=
  ∀ (k : Nat) (e : LogEntry), lo ≤ k → k < hi → l[k]? = some e → ¬ e.isConfChange

/-- **A node's view of its configuration**: the conf-change entries of the committed log below
position `applied` are applied (`node.ApplyConfChange`), and the membership they give. (Today
`nodeCfg`'s `(ca, cfg)`.) -/
structure ConfigView where
  applied : Nat
  membership : Membership


end pure

section iprop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- The Go entries `sl` are the log entries `ce`, at the indices after `base` (read-only). -/
def committedEntriesAt (sl : GoSlice) (base : Nat) (ce : List LogEntry) : IProp GF :=
  entsRO sl (LogEntry.toEntries ce base)

instance committedEntriesAt_persistent (sl : GoSlice) (base : Nat) (ce : List LogEntry) :
    Persistent (committedEntriesAt (GF := GF) sl base ce) := by
  unfold committedEntriesAt; infer_instance

end iprop

end EtcdGrove
end Perennial
