-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/Protocol/RaftState.lean` (etc/copy-part.py; rerun it, do not edit).
/-
# A node's durable protocol state (2026-10-31, durability stage I-1)

The pure record a durable client owns of a node (`raftState γ id S`, whose sealed body is the
protocol's `ownDurGhost γ id S`, `Protocol/GhostState.lean`): its term, vote, log from a base,
and the commit index of the last batch it entered (candidate 12's `RaftState`, with the
commit the user's resolution of review 1's R1 added). Only a `Ready`'s batch moves it
(`RaftState.next`), when the client enters it. `notes/raft-durability-proof-plan.md`, I-1.
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.Protocol.Model

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3

section raftState
variable [GooseExts]

/-- The durable part of a node's protocol state: term, vote, its log from a base (the
committed prefix up to `base` is not repeated), and the commit index as of the last entered
batch. -/
structure RaftState where
  term : w64
  vote : w64
  /-- the entry before `ents` -/
  base : entryID
  /-- consecutive from `base.index + 1` -/
  ents : List EntryM
  /-- the commit index of the last batch entered (2026-11-02 to 2026-11-29, #64: also `wcommit`, the
  commit of the last batch that wrote entries, the lowest commit a restart could present; since the
  campaign guard of the upstream stale-configuration fix a restart may present any commit from the
  base, `notes/decisions.md`, "A restart at any commit") -/
  commit : w64

/-- A node that has never stored anything. -/
def RaftState.init : RaftState := ⟨W64 0, W64 0, entryID.mk (W64 0) (W64 0), [], W64 0⟩

/-- The last index of the stored log. -/
def RaftState.last (S : RaftState) : Nat := uint.nat S.base.index' + S.ents.length

/-- `MemoryStorage.Append`'s effect on a log `(b, es)`: nothing if every new entry is at or
below the base; otherwise the new entries cut at the base, the stored ones replaced from the
first new index on (`plogTruncateAppend`). -/
def appendEnts (b : entryID) (es : List EntryM) (ents : List EntryM) : List EntryM :=
  match ents with
  | [] => es
  | e0 :: _ =>
      plogTruncateAppend b es (ents.drop (uint.Z b.index' + 1 - uint.Z e0.Index').toNat)

/-- A batch's effect: a snapshot (if any) makes its id the base and drops the entries; the hard
state's term, vote and commit; the entries as `MemoryStorage.Append` puts them. -/
def RaftState.next (S : RaftState) (term vote commit : w64) (snap : Option SnapshotM)
    (es : List EntryM) : RaftState :=
  let S1 : RaftState := match snap with
    | some sn => { S with base := entryID.mk sn.Metadata'.Term' sn.Metadata'.Index', ents := [] }
    | none => S
  { S1 with
    term := term, vote := vote, commit := commit, ents := appendEnts S1.base S1.ents es }


/-- (2026-11-29, #66 landing point A) **A batch cut part way, its term and vote not written**: `S`
with the batch's snapshot `snap` (if any) installed and its first `k` entries `es.take k` appended
(as `MemoryStorage.Append` puts them), the term and vote `S`'s. The commit index: the snapshot's
index after a snapshot (every entry to it is committed: raft's restart raises its commit there, the
fork's fix 2), else `S`'s, capped below the first new entry (an entry the batch overwrites is not
committed). With no snapshot and `k = 0`, `S` itself. What a durable client's storage holds when it
writes a `Ready` as several durable writes (snapshot, then entries, then the hard state) and crashes
between them, for a batch that keeps the term and the vote (`CutOk`). -/
def RaftState.cutAt (S : RaftState) (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    RaftState :=
  match snap with
  | some sn =>
    { S with base := entryID.mk sn.Metadata'.Term' sn.Metadata'.Index',
             ents := appendEnts (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index') [] (es.take k),
             commit := sn.Metadata'.Index' }
  | none =>
    if k = 0 then S else
    { S with ents := appendEnts S.base S.ents (es.take k),
             commit := match es.head? with
               | some e0 => if uint.Z S.commit < uint.Z e0.Index' then S.commit
                            else e0.Index' - W64 1
               | none => S.commit }

/-- (2026-11-29, #66 landing point A) **Where a batch may be cut** (`RaftState.cutAt S snap es k`):
part way through its entries (`k < es.length`, or none of them); without a snapshot, the first new
entry above the base, at most one past the log, and not already in it (raft appends a `Ready`'s
entries at the log's end or at a conflict); with one, its index above the base and not in the log
with its term (raft restores a snapshot only when the log does not hold it). The cut states' durable
invariants (`durPers_cut`) rest on these: an entry the batch keeps of the stored log, or the
conflict below every position the cut drops. -/
def CutOk (S : RaftState) (snap : Option SnapshotM) (es : List EntryM) (k : Nat) : Prop :=
  (k = 0 ∨ k < es.length) ∧
  match snap with
  | none => k ≠ 0 → ∀ e0, es.head? = some e0 →
      uint.Z S.base.index' < uint.Z e0.Index' ∧ uint.nat e0.Index' ≤ S.last + 1 ∧
      plogTermAt S.base S.ents e0.Index' ≠ some e0.Term'
  | some sn => uint.Z S.base.index' < uint.Z sn.Metadata'.Index' ∧
      plogTermAt S.base S.ents sn.Metadata'.Index' ≠ some sn.Metadata'.Term'

/-- (2026-12-01, #66 tier 2, T3) **Where a batch may be cut, its hard state not written, for a
`Ready` that changes the term or the vote** (`NodeDriverState.CutOkLag`): `CutOk`, with all of the
entries allowed (`k ≤ es.length`: the batch's log with the hard state before it, the write before the
hard state's; for a `Ready` that keeps the term and the vote that write is the enter). -/
def CutOkLe (S : RaftState) (snap : Option SnapshotM) (es : List EntryM) (k : Nat) : Prop :=
  k ≤ es.length ∧
  match snap with
  | none => k ≠ 0 → ∀ e0, es.head? = some e0 →
      uint.Z S.base.index' < uint.Z e0.Index' ∧ uint.nat e0.Index' ≤ S.last + 1 ∧
      plogTermAt S.base S.ents e0.Index' ≠ some e0.Term'
  | some sn => uint.Z S.base.index' < uint.Z sn.Metadata'.Index' ∧
      plogTermAt S.base S.ents sn.Metadata'.Index' ≠ some sn.Metadata'.Term'

theorem CutOk.le {S : RaftState} {snap : Option SnapshotM} {es : List EntryM} {k : Nat}
    (h : CutOk S snap es k) : CutOkLe S snap es k := by
  obtain ⟨hk, hc⟩ := h
  exact ⟨by rcases hk with h | h <;> omega, hc⟩

/-- (2026-11-30, #66/#67 S0) **A batch cut part way, its term and vote written** (#67's
term-first order: the hard state's term and vote durable before the entries): the cut
(`RaftState.cutAt`) with the batch's term `T` and vote `V`. -/
def RaftState.cutAtTV (S : RaftState) (T V : w64) (snap : Option SnapshotM) (es : List EntryM)
    (k : Nat) : RaftState :=
  { S.cutAt snap es k with term := T, vote := V }

theorem RaftState.cutAt_term (S : RaftState) (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    (S.cutAt snap es k).term = S.term := by
  unfold RaftState.cutAt; split
  · rfl
  · split <;> rfl

theorem RaftState.cutAt_vote (S : RaftState) (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    (S.cutAt snap es k).vote = S.vote := by
  unfold RaftState.cutAt; split
  · rfl
  · split <;> rfl

/-- At the state's own term and vote, the cut. -/
theorem RaftState.cutAtTV_self (S : RaftState) (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    S.cutAtTV S.term S.vote snap es k = S.cutAt snap es k := by
  unfold RaftState.cutAtTV
  rw [← RaftState.cutAt_term S snap es k, ← RaftState.cutAt_vote S snap es k]

/-- (2026-11-30, #66/#67 S0) **A term and vote past a durable state's**: the term not below it,
and at its term the vote kept (or none before). A `Ready`'s hard state is past the durable state
the batch is cut from (`readyEnterAt`'s internal fact: a node's term and vote never go back, and
the durable state's are the node's when the last batch was cut, `PhsOk`). -/
def DurTVLe (S : RaftState) (T V : w64) : Prop :=
  uint.Z S.term ≤ uint.Z T ∧ (S.term = T → S.vote = W64 0 ∨ S.vote = V)

/-- The stored entries above `b` (a base at or above `S.base`): what a storage restarted from
`S` at the base `b` holds. -/
def RaftState.entsFrom (S : RaftState) (b : entryID) : List EntryM :=
  S.ents.drop (uint.Z b.index' - uint.Z S.base.index').toNat

/-- `S`'s full log is `F`: its base is `F`'s entry at `S.base.index` (`FullOk` of the
prefix below it), and its entries are `F`'s from there. -/
def DurFull (S : RaftState) (F : List EntryM) : Prop :=
  S.ents = F.drop (uint.nat S.base.index') ∧ FullOk S.base (F.take (uint.nat S.base.index'))

/-- The restart's raise of a cut state `C` of `S0` (`C`'s term and vote `S0`'s): when its log's
last term is above `S0`'s term, that term, and no vote (raft's `newRaft`, step 1). -/
def RaftState.lagOf (S0 C : RaftState) : RaftState :=
  if uint.Z S0.term < uint.Z (plogLast C.base C.ents).term' then
    { C with term := (plogLast C.base C.ents).term', vote := W64 0 }
  else C

/-- (2026-11-30, #66 tier 2; moved here from `EnterCutLag` on 2026-12-01, for the node API's
vocabulary) **A batch cut part way, its hard state not written, as raft restarts
it**: the cut (`RaftState.cutAt`), its term raised to its log's last term (no vote) if that is
above `S0`'s term. -/
def RaftState.cutLag (S : RaftState) (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    RaftState :=
  S.lagOf (S.cutAt snap es k)

end raftState

end EtcdGrove
end Perennial
