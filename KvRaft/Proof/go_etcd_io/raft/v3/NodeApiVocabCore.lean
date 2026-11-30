-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/NodeApiVocabCore.lean` (etc/copy-part.py; rerun it, do not edit).
/-
The declarations `StorContents`, `StorContents.b`, `StorContents.last`, `StorContents.commit`
(`rcommit`, `rhs`) of
`Proof/go_etcd_io/raft/v3/NodeApiVocab.lean`, split from it so that the WAL
(`Proof/go_etcd_io/etcd/server/v3/storage/wal/`) imports them without the rest (until 2026-11-15 an
extract of `etc/gen-part-copies.py` for the part `LinuxFs/`; notes/wal-lean-integration.md). The
source imports this module.
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.PbModel

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section extract
variable [GooseExts]

/-- A storage's contents (durability, candidate 12 §2): hard state, snapshot, log base, entries
above it. -/
structure StorContents where
  hs : HardStateM
  snap : Option SnapshotM
  base : entryID
  ents : List EntryM

/-- The base's index. -/
def StorContents.b (σ : StorContents) : Nat := uint.nat σ.base.index'

/-- The last index. -/
def StorContents.last (σ : StorContents) : Nat := σ.b + σ.ents.length

/-- The stored commit index. -/
def StorContents.commit (σ : StorContents) : Nat := uint.nat σ.hs.Commit'

/-- (2026-11-29) The commit raft restarts at: the stored one, raised to the base when below it (the
fork's fix 2 in `newRaft`: a snapshot written before the hard state that covers it). -/
def StorContents.rcommit (σ : StorContents) : Nat := max σ.b σ.commit

/-- (2026-11-29) The hard state raft restarts at: the stored term and vote, the commit
`σ.rcommit`. -/
def StorContents.rhs (σ : StorContents) : HardStateM :=
  { σ.hs with Commit' := W64 (σ.rcommit : Int) }

theorem StorContents.b_le_rcommit (σ : StorContents) : σ.b ≤ σ.rcommit := Nat.le_max_left _ _

theorem StorContents.commit_le_rcommit (σ : StorContents) : σ.commit ≤ σ.rcommit :=
  Nat.le_max_right _ _

theorem StorContents.rcommit_lt (σ : StorContents) : σ.rcommit < 2 ^ 64 :=
  Nat.max_lt.2 ⟨σ.base.index'.isLt, σ.hs.Commit'.isLt⟩

/-- A stored commit at or above the base is the restart commit. -/
theorem StorContents.rcommit_of_le (σ : StorContents) (h : σ.b ≤ σ.commit) :
    σ.rcommit = σ.commit := Nat.max_eq_right h

/-- A stored commit at or below the base: the restart commit is the base. -/
theorem StorContents.rcommit_of_ge (σ : StorContents) (h : σ.commit ≤ σ.b) :
    σ.rcommit = σ.b := Nat.max_eq_left h

theorem StorContents.rhs_commit (σ : StorContents) : uint.Z σ.rhs.Commit' = (σ.rcommit : Int) := by
  show uint.Z (W64 (σ.rcommit : Int)) = _
  have := σ.rcommit_lt
  exact uint_Z_W64 _ (by omega) (by omega)

theorem StorContents.rhs_commit_nat (σ : StorContents) : uint.nat σ.rhs.Commit' = σ.rcommit := by
  have := σ.rhs_commit; simp only [uint.Z] at this; show σ.rhs.Commit'.toNat = _; omega

theorem StorContents.rhs_term (σ : StorContents) : σ.rhs.Term' = σ.hs.Term' := rfl

theorem StorContents.rhs_vote (σ : StorContents) : σ.rhs.Vote' = σ.hs.Vote' := rfl

/-- A stored commit at or above the base: raft restarts at the stored hard state. -/
theorem StorContents.rhs_of_le (σ : StorContents) (h : σ.b ≤ σ.commit) : σ.rhs = σ.hs := by
  unfold StorContents.rhs
  rw [σ.rcommit_of_le h]
  cases hh : σ.hs with
  | mk t v c =>
    simp only [StorContents.commit, hh]
    congr 1
    exact BitVec.eq_of_toNat_eq (by simp)

end extract

end EtcdGrove
end Perennial
