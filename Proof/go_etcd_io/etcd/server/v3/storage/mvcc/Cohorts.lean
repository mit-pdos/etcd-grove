/-
The cohorts of `cohortsByRevision` (etcd-io/etcd#22304: `syncWatchers` scans at most
`watchBatchMaxRevs` revisions per cohort of watchers). Pure. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvWatchGroup

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc

/-- A cohort: its least `minRev`, its group's address, its members. -/
abbrev Cohort := w64 × Loc × GMap Loc WatchRange

/-- A watcher's `minRev` in the states `ST` (0 without a state). -/
def mrOf (ST : GMap Loc WatcherSt) (w : Loc) : Int :=
  match ST !! w with
  | some st => sint.Z st.minRev
  | none => 0

/-- Each watcher is in at most one of the cohorts `C`. -/
def CDisj (C : List Cohort) : Prop :=
  ∀ (i j : Nat) (ci cj : Cohort) (w : Loc), C[i]? = some ci → C[j]? = some cj →
    (ci.2.2 !! w).isSome → (cj.2.2 !! w).isSome → i = j

/-- **The cohorts `C` of the members `W`** (their states `ST`) at the compaction revision `cr`,
each at most `bw` revisions wide (`watchBatchMaxRevs`): every member at or past `cr` is in exactly
one cohort, with its range; a cohort's members are at or past `cr`, at or past the cohort's
`minRev`, and at most `bw` past it. -/
structure CohortsOk (W : GMap Loc WatchRange) (ST : GMap Loc WatcherSt) (cr : w64) (bw : Int)
    (C : List Cohort) : Prop where
  sub : ∀ c ∈ C, ∀ w r, c.2.2 !! w = some r → W !! w = some r
  cover : ∀ w r st, W !! w = some r → ST !! w = some st → sint.Z cr ≤ sint.Z st.minRev →
    ∃ c ∈ C, c.2.2 !! w = some r
  disj : CDisj C
  bnd : ∀ c ∈ C, ∀ w st, (c.2.2 !! w).isSome → ST !! w = some st →
    sint.Z cr ≤ sint.Z st.minRev ∧ sint.Z c.1 ≤ sint.Z st.minRev ∧
      sint.Z st.minRev ≤ sint.Z c.1 + bw
  lo : ∀ c ∈ C, 0 ≤ sint.Z c.1 ∧ sint.Z cr ≤ sint.Z c.1

end mvcc
end EtcdGrove
end Perennial
