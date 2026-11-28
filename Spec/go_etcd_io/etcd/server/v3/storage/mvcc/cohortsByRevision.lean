/-
`cohortsByRevision` (`watchable_store.go`, etcd-io/etcd#22304). Lean-first; see `Cohorts.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Cohorts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- `cohortsByRevision(wg, compactionRev)` on a group `g` whose members have
states in `ST` (non-negative `minRev`s), at most `2 ^ 62` of them (`sort.Slice`'s bound): fresh groups, the cohorts of the members not behind the
compaction revision (`CohortsOk`, each at most `watchBatchMaxRevs` revisions wide); the group and
the members' states are kept. -/
abbrev mvcc.cohortsByRevision.spec : Prop :=
  ∀ (g : Loc) (W : GMap Loc mvcc.WatchRange) (ST : GMap Loc mvcc.WatcherSt) (cr : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.ownWatcherGroup g W ∗ ([∗map] w ↦ st ∈ ST, mvcc.watcherOwn w st) ∗
      ⌜(∀ w, (W !! w).isSome → (ST !! w).isSome) ∧
        (∀ w st, (W !! w).isSome → ST !! w = some st → 0 ≤ sint.Z st.minRev) ∧
        GMap.size W ≤ 2 ^ 62⌝ }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.mvcc.cohortsByRevision)) (Val #g))
      (Val #cr))
  {{ (cs : GoSlice), RET #cs; mvcc.ownWatcherGroup g W ∗
      ([∗map] w ↦ st ∈ ST, mvcc.watcherOwn w st) ∗
      ∃ C : List mvcc.Cohort, cs ↦* (C.map fun c => revCohort.mk c.1 c.2.1) ∗
        ([∗list] c ∈ C, mvcc.ownWatcherGroup c.2.1 c.2.2) ∗ ⌜mvcc.CohortsOk W ST cr 1000 C⌝ }}

end spec

end EtcdGrove
end Perennial
