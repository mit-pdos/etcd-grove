/-
`watchableStore.syncWatcherCohort` (`watchable_store.go`, etcd-io/etcd#22304). Lean-first; see
`SyncCohortDefs.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.SyncCohortDefs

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

/-- `s.syncWatcherCohort(wg, minRev, maxScanRev, curRev, compactionRev)` inside `syncWatchers`'
critical section (`s.mu` held, `s.store.revMu` read at the committed log `C`, `curRev` its last
revision, `compactionRev` the compaction revision `cQ`), on a fresh group `g` of unsynced members
`Wc` (`CohortPre`): the events of `[minRev, maxScanRev)` (`rangeEvents`), each member's own
(`newWatcherBatch`): a member with none is synced if the scan reached the current revision (else
it stays unsynced from `maxScanRev`); one with events gets them in one response, and becomes
synced if the scan reached the current revision and the batch was not capped, stays unsynced
otherwise (from the cap or `maxScanRev`), or becomes a victim with its batch if its channel is
full. The lock's parts are left at a state `σ'` (`CohortPost`, every delivery recorded); the scan's
resources are lent. -/
abbrev mvcc.watchableStore.syncWatcherCohort.spec : Prop :=
  ∀ (s st : Loc) (γ : mvcc.WsNames) (p : mvcc.PhysNames) (o : mvcc.StoreObjs) (C : mvcc.Log)
    (cQ : Int) (σ : mvcc.WsState) (g : Loc) (Wc : GMap Loc mvcc.WatchRange)
    (minRev maxScanRev : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.swScanCtx s st γ p o C cQ ∗ mvcc.swHeld s γ σ ∗ mvcc.ownWatcherGroup g Wc ∗
      st.[store, go!"b"] ↦{DFrac.own (1 : Qp).half.half} o.b ∗ mvcc.storeRT (γ.st.withPhys p) ∗
      mvcc.crevUB γ.st.idx sync.rfrac.half.half cQ ∗
      mvcc.bucketViewL (γ.st.withPhys p) sync.rfrac.half C ∗
      ⌜mvcc.CohortPre σ C cQ Wc minRev maxScanRev⌝ }}
    (App (App (App (App (App
      (Val (s @!! go.GoType.PointerType watchableStore.ty @!! go!"syncWatcherCohort")) (Val #g))
      (Val #minRev)) (Val #maxScanRev)) (Val #(W64 ((C.length : Int) - 1)))) (Val #(W64 cQ)))
  {{ RET #(); ∃ σ' : mvcc.WsState, mvcc.swHeld s γ σ' ∗
      st.[store, go!"b"] ↦{DFrac.own (1 : Qp).half.half} o.b ∗ mvcc.storeRT (γ.st.withPhys p) ∗
      mvcc.crevUB γ.st.idx sync.rfrac.half.half cQ ∗
      mvcc.bucketViewL (γ.st.withPhys p) sync.rfrac.half C ∗ ⌜mvcc.CohortPost σ σ' C Wc⌝ }}

end spec

end EtcdGrove
end Perennial
