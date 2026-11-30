/-
Lean-first (no Rocq counterpart).

# `RunStore(w, eps, addrs, obs)` (`examples/k8s/dist/store.go`; k8s-dist K8-32)

The store workload's orchestrator: seeds the two keys through a client of `eps` (`SeedShared`), waits for its
API server machines, then runs lintest's clients (`RunLin2`, checker `AcceptAll`) with each operation made at the
API server of its client (`remote.Do` at `addrs[c]`), and checks the history (`CheckShared`; Kubernetes'
checker `Seeded.RealCheck` no longer, 2026-11-29; ledger "2026-11-30 · D3"). **The triple**: it
returns (post `True`: robustness is the absence of its two panics, the compacted-error one and porcupine's
`Illegal`).

Premises, each with who discharges it in the dist composition (the table in `notes/k8s-dist-k8-scope.md`,
"Handoff K8-32"):
- the machine's own: the package's initialization, `levelTok 0`, the two slices, the error type, the thread bound
  `NewClients` takes (`threadBound GF ≤ 2^30`; adequacy fixes it at `etcdThreads = 2^28`), the receipt bound
  `CounterClock` takes (`receiptBound GF ≤ 2^63`, as the driver's `Check.spec`; adequacy's; K8-35);
- the workload's bounds and RunLin2's operation count `Clients·Ops + Watchers·WOps < 2^48` (K8-38, B2 (b): with a watch answer capped
  at `maxEvents` = 200 events, the history's `histCost` stays below `2^62`): **discharged by
  `MainDeployment` from `WellFormed` (K12)** (the Go check is in `WellFormed` since K8-33; its Lean spec, with
  `AddrCount`, `NodeCount`, `storeClients`, is K12's: coordinator's decision, K8-34);
- the cluster: `eps` serves the one cluster's view `Γ` (`membersAt`, auth off) and its `/registry/` share gives
  this machine the two seeds' atomic updates (committing `Q k σ`), each for a time receipt `⧗ 1` that
  `SeedShared`'s steps pay (the boot has none; ledger 2026-11-30, K12b-17);
- the API servers' contract (`storeDoOk`, `RunStoreDefs.lean`), for every seeded store: from the seeds' `Q`s at
  their revisions `r1 < r2`, the store `g0 = seedSharedL r1 r2` has its revision below `storeRevBound = 2^61`
  (**K10's revision law**, statement packet D7(a), one named bound: the store's revision stays below it, so
  `storeDoOk` gives every answer's revisions below it too, `OutRevsBelow`) and lintest's state
  `libState` at the model's start, and `StoreCodec()` returns a codec at which `remote.Do` at `addrs` keeps
  `storeDoOk` at `g0`. The seeds end before any API server is called (`SeedShared` precedes `AwaitAccept`, whose
  dials send no request, and `RunLin2`), so no prophecy of `g0` is needed;
- the API server machines' addresses: each has its net protocols (`addrProto`, some `P`/`Q`), which
  `AwaitAccept`'s dials need (K8-37; K10's: the store servers' `svcAddr`);
- the observer (`storeObsOk`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.RunStoreDefs
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.SeedShared
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Net k8s client etcd_dist k8s_etcd3
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- See the file header. -/
abbrev RunStore.spec : Prop :=
  ∀ [NetProtoGS] [github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
    (w : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Workload) (eps addrs : GoSlice)
    (epsL addrsL : List GoString) (obs : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Observer)
    (Γ : DistView) (c : StoreCfg GF DObj) (Q : GoString → KVState → IProp GF) (E : CoPset),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty → Nonempty (WEnv GF) → Γ.auth = false →
  threadBound GF ≤ 2 ^ 30 → receiptBound GF ≤ 2 ^ 63 → plainEndpoints epsL →
  (↑lintest.lintestN : CoPset) ⊆ ⊤ \ E →
  0 ≤ sint.Z w.Clients' → 0 ≤ sint.Z w.Watchers' → 0 ≤ sint.Z w.Ops' → 0 ≤ sint.Z w.WOps' →
  sint.Z w.Clients' + sint.Z w.Watchers' < 2 ^ 31 →
  sint.Z w.Clients' + sint.Z w.Watchers' ≤ addrsL.length →
  sint.Z w.Clients' * sint.Z w.Ops' + sint.Z w.Watchers' * sint.Z w.WOps' < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist ∗
      context.isClosedchanInit ∗ levelTok 0 ∗ eps ↦*□ epsL ∗ addrs ↦*□ addrsL ∗
      membersAt (Gg := hG.goose_globalGS) epsL Γ ∗
      ([∗list] a ∈ addrsL, ∃ P Q, addrProto (Gg := hG.goose_globalGS) a P Q) ∗
      ([∗list] k ∈ [kA, kB], ⧗ 1 -∗ AU <{ ∃∃ (σ : KVState), etcdKV Γ.kv σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV Γ.kv (kvOpStep (seedOp k) σ) ∗ ⌜kvRoom σ⌝, COMM Q k σ }>) ∗
      (∀ (r1 r2 : w64) (σ1 σ2 : KVState), Q kA σ1 -∗ Q kB σ2 -∗
        ⌜uint.nat r1 = σ1.rev + 1 ∧ uint.nat r2 = σ2.rev + 1 ∧ 1 < uint.nat r1 ∧ uint.nat r1 < uint.nat r2⌝ ={⊤}=∗
        ⌜uint.nat r2 < storeRevBound⌝ ∗ ∃ libState : linkv.PSet HSt Input → IProp GF,
          libState (pMF (seedSharedL r1 r2) decOp).init ∗
          {{ True }} (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreCodec)) (Val #()))
          {{ (cd : github_com.mit_pdos.etcd_grove.examples.lib.remote.Codec), RET #cd;
              storeDoOk c (seedSharedL r1 r2) libState E addrsL cd }}) ∗
      storeObsOk obs }}
    (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.dist.RunStore)) (Val #w))
      (Val #eps)) (Val #addrs)) (Val #obs))
  {{ (r : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Result), RET #r; levelTok 0 }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
