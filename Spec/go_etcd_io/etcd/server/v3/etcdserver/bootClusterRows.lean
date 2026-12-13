/-
**The cluster rows of `bootOk` that stage 2 does not prove** (claim #34, stage 2, 2026-11-25): a law
that `bootstrappedCluster.Finalize.wp_proof` takes; until 2026-12-11 a hypothesis of the results that reach it
(`?` in the server's link), now proved (`Proof/.../etcdserver/bootClusterRows.lean`). Not a Go function. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The new cluster's `Members()` stays its boot members, and its names-only apply rows hold**
(a law, proved since 2026-12-11, `bootClusterRows.wp_proof`; until stage 2, 2026-11-25, these two rows were trusted clauses of `bootOk`,
`Hmembers` and `Hisc`, and the whole of `Finalize.spec`'s post was a hypothesis): of the cluster `c`
as `Finalize` leaves it (its lock, `membership.isRaftCluster`; its id `bootGo.cid`; the apply
thread's half of its members, `bootGo.memMap`), those members the directory's (`membersDirOk memMap ps dir`:
their ids in ascending order `ps`, each under its id, with the directory's URLs; the developer invariant I-M;
until 2026-12-11 also that those URLs parse, the opaque `membership.peerURLsOk`, false for a host without a port:
ledger "`membership.peerURLsOk` …"). (2026-12-11, `notes/specs-only/ledger.md`, "`bootClusterRows.spec`
…": until then `srvMembersDir c ps dir`, every later `Members()` answers `ps`, persistent and false once a holder of
`clusterMem` changes the members, and `c` not nil, which `clusterBuilt` carries since.) (cluster-writers, 2026-12-08, coordinator-E #84 7525570448;
`notes/specs-only/ledger.md`: until then also `clusterApplyRest c`, the rows of the then names-only
`SetVersion`, `UpdateAttributes`, `SetDowngradeInfo`, now proved, `clusterApplyRest_of`; the cluster not nil,
which `clusterApplyRest` carried, is what is left of it: `NewClusterFromURLsMap`'s allocation, not threaded
through `bootstrapCluster`'s specs yet.) -/
abbrev bootClusterRows.spec : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (c : Loc),
  bootGo.membersOk cfg U →
  membership.isRaftCluster (GF := GF) c ∗
    membership.clusterCid c (bootGo.cid U cfg.InitialClusterToken') ∗
    membership.clusterMem c (bootGo.memMap U cfg.InitialClusterToken') ⊢
  membership.clusterMem c (bootGo.memMap U cfg.InitialClusterToken') ∗
    ⌜membersDirOk (bootGo.memMap U cfg.InitialClusterToken') (bootGo.ps U cfg.InitialClusterToken')
      (bootGo.dir U cfg.InitialClusterToken')⌝

end spec

end EtcdGrove
end Perennial
