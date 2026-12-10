/-
**The cluster row `Hmembers` of `bootOk`** (claim #34, stage 2, 2026-11-25): a law that
`bootstrappedCluster.Finalize.wp_proof` takes; (#85 A9, 2026-12-10) proved over `RaftCluster.Members.spec`
(`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootClusterRows.lean`). Not a Go function. Lean-first.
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

/-- **The new cluster's `Members()` stays its boot members** (a law over `Members.spec`, proved:
`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootClusterRows.lean`; until stage 2, 2026-11-25, a trusted clause of
`bootOk`, `Hmembers`): of the cluster `c` under its lock at its boot members' peer URLs
(`membership.isRaftClusterU c (memUrls (bootGo.memMap ..))`, as `Finalize` makes it at a first start, whose
lock invariant keeps the members exactly those, I5), `srvMembersDir c ps dir` (every later `Members()` answers the
boot members, in `ps` order, with the directory's URLs). (cluster-writers, 2026-12-08, coordinator-E #84
7525570448: until then also `clusterApplyRest c`, now proved, `clusterApplyRest_of`. #85 A9, 2026-12-10,
coordinator-E #85 7590459570 Q3, `notes/specs-only/ledger.md`: restated in place, its premise the lock at the boot
members' URLs (was `isRaftCluster c`, some URLs, and the cluster's id and members, which it framed), its conclusion
without `c ≠ null` (`Finalize` has it from `clusterBuilt`); `memberDirIs` without the opaque `peerURLsOk`.) -/
abbrev bootClusterRows.spec : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (c : Loc),
  bootGo.membersOk cfg U →
  isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
    membership.isRaftClusterU (GF := GF) c (membership.memUrls (bootGo.memMap U cfg.InitialClusterToken')) ⊢
  srvMembersDir c (bootGo.ps U cfg.InitialClusterToken') (bootGo.dir U cfg.InitialClusterToken')

end spec

end EtcdGrove
end Perennial
