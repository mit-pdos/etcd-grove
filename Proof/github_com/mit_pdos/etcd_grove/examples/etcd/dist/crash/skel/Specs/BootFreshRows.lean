/- Lean-first (no Rocq counterpart).

**The rows `bootstrap` returns at a first start, over the unborn stores** (M1 G1/G2 interface; etcd-grove-d4 hSC,
2026-12-11; the lead's choice (b)). The walk (`bootstrap.go:52-158`, fork `ffcd2bf6`) proves them, and `NewServer`'s
fresh spec (G2, `bootstrap.specFresh`) takes them. They are `bootOkK`'s rows (`InvBoot.lean:366`) that do not depend on
the backend's or the WAL's representation, at the names `bootstrap` computes (`bootGo.id cfg U`, `bootGo.ctxs`,
`bootGo.dir`, `bootGo.cid`, `bootGo.ps` at `cfg.InitialClusterToken'`). The backend's rows are behind the data store's
`backendU`, the WAL's behind `walHandleU`; the cluster's tie to the backend (`clusterBeOn`) is `Finalize`'s on the
data store.

Defs tier: definitions only. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-- **The WAL record a first start's `bootstrapNewWAL` builds** (`bootstrap.go:910-913`): the configuration's logger,
no WAL read (`haveWAL` false, no hard state, entries, snapshot or metadata), the created WAL `h`. -/
def bootWalRecF [GooseExts] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bw : bootstrappedWAL) (h : Loc) : Prop :=
  bw.lg' = cfg.Logger' ∧ bw.haveWAL' = false ∧ bw.w' = h ∧ bw.st' = null ∧ bw.ents' = slice.nil ∧
    bw.snapshot' = null ∧ bw.meta' = null

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **The raft record `bv` a first start's `bootstrapRaft` builds** (`bootstrap.go:606-645`, `raftConfig` `:656-669`):
`bootRaftBuilt` (raft's configuration at `bootGo.id cfg U`, the peers `bootGo.ps` and their contexts `bootGo.ctxs`, the
fresh `MemoryStorage` and the registry with it), with raft's names' voters those peers and the bootstrap log theirs
(`bootOkK`'s `Hraft`: `γ.vs = ps`, `srvBootLogOk ps γ.boot`). -/
def bootRaftRows (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
    (bv : bootstrappedRaft) : IProp GF :=
  iprop(bootRaftBuilt cfg U bv ∗
    ⌜γ.vs = bootGo.ps U cfg.InitialClusterToken' ∧ srvBootLogOk (bootGo.ps U cfg.InitialClusterToken') γ.boot⌝)

end defs

section cluster
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The cluster record `bc` after a first start's `bootstrapCluster` and `Finalize`, but its backend**
(`bootstrap.go:402-487`, `:584-599`): `bootClusterDone`'s rows but `HclBe` (the cluster's backend, `Finalize`'s
`SetBackend` on the data store), with this member's id `bootGo.id cfg U` and no remotes (`bootstrapNewClusterNoWAL`),
from which `bootOkK`'s `Hrms`, `Hrmsi`, `Hrms0` follow. -/
def bootClusterRows (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (bc : bootstrappedCluster) : IProp GF :=
  iprop("#Hcl" ∷ rnClusterOk bc.cl' ∗ "#Hrc" ∷ membership.isRaftCluster bc.cl' ∗
    "#Hrcd" ∷ srvClusterDir bc.cl' (bootGo.dir U cfg.InitialClusterToken') ∗
    "#Hcid" ∷ membership.clusterCid bc.cl' (bootGo.cid U cfg.InitialClusterToken') ∗
    "#Hclg" ∷ (∃ lgc : Loc, membership.rcLgAddr bc.cl' ↦□ lgc ∗ zapLoggerOk lgc) ∗
    "Hvcn" ∷ (∃ v : Loc, membership.rcVersionChangedAddr bc.cl' ↦ v) ∗
    "#Hmembers" ∷ srvMembersDir bc.cl' (bootGo.ps U cfg.InitialClusterToken')
      (bootGo.dir U cfg.InitialClusterToken') ∗
    "%Hclnn" ∷ ⌜bc.cl' ≠ null⌝ ∗
    "Hmem" ∷ membership.clusterMem bc.cl' (bootGo.memMap U cfg.InitialClusterToken') ∗
    "%Hbc" ∷ ⌜bc.nodeID' = bootGo.id cfg U ∧ bc.remotes' = slice.nil⌝)

end cluster

end Skel
end etcd_dist
end EtcdGrove
end Perennial
