/-
Lean-first (no Rocq counterpart).

# `RunStore` linked (K8-48)

`wp_RunStore`: `RunStore.wp_proof` over its callees' linked proofs: the k8s etcd3 driver's (`k8s/etcd3/Link.lean`:
`SetFeatures`'s callees, `NewCache`, `Gen`, `Record`, `PastRead`, `PinnedRead`, `AcceptAll`, `HistoryRevs`,
`FailureFree`, `NoForeign`, `RealCheck`, `CheckShared`), `SeedShared` (`SeedSharedLinked.lean`), etcdstart's
`NewClients`, the client's `Close`, lintest's `CounterClock` and `RunLin2` (checked), and this package's `ended`
and `itoa`. Here, not in a generated `Link.lean`: `RunStore`'s spec is over the net extension (as
`SeedSharedLinked.lean`).

**Not linked: `AwaitAccept`** (`etcd/dist/client`, a liveness wait over `net.DialTimeout`): it has a spec and no
proof yet, so `wp_RunStore` takes its spec as a hypothesis.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.RunStore
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.ended
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.itoa
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.SetFeatures
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.SeedSharedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Link
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.strconv.Itoa

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [NaInvG GF]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem wp_RunStore (wp_AwaitAccept : etcd_dist_client.AwaitAccept.spec (GF := GF) (hG := hG)) :
    RunStore.spec (GF := GF) (hG := hG) :=
  RunStore.wp_proof (k8s_etcd3.SetFeatures.wp_proof k8s_etcd3.wp_noStreaming k8s_etcd3.wp_watchList)
    k8s_etcd3.zap.wp_NewNop etcdstart.wp_NewClients client.v3.Client.wp_Close k8s_etcd3.wp_SeedShared wp_AwaitAccept
    k8s_etcd3.Seeded.wp_NewCache k8s_etcd3.wp_Gen k8s_etcd3.wp_Record k8s_etcd3.wp_PastRead k8s_etcd3.wp_PinnedRead
    k8s_etcd3.wp_AcceptAll lintest.wp_CounterClock lintest.wp_RunLin2Chk k8s_etcd3.wp_HistoryRevs ended.wp_proof
    (itoa.wp_proof strconv.Itoa.wp_proof) k8s_etcd3.k8s_dist.wp_CheckShared k8s_etcd3.wp_FailureFree
    k8s_etcd3.Seeded.wp_NoForeign k8s_etcd3.Seeded.wp_RealCheck

end linked

end k8s_dist
end EtcdGrove
end Perennial
