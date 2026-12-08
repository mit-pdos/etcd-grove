/-
Lean-first (no Rocq counterpart).

# `RunStore` linked (K8-48)

`wp_RunStore`: `RunStore.wp_proof` over its callees' linked proofs: the k8s etcd3 driver's (`k8s/etcd3/Link.lean`:
`SetFeatures`'s callees, `NewCache`, `Gen`, `Record`, `PastRead`, `PinnedRead`, `AcceptAll`, `HistoryRevs`,
`CheckShared`; `FailureFree`, `NoForeign` and `RealCheck` no longer since Kubernetes' checker left `RunStore`,
2026-11-29), `SeedShared` (`SeedSharedLinked.lean`), etcdstart's
`NewClients`, the client's `Close`, `etcd/dist/client`'s `AwaitAccept` (over `net.DialTimeout`, `Conn.Close`,
`time.Sleep`; K8-49), lintest's `CounterClock` and `RunLin2` (checked), and this package's `ended`
and `itoa`. Here, not in a generated `Link.lean`: `RunStore`'s spec is over the net extension (as
`SeedSharedLinked.lean`).

`wp_compacted` (K10-41; K10-43, no hypothesis): `compacted.wp_proof` over `IsResourceExpired`'s proof (over
`ReasonForError`'s, over `errors.AsNoMatch`'s), linked here as the cache's `Link.lean` links them.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.RunStore
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.compacted
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.ended
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.itoa
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.SetFeatures
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.SeedSharedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Link
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.strconv.Itoa
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AwaitAccept
public import Net.Proof.net.DialTimeout
public import Net.Proof.net.Conn__Close
public import Perennial.Proof.time.Link
public import Proof.errors.AsNoMatch
public import Proof.k8s_io.apimachinery.pkg.api.errors.ReasonForError
public import Proof.k8s_io.apimachinery.pkg.api.errors.IsResourceExpired

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt Net.netExt]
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
variable [dist_client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

theorem wp_AwaitAccept : etcd_dist_client.AwaitAccept.spec (GF := GF) (hG := hG) :=
  etcd_dist_client.AwaitAccept.wp_proof net.DialTimeout.wp_proof net.Conn.Close.wp_proof time.Sleep.wp_proof

theorem wp_RunStore [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    RunStore.spec (GF := GF) (hG := hG) :=
  RunStore.wp_proof (k8s_etcd3.SetFeatures.wp_proof k8s_etcd3.wp_noStreaming k8s_etcd3.wp_watchList)
    k8s_etcd3.zap.wp_NewNop etcdstart.wp_NewClients client.v3.Client.wp_Close k8s_etcd3.wp_SeedShared wp_AwaitAccept
    k8s_etcd3.Seeded.wp_NewCache k8s_etcd3.wp_Gen k8s_etcd3.wp_Record k8s_etcd3.wp_PastRead k8s_etcd3.wp_PinnedRead
    k8s_etcd3.wp_AcceptAll lintest.wp_CounterClock lintest.wp_RunLin2Chk k8s_etcd3.wp_HistoryRevs ended.wp_proof
    (itoa.wp_proof strconv.Itoa.wp_proof) k8s_etcd3.k8s_dist.wp_CheckShared

/-- `compacted` linked (K10-41), over `IsResourceExpired`'s proof (K10-43). -/
theorem wp_compacted [HasExt reflectExt] :
    compacted.spec (GF := GF) (hG := hG) :=
  compacted.wp_proof (apierrors.IsResourceExpired.wp_proof
    (apierrors.ReasonForError.wp_proof errors.AsNoMatch.wp_proof))

end linked

end k8s_dist
end EtcdGrove
end Perennial
