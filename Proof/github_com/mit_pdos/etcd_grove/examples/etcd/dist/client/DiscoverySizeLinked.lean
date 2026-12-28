/-
**The machine that prepares the discovery service, linked**: `MainDiscoverySize` over its callees' linked results. No new axiom.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MainDiscoverySize
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.discoverySizeKey
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KVWorkLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Deployment__DiscoveryService
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Deployment__Endpoints
public import Perennial.Proof.time.Sleep
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link
public import Proof.go_uber_org.zap.NewNop
public import Perennial.Proof.context.Link
public import Proof.context.Link
public import Proof.context.WithTimeoutBackground
public import Proof.strconv.Itoa
public import Proof.go_etcd_io.etcd.client.v3.Client__Close

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net
open etcd_dist

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`MainDiscoverySize`, linked.** -/
theorem wp_MainDiscoverySize [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    MainDiscoverySize.spec (GF := GF) (hG := hG) :=
  MainDiscoverySize.wp_proof wp_WellFormed Deployment.DiscoveryService.wp_proof Deployment.Endpoints.wp_proof wp_newClientKVW
    discoverySizeKey.wp_proof EtcdGrove.strconv.Itoa.wp_proof context.wp_Background context.WithTimeoutBackground.wp_proof
    context.wp_ErrAny client.v3.Client.wp_Close client.v3.kv.wp_Put time.Sleep.wp_proof

end linked

end etcd_dist_client
end EtcdGrove
end Perennial
