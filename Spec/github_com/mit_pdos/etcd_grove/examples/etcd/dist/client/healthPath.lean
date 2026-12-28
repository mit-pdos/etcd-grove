/- `healthPath(k)` (`examples/etcd/dist/client/health.go`): the first three endpoints make a linearizable read, the others
read the member's own state. Lean-first. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.HealthDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `healthPath(k)`: an endpoint of `healthLinPaths` for `k < healthFreshPaths`, of `healthSerPaths` for the
other `k < healthReadPaths`, of `healthSurePaths` otherwise. -/
abbrev healthPath.spec : Prop :=
  ∀ (k : w64), 0 ≤ sint.Z k →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client }}
    (App (Val (@! client.healthPath)) (Val #k))
  {{ (p : GoString), RET #p; ⌜if sint.Z k < 3 then p ∈ etcdhttp.healthLinPaths
    else if sint.Z k < 6 then p ∈ etcdhttp.healthSerPaths else p ∈ etcdhttp.healthSurePaths⌝ }}

end

end etcd_dist_client
end EtcdGrove
end Perennial
