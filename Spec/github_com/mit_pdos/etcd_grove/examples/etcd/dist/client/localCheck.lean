/- `localCheck(hep, path, tr, cnt)` (`examples/etcd/dist/client/health.go`): a check of the member's own state is never
unhealthy. Lean-first. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.HealthDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.HealthCount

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

/-- `localCheck` at a member's health address, `path` a check of its own state. -/
abbrev localCheck.spec : Prop :=
  ∀ (hep path : GoString) (tr cnt : Loc) (γk : KVNames) (g : Option GName),
  path ∈ etcdhttp.healthSerPaths ++ etcdhttp.healthSurePaths →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      healthHttpAt (Gg := hG.goose_globalGS) γk g hep ∗ healthTransport tr ∗ isHealthCount cnt }}
    (App (App (App (App (Val (@! client.localCheck)) (Val #hep)) (Val #path)) (Val #tr)) (Val #cnt))
  {{ RET #(); True }}

end

end etcd_dist_client
end EtcdGrove
end Perennial
