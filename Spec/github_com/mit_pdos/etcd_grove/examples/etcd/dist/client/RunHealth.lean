/- `RunHealth(eps, heps, stops, loops, rounds)` (`examples/etcd/dist/client/health.go`): the health workload. Lean-first. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.HealthDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.MembersDefs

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

/-- The workload against the members' client endpoints `addrs` and health addresses `haddrs`,
`sts` saying which may stop gracefully, in the same order. -/
abbrev RunHealth.spec [π : NetProtoGS] : Prop :=
  ∀ (eps heps stops : GoSlice) (addrs haddrs : List GoString) (sts : List Bool) (loops rounds : w64),
  Nonempty (WEnv GF) → threadBound GF ≤ 2 ^ 30 →
  addrs ≠ [] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ levelTok 0 ∗
      eps ↦*□ addrs ∗ heps ↦*□ haddrs ∗ stops ↦*□ sts ∗
      healthShare (Gg := hG.goose_globalGS) addrs haddrs sts }}
    (App (App (App (App (App (Val (@! client.RunHealth)) (Val #eps)) (Val #heps)) (Val #stops)) (Val #loops))
      (Val #rounds))
  {{ (r : client.Result), RET #r; levelTok 0 }}

end

end etcd_dist_client
end EtcdGrove
end Perennial
