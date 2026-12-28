/- `healthRound(clis, heps, tr, cnt)` (`examples/etcd/dist/client/health.go`): one check of a random endpoint of a random
member. Lean-first. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.HealthDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.HealthCount
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maintRound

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

/-- One round over the members' clients `clis` and health addresses `heps` (`maintMembers`: in the same order),
`stops` saying which may stop gracefully. -/
abbrev healthRound.spec : Prop :=
  ∀ (clis heps stops : GoSlice) (haddrs : List GoString) (sts : List Bool) (tr cnt : Loc) (γk : KVNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ levelTok 0 ∗
      healthRevUpd (Gg := hG.goose_globalGS) γk ∗ maintMembers (healthMember γk) clis heps ∗ heps ↦*□ haddrs ∗ stops ↦*□ sts ∗
      ([∗list] hep;st ∈ haddrs;sts, healthLocalAt (Gg := hG.goose_globalGS) hep st) ∗ healthTransport tr ∗
      isHealthCount cnt }}
    (App (App (App (App (App (Val (@! client.healthRound)) (Val #clis)) (Val #heps)) (Val #stops)) (Val #tr)) (Val #cnt))
  {{ RET #(); levelTok 0 }}

end

end etcd_dist_client
end EtcdGrove
end Perennial
