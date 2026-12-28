/-
Lean-first (no Rocq counterpart).

# `quotaAllowed` of `examples/etcd/dist/client/quota.go` (#102 item 16)

It returns unless the error is "no space".
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QuotaClient
public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- `quotaAllowed(err)` of an answer that is not "no space". -/
abbrev quotaAllowed.spec : Prop :=
  ∀ (err : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ quAllowed err }}
    (App (Val (@! client.quotaAllowed)) (Val #err))
  {{ RET #(); True }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
