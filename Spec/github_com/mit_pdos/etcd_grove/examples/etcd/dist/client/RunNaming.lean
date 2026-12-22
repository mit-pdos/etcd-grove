/- Lean-first (no Rocq counterpart); #102 item 7, 2026-12-22.

`RunNaming(eps, ready)`, the naming workload: with the workload's share at the endpoints (`namingShare`: the prefix
`nm/svc/` of the cluster's KV) and a `ready` that returns, it does not panic: what the watch channel reported is the
updates sent, each once and in an order they were sent in, and every `List` and every state the resolver reported is a
state the service had, the resolver's in order. What it returns says nothing.

**The pure premises** are `RunMirror`'s (a watch environment, the logic's thread bound, plain endpoints, `errors.As`'s
target).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingRunDefs
public import Proof.go_etcd_io.etcd.client.v3.InvClientNew

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- See the file header. -/
abbrev RunNaming.spec : Prop :=
  ∀ [π : NetProtoGS] (eps : GoSlice) (addrs : List GoString) (ready : GoFunc),
  Nonempty (WEnv GF) → threadBound GF ≤ 2 ^ 30 → plainEndpoints addrs →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ eps ↦*□ addrs ∗
      □ (∀ Φ : val → IProp GF, ▷ Φ #() -∗ WP (App (Val #ready) (Val #())) {{ Φ }}) ∗
      namingShare (Gg := hG.goose_globalGS) addrs }}
    (App (App (Val (@! client.RunNaming)) (Val #eps)) (Val #ready))
  {{ (r : client.Result), RET #r; levelTok 0 }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
