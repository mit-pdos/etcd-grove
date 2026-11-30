/- Lean-first (no Rocq counterpart).

`client.ConnectRetry(eps)` (`examples/etcd/dist/client/nodes.go`; k8s/dist's compactor client machines, K12 S5):
`newClient(eps)` until it succeeds, sleeping 100ms after each failure.
**The triple:** `newClient.spec`'s success case, from the same premises: for plain endpoints, read-only, from the
level-0 token, if it returns, the client of those endpoints (`isNewClient` at any watch environment `V`), dialing
with no proxy, anonymous (no token, user or password), and the token. (It may never return: partial correctness.)
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- See the file header. -/
abbrev ConnectRetry.spec : Prop :=
  ∀ (eps : GoSlice) (addrs : List GoString) (V : WEnv GF),
  threadBound GF ≤ 2 ^ 30 → plainEndpoints addrs →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ eps ↦*□ addrs }}
    (App (Val (@! client.ConnectRetry)) (Val #eps))
  {{ (cl : Loc), RET #cl; levelTok 0 ∗ isNewClient cl addrs V ∗ clientNoProxy cl ∗
      ∃ cfg : go_etcd_io.etcd.client.v3.Config, clientF cl go!"cfg" ↦□ cfg ∗
        ⌜cfg.Token' = [] ∧ cfg.Username' = go!"" ∧ cfg.Password' = go!""⌝ }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
