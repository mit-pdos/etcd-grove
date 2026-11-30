/- Lean-first (no Rocq counterpart).

`newKubeClient(eps)` (`examples/k8s/dist/store.go`): `kubernetes.New` of a configuration of `eps` (etcdstart's
timeouts, `zap.NewNop()`, one `grpc.WithNoProxy()` dial option) until it succeeds, sleeping 100ms after each
failure. K12 S6, a callee of `StoreNode`.

**The triple:** for plain endpoints, read-only, from the level-0 token, if it returns (partial correctness), a
`*kubernetes.Client` `kc` (read-only) holding a client `cl` and itself as its `Kubernetes` interface (what
`etcd3.NewStoreOnly` takes), `cl` the client of those endpoints (`isNewClient` at any watch environment `V`),
dialing with no proxy (`clientNoProxy`), and the token (`kubernetes.New`'s success case, with `client.ConnectRetry`'s
loop).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.Base
public import Proof.go_etcd_io.etcd.client.v3.InvClientNew
public import Proof.go_etcd_io.etcd.client.v3.InvClientNewResult

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Net client
open github_com.mit_pdos.etcd_grove.examples.k8s

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : dist.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- See the file header. -/
abbrev newKubeClient.spec : Prop :=
  ∀ (eps : GoSlice) (epsL : List GoString) (V : WEnv GF),
  threadBound GF ≤ 2 ^ 30 → plainEndpoints epsL →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist ∗
      levelTok 0 ∗ eps ↦*□ epsL }}
    (App (Val (@! dist.newKubeClient)) (Val #eps))
  {{ (kc : Loc), RET #kc; levelTok 0 ∗ ∃ cl : Loc,
      kc ↦□ (go_etcd_io.etcd.client.v3.kubernetes.Client.mk cl
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kubernetes.Client.ty) #kc)) ∗
      isNewClient cl epsL V ∗ clientNoProxy cl }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
