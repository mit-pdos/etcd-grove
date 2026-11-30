/- Lean-first (no Rocq counterpart).

`client.AwaitCluster(eps)` (`examples/etcd/dist/client/client.go`; k8s/dist's wait for the cluster, K12 S5):
a client of `eps`, then up to `readyTries` linearizable reads of `dist/ready`, until one returns.
**The triple:** for plain endpoints of the members of an auth-off view `Γ` (`membersAt`), with a persistent
read update of `Γ`'s state (`kvReadAu`, `kv.Get.spec`'s), a watch environment and `newClient`'s thread bound,
from the level-0 token, it returns whether a read returned, and the token (a liveness wait: nothing is
learned from the read).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client etcd_dist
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
abbrev AwaitCluster.spec : Prop :=
  ∀ [NetProtoGS] (eps : GoSlice) (epsL : List GoString) (Γ : DistView),
  Nonempty (WEnv GF) → threadBound GF ≤ 2 ^ 30 → plainEndpoints epsL → Γ.auth = false →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ eps ↦*□ epsL ∗ membersAt (Gg := hG.goose_globalGS) epsL Γ ∗
      kvReadAu (Gg := hG.goose_globalGS) Γ.kv (fun _ => iprop(True)) }}
    (App (Val (@! client.AwaitCluster)) (Val #eps))
  {{ (ok : Bool), RET #ok; levelTok 0 }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
