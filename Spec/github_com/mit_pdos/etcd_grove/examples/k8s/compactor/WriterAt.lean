/-
`WriterAt(cli, key)` (`examples/k8s/compactor/export.go`; K11-2 of `notes/k8s-dist-k11.md`): `writer` with the key
`key`, on the shared cluster (`examples/k8s/dist` calls it with `WriteKeyShared`): `writes` puts of `key` with value
`strconv.Itoa(i)`, each in a context with the request timeout, a failed put skipped. Lean-first.

**The triple:** with the client's KV handle at `dup = false` (`k8s_dist.clientKvOkNR`: each put's update, which
carries a receipt, R-a, fires at most once) at a member's KV names and the writer's share of
the prefix `cwP` (`k8s_dist.writerShare`, at the cluster's KV names), for a key under `cwP` and of a bounded
length (the put's size), it returns.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CmpInv
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Base
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_compactor

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3 k8s

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]

/-- See the file header. -/
abbrev WriterAt.spec : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl : Loc) (key : GoString) (γk γkS : KVNames) (γw : k8s_dist.WNamesD),
    kvSame γk γkS → k8s_dist.cwP <+: key → key.length ≤ 2 ^ 20 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.compactor ∗ levelTok 0 ∗
      (k8s_dist.clientKvOkNR cl γk ∗ k8s_dist.writerShare γkS γw) }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.compactor.WriterAt)) (Val #cl)) (Val #key))
  {{ RET #(); levelTok 0 ∗ (True) }}

end spec

end k8s_compactor
end EtcdGrove
end Perennial
