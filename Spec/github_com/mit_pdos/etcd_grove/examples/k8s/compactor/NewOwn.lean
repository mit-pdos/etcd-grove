/-
`NewOwn(cli)` (`examples/k8s/compactor/export.go`; K11 of `notes/k8s-dist-k11.md`, design row K11-2): an API
server's own compactor on a compactor machine of the shared cluster, `apiserver`'s
`etcd3.NewCompactor(cli, interval, clock.RealClock{}, nil)`, returned as the `compactorAPI` interface. Lean-first.

**The triple:** with the client `cl` of a K8s view `K` of the cluster (`k8sClient`, every member's KV names the
cluster's `γk`), its KV and watcher handles (`clientKvOk`, `clientWatchOk`) and a compactor machine's share
(`k8s_dist.cmpShare`, which gives `NewCompactor`'s contracts at `recorded := True`: `casOk_of_cinvD`,
`keyReadOk_of_cinvD`), in compaction mode with etcd's compactor off (`γk.cmp`, `γk.cret = 0`), `NewOwn` returns the
compactor `c` as the interface value (`isCompactor`, at the lower bound `0`): what `Sample.spec` takes.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CmpInv
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.EtcdClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_compactor

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver k8s

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]

/-- See the file header. -/
abbrev NewOwn.spec : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl : Loc) (K : K8sEtcd GF) (γk : KVNames) (γ : k8s_dist.CNamesD),
  (∀ x ∈ K.kvs, kvSame x γk) → γk.cmp = true → γk.cret = 0 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.compactor ∗
      (k8sClient K cl ∗ clientKvOk cl γk ∗ clientWatchOk cl γk ∗ k8s_dist.cmpShare γk γ) }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.compactor.NewOwn)) (Val #cl))
  {{ (c : Loc) (γc : CompactorNames),
      RET #(interface.mkOk (go.GoType.PointerType k8s_io.apiserver.pkg.storage.etcd3.compactor.ty) #c : GoInterface);
      isCompactor c cl γk (fun _ => iprop(True)) γc ∗ compactRevLb γc (W64 0) }}

end spec

end k8s_compactor
end EtcdGrove
end Perennial
