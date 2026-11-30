/-
`NewShared(cli)` (`examples/k8s/compactor/export.go`; K11 of `notes/k8s-dist-k11.md`, design row K11-2): the
process's compactor of `cli`'s endpoints on a compactor machine of the shared cluster, `apiserver`'s
`etcd3.StartCompactorPerEndpoint(cli, interval)`, returned as the `compactorAPI` interface. Lean-first.

**The triple:** as `NewOwn.spec`, plus the registry's claims of the view's endpoints at `recorded := True`
(`epOf`, from the machine's own registry authority, `epOf_alloc`), `NewShared` returns a compactor `c` of some
client `cl'` (the registry's, possibly another API server's) as the interface value (`isCompactor`, at the lower
bound `0`): what `Sample.spec` takes.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CmpInv
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.RegistryDefs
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
abbrev NewShared.spec : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl : Loc) (K : K8sEtcd GF) (γk : KVNames) (γ : k8s_dist.CNamesD),
  (∀ x ∈ K.kvs, kvSame x γk) → γk.cmp = true → γk.cret = 0 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.compactor ∗ levelTok 0 ∗
      (k8sClient K cl ∗ clientKvOk cl γk ∗ clientWatchOk cl γk ∗ k8s_dist.cmpShare γk γ ∗
        [∗list] ep ∈ K.eps, epOf ep γk (fun _ => iprop(True))) }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.compactor.NewShared)) (Val #cl))
  {{ (c : Loc), RET #(interface.mkOk (go.GoType.PointerType k8s_io.apiserver.pkg.storage.etcd3.compactor.ty) #c :
      GoInterface); levelTok 0 ∗ (∃ (cl' : Loc) (γc : CompactorNames),
      isCompactor c cl' γk (fun _ => iprop(True)) γc ∗ compactRevLb γc (W64 0)) }}

end spec

end k8s_compactor
end EtcdGrove
end Perennial
