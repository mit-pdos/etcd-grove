/- Lean-first (no Rocq counterpart).

`SetFeatures()` (`examples/k8s/etcd3/export.go`): `noStreaming() && watchList()`, the feature gates the store
needs. k8s-dist K8-35, a callee of `k8s/dist.RunStore`, whose machine runs no store: the post says nothing.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.ExportL

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- See the file header. -/
abbrev SetFeatures.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.SetFeatures)) (Val #()))
  {{ (b : Bool), RET #b; True }}

end spec

end k8s_etcd3
end EtcdGrove
end Perennial
