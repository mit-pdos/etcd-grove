/- Lean-first (no Rocq counterpart).

`ended(why)`: the result of a workload that ended without a check (`examples/k8s/dist/dist.go`). k8s-dist K8-35, a callee of `RunStore`: no caller relies on the
answer, so the post says nothing of it.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- See the file header. -/
abbrev ended.spec : Prop :=
  ∀ [github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions] (why : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.dist.ended)) (Val #why))
  {{ (r : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Result), RET #r; True }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
