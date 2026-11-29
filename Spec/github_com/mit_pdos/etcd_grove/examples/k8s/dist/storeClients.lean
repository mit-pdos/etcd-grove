/- Lean-first (no Rocq counterpart).

`storeClients(w)` (`examples/k8s/dist`): the store's clients, `w.Clients + w.Watchers` (Go's wrapping `int` addition). K12 step S2, a callee of `WellFormed`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.DeploymentDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.k8s

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : dist.Assumptions]

/-- See the file header. -/
abbrev storeClients.spec : Prop :=
  ∀ (w : dist.Workload),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist }}
    (App (Val (@! dist.storeClients)) (Val #w))
  {{ RET #(w.Clients' + w.Watchers'); True }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
