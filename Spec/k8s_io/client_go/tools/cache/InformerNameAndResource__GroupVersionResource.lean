/-
`(&n).GroupVersionResource()` (`identity.go`): its resource (the value method through the pointer's method set). Lean-first; phase 4 of `notes/k8s-daemonset-plan.md` (the informers' FIFO).
-/
module

public import Proof.k8s_io.client_go.tools.cache.FIFODefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace cache

open Iris Iris.BI k8s_io.client_go.tools.cache

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.client_go.tools.cache.Assumptions]

/-- **`(&n).GroupVersionResource()`** of a variable `l ↦{dq} n`: its resource. -/
abbrev InformerNameAndResource.GroupVersionResource.spec : Prop :=
  ∀ (n : InformerNameAndResource),
  {{ (True : IProp GF) }}
    (App (Val (n @!! InformerNameAndResource.ty @!! go!"GroupVersionResource")) (Val #()))
  {{ RET #n.gvr'; True }}

end spec

end cache
end EtcdGrove
end Perennial
