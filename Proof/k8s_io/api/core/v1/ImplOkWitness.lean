/-
**Witnesses of `k8s.io/api/core/v1`'s `implOk` axioms** (etcd-grove#94 N9b, 2026-12-15): `X.implSpec` of a concrete
model body, proved in every semantics instance with Lean's three axioms only, so that reading the opaque
`X.impl` as the model turns the axiom into a theorem (coordinator-E 7742304004, 7742502006).
`Resource`: the model returns the zero `GroupResource`. `Node.DeepCopyObject`, `Pod.DeepCopyObject` have none (`notes/axiom-review/pinN9b-k8s.md`).
-/
module

public import Proof.k8s_io.api.core.v1.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace corev1

open Iris Iris.BI Iris.ProofMode

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.api.core.v1.Assumptions]

/-- `Resource`'s model: it returns the zero `GroupResource` (the post says only that it returns one). -/
theorem Resource.implOk_witness :
    Resource.implSpec (GF := GF) (hG := hG)
      (λ: "r", #(zero_val k8s_io.apimachinery.pkg.runtime.schema.GroupResource) : val) := by
  intro r
  wp_start
  iapply HΦ
  ipureintro; trivial

end witnesses

end corev1
end EtcdGrove
end Perennial
