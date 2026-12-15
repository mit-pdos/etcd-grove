/-
Proof of `Spec/k8s_io/api/apps/v1/Resource.lean`. Trust boundary (names-only).
-/
module

public import Spec.k8s_io.api.apps.v1.Resource
public import Proof.k8s_io.api.apps.v1.ImplOkWitness

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace appsv1

open Iris Iris.BI Iris.ProofMode 

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.api.apps.v1.Assumptions]

/- Trust boundary: `Resource` is names-only (`k8s.io/api/apps/v1`); it builds a struct
literal and returns. -/
/-- `Resource.spec` from its trust-boundary axiom `Resource.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9b, 2026-12-15; until then this was the axiom). -/
theorem Resource.wp_proof : Resource.spec (GF := GF) (hG := hG) := by
  unfold Resource.spec
  simp only [func_unfold]
  exact Resource.implOk

end proof

end appsv1
end EtcdGrove
end Perennial
