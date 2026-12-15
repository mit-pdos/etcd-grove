/-
The trust boundary (etcd-grove#94 N9a: an `opaque` body, the axiom `implOk` over it, `ImplOk.lean`): `Spec/k8s_io/klog/v2/Background.lean`. Lean-first.
-/
module

public import Spec.k8s_io.klog.v2.Background
public import Proof.k8s_io.klog.v2.ImplOkWitness

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.klog.v2.Assumptions]

/-- `klog.Background.spec` from its trust-boundary axiom `klog.Background.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9a, 2026-12-15; until then this was the axiom). -/
theorem klog.Background.wp_proof : klog.Background.spec (GF := GF) (hG := hG) := by
  unfold klog.Background.spec
  simp only [func_unfold]
  exact klog.Background.implOk

end proof

end EtcdGrove
end Perennial
