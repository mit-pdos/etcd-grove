/-
The trust boundary (etcd-grove#94 N9a: an `opaque` body, the axiom `implOk` over it, `ImplOk.lean`) of `klog.Warningf` (see its spec).
-/
module

public import Spec.k8s_io.klog.v2.Warningf
public import Proof.k8s_io.klog.v2.ImplOkWitness

@[expose] public section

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

/-- `klog.Warningf.spec` from its trust-boundary axiom `klog.Warningf.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9a, 2026-12-15; until then this was the axiom). -/
theorem klog.Warningf.wp_proof : klog.Warningf.spec (GF := GF) (hG := hG) := by
  unfold klog.Warningf.spec
  simp only [func_unfold]
  exact klog.Warningf.implOk

end proof

end EtcdGrove
end Perennial
