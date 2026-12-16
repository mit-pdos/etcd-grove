/-
The trust boundary of `wait.Jitter` (see its spec).
-/
module

public import Spec.k8s_io.apimachinery.pkg.util.wait.Jitter
public import Proof.k8s_io.apimachinery.pkg.util.wait.ImplOkWitness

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
variable [package_sem : _root_.Perennial.k8s_io.apimachinery.pkg.util.wait.Assumptions]

/- The trust boundary (see the spec's file header). -/
/-- `wait.Jitter.spec` from its trust-boundary axiom `wait.Jitter.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9b, 2026-12-15; until then this was the axiom). -/
theorem wait.Jitter.wp_proof : wait.Jitter.spec (GF := GF) (hG := hG) := by
  unfold wait.Jitter.spec
  simp only [func_unfold]
  exact wait.Jitter.implOk

end proof

end EtcdGrove
end Perennial
