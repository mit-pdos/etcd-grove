/-
The trust boundary (etcd-grove#94 N9a: an `opaque` body, the axiom `implOk` over it, `ImplOk.lean`) of `tracing.Start` (see its spec).
-/
module

public import Spec.k8s_io.component_base.tracing.Start
public import Proof.k8s_io.component_base.tracing.ImplOkWitness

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
variable [package_sem : k8s_io.component_base.tracing.Assumptions]

/-- `tracing.Start.spec` from its trust-boundary axiom `tracing.Start.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9a, 2026-12-15; until then this was the axiom). -/
theorem tracing.Start.wp_proof [_root_.Perennial.context.Assumptions] : tracing.Start.spec (GF := GF) (hG := hG) := by
  unfold tracing.Start.spec
  simp only [func_unfold]
  exact tracing.Start.implOk

end proof

end EtcdGrove
end Perennial
