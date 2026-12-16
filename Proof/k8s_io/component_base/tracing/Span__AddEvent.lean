/-
The trust boundary (etcd-grove#94 N9a: an `opaque` body, the axiom `implOk` over it, `ImplOk.lean`) of `tracing.Span.AddEvent` (see its spec).
-/
module

public import Spec.k8s_io.component_base.tracing.Span__AddEvent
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

/-- `tracing.Span.AddEvent.spec` from its trust-boundary axiom `tracing.Span.AddEvent.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9a, 2026-12-15; until then this was the axiom). -/
theorem tracing.Span.AddEvent.wp_proof : tracing.Span.AddEvent.spec (GF := GF) (hG := hG) := by
  intro sp name attrs
  wp_start as Hpre
  wp_apply (tracing.Span.AddEvent.implOk sp name attrs) $$ [$Hpre]
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
