/-
The trust boundary (etcd-grove#94 N9a: an `opaque` body, the axiom `implOk` over it, `ImplOk.lean`) of component-base's `HistogramVec.WithContext` (see its spec).
-/
module

public import Spec.k8s_io.component_base.metrics.HistogramVec__WithContext
public import Proof.k8s_io.component_base.metrics.ImplOkWitness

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
variable [package_sem : k8s_io.component_base.metrics.Assumptions]

/-- `kmetrics.HistogramVec.WithContext.spec` from its trust-boundary axiom `kmetrics.HistogramVec.WithContext.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9a, 2026-12-15; until then this was the axiom). -/
theorem kmetrics.HistogramVec.WithContext.wp_proof : kmetrics.HistogramVec.WithContext.spec (GF := GF) (hG := hG) := by
  intro hv ls ctx
  wp_start as Hpre
  wp_apply (kmetrics.HistogramVec.WithContext.implOk hv ls ctx) $$ [$Hpre] as %vc Hvc
  iapply HΦ
  rw [kmetrics.histCtxOk_eq]
  iexact Hvc

end proof

end EtcdGrove
end Perennial
