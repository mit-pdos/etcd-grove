/-
The trust boundary (etcd-grove#94 N9a: an `opaque` body, the axiom `implOk` over it, `ImplOk.lean`) of `metrics.OperationLatencyTracker.Record` (see its spec).
-/
module

public import Spec.k8s_io.apiserver.pkg.storage.etcd3.metrics.OperationLatencyTracker__Record
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.metrics.ImplOkWitness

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
variable [package_sem : k8s_io.apiserver.pkg.storage.etcd3.metrics.Assumptions]

/-- `metrics.OperationLatencyTracker.Record.spec` from its trust-boundary axiom `metrics.OperationLatencyTracker.Record.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9a, 2026-12-15; until then this was the axiom). -/
theorem metrics.OperationLatencyTracker.Record.wp_proof : metrics.OperationLatencyTracker.Record.spec (GF := GF) (hG := hG) := by
  intro t err start
  wp_start as Hpre
  wp_apply (metrics.OperationLatencyTracker.Record.implOk t err start) $$ [$Hpre]
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
