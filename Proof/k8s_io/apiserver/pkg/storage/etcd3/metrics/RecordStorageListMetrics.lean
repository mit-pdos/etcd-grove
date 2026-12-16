/-
The trust boundary (etcd-grove#94 N9a: an `opaque` body, the axiom `implOk` over it, `ImplOk.lean`) of `metrics.RecordStorageListMetrics` (see its spec).
-/
module

public import Spec.k8s_io.apiserver.pkg.storage.etcd3.metrics.RecordStorageListMetrics
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.metrics.ImplOkWitness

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
variable [package_sem : k8s_io.apiserver.pkg.storage.etcd3.metrics.Assumptions]

/-- `metrics.RecordStorageListMetrics.spec` from its trust-boundary axiom `metrics.RecordStorageListMetrics.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9a, 2026-12-15; until then this was the axiom). -/
theorem metrics.RecordStorageListMetrics.wp_proof : metrics.RecordStorageListMetrics.spec (GF := GF) (hG := hG) := by
  unfold metrics.RecordStorageListMetrics.spec
  simp only [func_unfold]
  exact metrics.RecordStorageListMetrics.implOk

end proof

end EtcdGrove
end Perennial
