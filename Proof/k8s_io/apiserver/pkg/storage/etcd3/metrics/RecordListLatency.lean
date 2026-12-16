/-
The trust boundary (etcd-grove#94 N9a: an `opaque` body, the axiom `implOk` over it, `ImplOk.lean`) of `metrics.RecordListLatency` (see its spec).
-/
module

public import Spec.k8s_io.apiserver.pkg.storage.etcd3.metrics.RecordListLatency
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

/-- `metrics.RecordListLatency.spec` from its trust-boundary axiom `metrics.RecordListLatency.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9a, 2026-12-15; until then this was the axiom). -/
theorem metrics.RecordListLatency.wp_proof : metrics.RecordListLatency.spec (GF := GF) (hG := hG) := by
  unfold metrics.RecordListLatency.spec
  simp only [func_unfold]
  exact metrics.RecordListLatency.implOk

end proof

end EtcdGrove
end Perennial
