/-
The trust boundary (etcd-grove#94 N9a: an `opaque` body, the axiom `implOk` over it, `ImplOk.lean`) of `metrics.RecordEtcdEvent` (see its spec; T5-f, approved by etcd-grove-81 with D7).
-/
module

public import Spec.k8s_io.apiserver.pkg.storage.etcd3.metrics.RecordEtcdEvent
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

/-- `metrics.RecordEtcdEvent.spec` from its trust-boundary axiom `metrics.RecordEtcdEvent.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9a, 2026-12-15; until then this was the axiom). -/
theorem metrics.RecordEtcdEvent.wp_proof : metrics.RecordEtcdEvent.spec (GF := GF) (hG := hG) := by
  unfold metrics.RecordEtcdEvent.spec
  simp only [func_unfold]
  exact metrics.RecordEtcdEvent.implOk

end proof

end EtcdGrove
end Perennial
