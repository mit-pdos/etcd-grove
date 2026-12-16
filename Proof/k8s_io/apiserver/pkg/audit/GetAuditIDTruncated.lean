/-
The trust boundary of `audit.GetAuditIDTruncated` (see its spec).
-/
module

public import Spec.k8s_io.apiserver.pkg.audit.GetAuditIDTruncated
public import Proof.k8s_io.apiserver.pkg.audit.ImplOkWitness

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
variable [package_sem : _root_.Perennial.k8s_io.apiserver.pkg.audit.Assumptions]

/- The trust boundary (see the spec's file header). -/
/-- `audit.GetAuditIDTruncated.spec` from its trust-boundary axiom `audit.GetAuditIDTruncated.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9b, 2026-12-15; until then this was the axiom). -/
theorem audit.GetAuditIDTruncated.wp_proof : audit.GetAuditIDTruncated.spec (GF := GF) (hG := hG) := by
  unfold audit.GetAuditIDTruncated.spec
  simp only [func_unfold]
  exact audit.GetAuditIDTruncated.implOk

end proof

end EtcdGrove
end Perennial
