/-
The trust boundary (etcd-grove#94 N9a: an `opaque` body, the axiom `implOk` over it, `ImplOk.lean`): `Spec/k8s_io/utils/trace/Trace__LogIfLong.lean` (the method only logs). Lean-first.
-/
module

public import Spec.k8s_io.utils.trace.Trace__LogIfLong
public import Proof.k8s_io.utils.trace.ImplOkWitness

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
variable [package_sem : k8s_io.utils.trace.Assumptions]

/-- `trace.Trace.LogIfLong.spec` from its trust-boundary axiom `trace.Trace.LogIfLong.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9a, 2026-12-15; until then this was the axiom). -/
theorem trace.Trace.LogIfLong.wp_proof : trace.Trace.LogIfLong.spec (GF := GF) (hG := hG) := by
  intro t d
  wp_start as Hpre
  wp_apply (trace.Trace.LogIfLong.implOk t d) $$ [$Hpre]
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
