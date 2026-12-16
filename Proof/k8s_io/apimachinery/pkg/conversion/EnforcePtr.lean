/-
The trust boundary of `conversion.EnforcePtr` (see its spec).
-/
module

public import Spec.k8s_io.apimachinery.pkg.conversion.EnforcePtr
public import Proof.k8s_io.apimachinery.pkg.conversion.ImplOk
public import Proof.k8s_io.apimachinery.pkg.conversion.ImplOkWitness

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.k8s_io.apimachinery.pkg.conversion.Assumptions]
variable [reflect.Assumptions]

/-- `conversion.EnforcePtr.spec` from its trust-boundary axiom `conversion.EnforcePtr.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9b, 2026-12-15; until then this was the axiom). -/
theorem conversion.EnforcePtr.wp_proof [HasExt reflectExt] : conversion.EnforcePtr.spec (GF := GF) (hG := hG) := by
  unfold conversion.EnforcePtr.spec
  simp only [func_unfold]
  exact conversion.EnforcePtr.implOk

end proof

end EtcdGrove
end Perennial
