/-
The trust boundary of `apimeta.GetItemsPtr` (see its spec).
-/
module

public import Spec.k8s_io.apimachinery.pkg.api.meta.GetItemsPtr
public import Proof.k8s_io.apimachinery.pkg.api.meta.ImplOkWitness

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
variable [package_sem : k8s_io.apimachinery.pkg.api.«meta».Assumptions]
variable [dpkg : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- `apimeta.GetItemsPtr.spec` from its trust-boundary axiom `apimeta.GetItemsPtr.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9b, 2026-12-15; until then this was the axiom). -/
theorem apimeta.GetItemsPtr.wp_proof : apimeta.GetItemsPtr.spec (GF := GF) (hG := hG) := by
  unfold apimeta.GetItemsPtr.spec
  simp only [func_unfold]
  exact apimeta.GetItemsPtr.implOk

end proof

end EtcdGrove
end Perennial
