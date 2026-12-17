/-
The trust boundary of `metav1.LabelSelectorAsSelector` (see its spec).
-/
module

public import Spec.k8s_io.apimachinery.pkg.apis.meta.v1.LabelSelectorAsSelector
public import Proof.k8s_io.apimachinery.pkg.apis.meta.v1.ImplOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace labels

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.k8s_io.apimachinery.pkg.apis.«meta».v1.Assumptions]
variable [labels_sem : _root_.Perennial.k8s_io.apimachinery.pkg.labels.Assumptions]

/- The trust boundary (see the spec's file header). -/
/-- `LabelSelectorAsSelector.spec` from its trust-boundary axiom `LabelSelectorAsSelector.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9b, 2026-12-15; until then this was the axiom). -/
theorem LabelSelectorAsSelector.wp_proof : LabelSelectorAsSelector.spec (GF := GF) (hG := hG) := by
  unfold LabelSelectorAsSelector.spec
  simp only [func_unfold]
  exact LabelSelectorAsSelector.implOk

end proof

end labels
end EtcdGrove
end Perennial
