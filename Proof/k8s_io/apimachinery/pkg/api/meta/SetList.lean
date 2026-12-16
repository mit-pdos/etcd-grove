/-
The trust boundary of `meta.SetList` (see its spec, `Spec.k8s_io.apimachinery.pkg.api.meta.SetList`; reviewed:
`notes/axiom-review/k8s-7g-trust.md`).
-/
module

public import Spec.k8s_io.apimachinery.pkg.api.meta.SetList
public import Proof.k8s_io.apimachinery.pkg.api.meta.ImplOk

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
variable [package_sem : k8s_io.apimachinery.pkg.api.«meta».Assumptions]

/- **Trust-boundary assumption** (an axiom, not a proof): `meta.SetList` on the driver's `*ObjList` and `*Obj` objects sets `Items` to a fresh non-nil slice of the objects' structs and returns `nil`; why that is true of Go is in the
spec's file header, with its Go tests. -/
/-- `meta.SetList.spec_objList` from its trust-boundary axiom `meta.SetList.implOk_objList` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9b, 2026-12-15; until then this was the axiom). -/
theorem meta.SetList.wp_proof_objList : meta.SetList.spec_objList (GF := GF) (hG := hG) := by
  unfold meta.SetList.spec_objList
  simp only [func_unfold]
  exact meta.SetList.implOk_objList

end proof

end EtcdGrove
end Perennial
