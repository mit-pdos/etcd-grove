/-
The trust boundary of `reflect.Copy` (see its spec).
(etcd-grove#94 pinP, 2026-12-16) Perennial pins the function table entry to an `opaque` body
(`Perennial/TrustedCode/reflect.lean`, goose `trusted`; `reflect.Assumptions.Copy_unfold`): the axiom is
`reflect.Copy.implOk`, of that body, and `reflect.Copy.wp_proof` is a theorem from it. No witness: its
post is over the opaque `reflSliceV` (`Proof/reflect/Values.lean`, shared with the `MakeSlice`/`Append`
axioms) and copies typed elements between slices, so a witness needs a shared model of a slice's
`reflect.Value` and of `typedslicecopy` (#94 option (a), coordinator-E 7742572960;
`notes/axiom-review/pinP-e2.md`).
-/
module

public import Spec.reflect.Copy

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode reflectM

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- `reflect.Copy.spec` (`Spec/reflect/Copy.lean`) of a body `impl` in place of the table entry. -/
abbrev reflect.Copy.implSpec (impl : val) : Prop :=
  ∀ (w : _root_.Perennial.reflect.Value) (sd : GoSlice) (ds : List github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj)
    (v : _root_.Perennial.reflect.Value) (p : Loc) (dq dq' : DFrac) (ss : GoSlice)
    (os : List github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj),
  {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗
      ⌜reflSliceV w github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty sd ∧
        reflElem v (go.GoType.SliceType github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Obj.ty) p⌝ ∗
      sd ↦* ds ∗ p ↦{dq} ss ∗ ss ↦*{dq'} os }}
    (App (App (Val impl) (Val #w)) (Val #v))
  {{ RET #(W64 (min ds.length os.length : Int)); p ↦{dq} ss ∗ ss ↦*{dq'} os ∗
      sd ↦* (os.take ds.length ++ ds.drop os.length) }}

include sem package_sem in
/-- The trust boundary (see the spec's file header; go1.26.11 `reflect/value.go`, `Copy`).
(etcd-grove#94 pinP, 2026-12-16) Stated of the `opaque` body `reflect.Copy.impl`, to which
`reflect.Assumptions` pin the table entry; it takes the classes of the old axiom
`reflect.Copy.wp_proof`. -/
axiom reflect.Copy.implOk [_root_.Perennial.reflect.Assumptions] :
  reflect.Copy.implSpec (GF := GF) (hG := hG) _root_.Perennial.reflect.Copy.impl

/-- `reflect.Copy.spec` from the axiom on the body `reflect.Assumptions` pin the entry to. -/
theorem reflect.Copy.wp_proof [_root_.Perennial.reflect.Assumptions] : reflect.Copy.spec (GF := GF) (hG := hG) := by
  unfold reflect.Copy.spec
  simp only [func_unfold]
  exact reflect.Copy.implOk

end proof

end EtcdGrove
end Perennial
