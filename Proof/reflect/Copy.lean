/-
The trust boundary of `reflect.Copy` (see its spec).
(etcd-grove#94 pinP, 2026-12-16) Perennial pinned the function table entry to an `opaque` body; the axiom is
`reflect.Copy.implOk`, of that body, and `reflect.Copy.wp_proof` is a theorem from it.
(etcd-grove#94 pinP2, 2026-12-16) Perennial now models `Copy` on slices (`goose/model/overlay/reflect/copy.go`,
translated: `reflect.Copy.impl` is its translation, no longer an opaque), so the axiom is a statement about a
translated body. It is not proved yet: its premise `reflSliceV w Obj sd` is opaque (`Proof/reflect/Values.lean`,
shared with the `MakeSlice`/`Append`/`Value.Set` axioms), and the model's `Copy` reads the destination slice through
the `Value`'s box (`w.ptr`, a pointer-any to a variable holding `sd`), which a pure `reflSliceV` cannot describe:
the proof needs `reflSliceV` defined over Perennial's model as that box's persistent points-to (a spec-vocabulary
change of `MakeSlice`, `Append`, `Value.Set`, `Copy` and their k8s callers; `notes/axiom-review/pinP2-refl.md`);
then the axiom is an instance of Perennial's proved `reflect.Copy.spec` (`reflect.wp_Copy`).
It takes the reflection extension (2026-12-23): the translated body's `reflectcore` operations have no
step without it (`notes/axiom-review/reflect-stuck.md`).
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
axiom reflect.Copy.implOk [HasExt reflectExt] [_root_.Perennial.reflect.Assumptions] :
  reflect.Copy.implSpec (GF := GF) (hG := hG) _root_.Perennial.reflect.Copy.impl

/-- `reflect.Copy.spec` from the axiom on the body `reflect.Assumptions` pin the entry to. -/
theorem reflect.Copy.wp_proof [HasExt reflectExt] [_root_.Perennial.reflect.Assumptions] : reflect.Copy.spec (GF := GF) (hG := hG) := by
  unfold reflect.Copy.spec
  simp only [func_unfold]
  exact reflect.Copy.implOk

end proof

end EtcdGrove
end Perennial
