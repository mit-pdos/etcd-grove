/-
The trust boundary of `reflect.Value.Addr` (see its spec).
(etcd-grove#94 pinP, 2026-12-16) Perennial pins the method table entry to an `opaque` body
(`Perennial/TrustedCode/reflect.lean`, goose `trusted`; `Value.TypeAssumptions.Addr_unfold`, and goose's
`ptr_Addr_unfold` wrapper, which loads the receiver and resolves `Value`'s `Addr`): the axiom is
`reflect.Value.Addr.implOk`, of that body, with the model witness `reflect.Value.Addr.implOk_witness`
(`ValueOf` of the `Value`'s `ptr`, in the model's own `reflect`), and `reflect.Value.Addr.wp_proof` is a
theorem from it. Until then the axiom was `reflect.Value.Addr.wp_proof` over the names-only entry.
-/
module

public import Spec.reflect.Value__Addr
public import Perennial.Proof.reflect.Results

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

/-- `reflect.Value.Addr.spec` of a body `impl` of `Value`'s (value-receiver) `Addr` in place of the table
entry: applied to the receiver `v` (which the pointer method's wrapper has loaded), then to `()`. -/
abbrev reflect.Value.Addr.implSpec (impl : val) : Prop :=
  ∀ (v : _root_.Perennial.reflect.Value) (T : go.GoType) (p : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ ⌜reflElem v T p⌝ }}
    (App (App (Val impl) (Val #v)) (Val #()))
  {{ (w : _root_.Perennial.reflect.Value), RET #w; ⌜reflPtr w T p⌝ }}

include sem in
/-- The trust boundary (see the spec's file header; go1.26.11 `reflect/value.go`, `(Value).Addr`: on an
addressable `Value` (`flagAddr`), the pointer `Value` `{ptrTo(v.typ()), v.ptr, fl | Pointer}`).
(etcd-grove#94 pinP, 2026-12-16) Stated of the `opaque` body `reflect.Value.Addr.impl`, to which
`reflect.Assumptions` pin the table entry; it takes `HasExt reflectExt`, as its witness does (the model's
`ValueOf`, #94 coordinator-E 7752184518). -/
axiom reflect.Value.Addr.implOk [_root_.Perennial.reflect.Assumptions] [HasExt reflectExt] :
  reflect.Value.Addr.implSpec (GF := GF) (hG := hG) _root_.Perennial.reflect.Value.Addr.impl

/-- **A model of `reflect.Value.Addr.impl`**: `ValueOf(v.ptr)`. The `ptr` of a `reflElem` of the `T` at `p`
is `any(p)` (`p : *T`), and the model's `ValueOf` of it is the `reflPtr` (`reflect.wp_ValueOf_reflPtr`, over
the model's translated `ValueOf`). -/
theorem reflect.Value.Addr.implOk_witness [_root_.Perennial.reflect.Assumptions] [HasExt reflectExt] :
    reflect.Value.Addr.implSpec (GF := GF) (hG := hG)
      (LamV "v" (Lam BAnon (App (Val (@! _root_.Perennial.reflect.ValueOf))
        (App (Val (GoInstruction (StructFieldGet _root_.Perennial.reflect.Value.underlying go!"ptr")))
          (Var "v"))))) := by
  intro v T p
  wp_start as %Hel
  obtain ⟨k, hk, rfl⟩ := Hel
  wp_pures
  have h := _root_.Perennial.reflect.wp_ValueOf_reflPtr (GF := GF) (hG := hG) T p
  rw [func_unfold] at h
  dsimp only
  wp_apply h $$ [$Hpkg]
  iintro %w %Hw
  iapply HΦ
  ipureintro
  exact Hw

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.reflect.Assumptions]

/-- `reflect.Value.Addr.spec` from the axiom on the body `reflect.Assumptions` pin the entry to. -/
theorem reflect.Value.Addr.wp_proof [HasExt reflectExt] :
    reflect.Value.Addr.spec (GF := GF) (hG := hG) := by
  intro vp dq v T p
  wp_start as ⟨Hvp, %Hel⟩
  wp_auto
  rw [method_unfold]
  wp_pures
  wp_apply (reflect.Value.Addr.implOk v T p) $$ [$Hpkg]
  · ipureintro; exact Hel
  iintro %w %Hw
  iapply HΦ
  iframe
  ipureintro
  exact Hw

end link

end EtcdGrove
end Perennial
