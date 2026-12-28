/-
Proof of `Spec/k8s_io/apimachinery/pkg/conversion/EnforcePtr.lean` (`pkg/conversion/helper.go:27`; 2026-12-28, until then a
trust-boundary axiom over an opaque body), over Perennial's `reflect`: `ValueOf` of a `*T` is of kind `Pointer`, not nil,
and its `Elem` is the addressable `Value` of the `T`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.k8s_io.apimachinery.pkg.conversion.EnforcePtr
public import Perennial.Proof.reflect.Results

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

theorem conversion.EnforcePtr.wp_proof [HasExt reflectExt] : conversion.EnforcePtr.spec (GF := GF) (hG := hG) := by
  intro T p hm hk
  obtain ⟨k, hk⟩ := hk
  haveI : go.NotLayoutModelled T := ⟨hm⟩
  wp_start as %Hp
  wp_auto
  wp_apply (_root_.Perennial.reflect.wp_ValueOf_reflPtr T p) as %w %Hw
  wp_apply (_root_.Perennial.reflect.Value.wp_Kind_reflPtr w T p Hw)
  wp_apply (_root_.Perennial.reflect.Value.wp_IsNil_reflPtr w T p Hw)
  simp only [Hp, decide_false]
  wp_auto
  wp_apply (_root_.Perennial.reflect.Value.wp_Elem_reflPtr w T p k Hw hk Hp) as %e %He
  iapply HΦ
  ipureintro
  exact ⟨rfl, He⟩

end proof

end EtcdGrove
end Perennial
