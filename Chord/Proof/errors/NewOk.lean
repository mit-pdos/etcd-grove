/- Lean-first (no Rocq counterpart).

The proof of `errors.NewOk.spec` (`Chord/Spec/errors/NewOk.lean`), over Perennial's translation of
`errors.New` (as Perennial's `errors.New.wp_proof`).
-/
module

public import Chord.Spec.errors.NewOk

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : errors.Assumptions]

theorem errors.NewOk.wp_proof : errors.NewOk.spec (GF := GF) (hG := hG) := by
  intro msg
  wp_start
  wp_auto
  wp_alloc x as Hx
  iStructNamed Hx
  ipersist s
  wp_auto
  iapply HΦ
  simp only [fmt.argOk]
  iright; ileft
  isplitl
  · rw [fmt.stringMethodSpec_unfold]
    imodintro
    iintro %Φ HΦ
    dsimp only
    rw [method_unfold]
    wp_auto
    iexact HΦ
  · ipureintro
    have h1 := (go.MethodSetIs.method_set_is
      (t := go.GoType.PointerType errors.errorString.ty) go!"Format")
    have h2 := (go.MethodSetIs.method_set_is
      (t := go.GoType.PointerType errors.errorString.ty) go!"Error")
    simp only [go.methodSetLookup] at h1 h2
    exact ⟨by simpa using h1, by simpa [fmt.noArgStringSig] using h2⟩

end proof

end Perennial
