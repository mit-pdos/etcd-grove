/-
The proof of `sort.SliceIsSorted` (see its spec), over Perennial's translation of its body
(go1.26.11 `sort/slice.go:52-61`) and the model of `internal/reflectlite` it calls
(`reflectlite.ValueOf`, `Value.Len`: Perennial's `Proof/internal/reflectlite/`).

(etcd-grove#94 pinP2, 2026-12-16) Until then a trust-boundary axiom, `sort.SliceIsSorted.implOk`, of
the `opaque` body Perennial gave the function while `reflectlite.Value.Len` was outside its model
(`notes/axiom-review/pinP-e1.md`, option (a): "a shared model of `reflectlite.Value.Len` is needed");
Perennial's model now has `Value.Len` and translates `SliceIsSorted`, and the axiom is retired.
-/
module

public import Spec.sort.SliceIsSorted
public import Perennial.Spec.internal.reflectlite.ValueOf
public import Perennial.Spec.internal.reflectlite.Value__Len

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.sort.Assumptions]

theorem sort.SliceIsSorted.wp_proof
    (wp_ValueOf : _root_.Perennial.internal.reflectlite.ValueOf.spec (GF := GF) (hG := hG))
    (wp_Len : _root_.Perennial.internal.reflectlite.Value.Len.spec (GF := GF) (hG := hG)) :
    sort.SliceIsSorted.spec (GF := GF) (hG := hG) := by
  intro t s less P lt
  wp_start as ⟨%Hlen, HP, #Hless⟩
  try wp_auto
  have hk : go.kindOf (go.SliceType t) = some 23 := by simp [go.kindOf]
  have hd1 : reflect.directIfaceN 1 (go.SliceType t) = some false := by
    simpa [reflect.directKind] using
      reflect.directIfaceN_of_kind (t := go.SliceType t) (u := go.SliceType t) 0 hk
        (by omega) (by omega)
  wp_apply wp_ValueOf.1 (V := GoSlice) (t := go.SliceType t) (u := go.SliceType t) 23 1 false s hk
    (by simp [go.isInterfaceType]) hd1 as %xv Hxv
  unfold internal.reflectlite.valueOfRepr
  icases Hxv with (⟨%hd, %hxv⟩ | ⟨%q, ⟨%hd, %hxv⟩, Hq⟩)
  · exfalso
    obtain ⟨n, hd⟩ := hd
    cases n with
    | zero => simp [reflect.directIfaceN] at hd
    | succ n =>
      rw [reflect.directIfaceN_of_kind (t := go.SliceType t) (u := go.SliceType t) n hk
        (by omega) (by omega)] at hd
      simp [reflect.directKind] at hd
  subst hxv
  try wp_auto
  rw [MethodUnfold.method_unfold (t := go.PointerType internal.reflectlite.Value.ty) (m := go!"Len")]
  wp_call
  try wp_auto
  have hf : (W64 (23 : Nat) ||| W64 128) &&& W64 31 = W64 23 := by decide
  wp_apply wp_Len (S := go.SliceType t) (E := t)
    (internal.reflectlite.Value.mk (go.tok (go.SliceType t))
      (interface.mkOk (go.PointerType (go.SliceType t)) #q) (W64 (23 : Nat) ||| W64 128))
    q (DFrac.own 1) s rfl rfl hf $$ [Hq] as Hq
  · iexact Hq
  try wp_auto
  ihave HI : (∃ (iv : w64), "i" ∷ i_ptr ↦ iv ∗ "HP" ∷ P ∗
      "%Hi" ∷ ⌜-1 ≤ sint.Z iv ∧ sint.Z iv < sint.Z s.len ∧
        ∀ k : Nat, sint.Z iv < k → k < sint.nat s.len → lt k (k - 1) = false⌝ : IProp GF) $$ [i HP]
  · iexists (s.len - W64 1)
    iframe
    ipureintro
    refine ⟨by word, by word, fun k h1 h2 => ?_⟩
    exfalso
    have h3 : sint.Z (s.len - W64 1) = sint.Z s.len - 1 := by word
    have h4 : k < (sint.Z s.len).toNat := h2
    omega
  wp_for HI
  wp_if_destruct
  · obtain ⟨Hi1, Hi2, Hi3⟩ := Hi
    have hb : 0 ≤ sint.Z iv ∧ sint.Z iv < sint.Z s.len ∧ 0 ≤ sint.Z (iv - W64 1) ∧
        sint.Z (iv - W64 1) < sint.Z s.len := by word
    wp_bind (App (App (Val #less) _) _)
    iapply Hless $$ %iv %(iv - W64 1) %_ %hb HP
    iintro HP
    have hsub : sint.nat (iv - W64 1) = sint.nat iv - 1 := by word
    cases hlt : lt (sint.nat iv) (sint.nat (iv - W64 1))
    · wp_auto
      wp_for_post
      iframe
      iexists (iv - W64 1)
      iframe
      ipureintro
      refine ⟨by word, by word, fun k hk1 hk2 => ?_⟩
      by_cases hk : (k : Int) = sint.Z iv
      · have hn : sint.nat iv = (sint.Z iv).toNat := rfl
        have hk' : k = sint.nat iv := by omega
        subst hk'
        rw [← hsub]
        exact hlt
      · have h3 : sint.Z (iv - W64 1) = sint.Z iv - 1 := by word
        exact Hi3 k (by omega) hk2
    · wp_auto
      wp_for_post
      iapply HΦ
      iframe
      ipureintro
      constructor
      · intro h; cases h
      · intro h
        have hn : sint.nat iv = (sint.Z iv).toNat := rfl
        have hl : sint.nat s.len = (sint.Z s.len).toNat := rfl
        have h0 : sint.Z (W64 0) = 0 := rfl
        have h1 := h (sint.nat iv) (by omega) (by have := Hi2; omega)
        rw [← hsub, hlt] at h1
        cases h1
  · obtain ⟨Hi1, Hi2, Hi3⟩ := Hi
    iapply HΦ
    iframe
    ipureintro
    simp only [true_iff]
    intro k hk1 hk2
    exact Hi3 k (by word) hk2

end proof

end EtcdGrove
end Perennial
