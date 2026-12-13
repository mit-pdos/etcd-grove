/- Lean-first (no Rocq counterpart).

The proof of `trimSlice.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.trimSlice

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem trimSlice.wp_proof : trimSlice.spec (GF := GF) (hG := hG) := by
  intro sl ps dq
  wp_start as Hsl
  ihave %Hlen := ownSlice_len $$ Hsl
  ihave %Hwf := ownSlice_wf $$ Hsl
  wp_auto
  wp_if_destruct
  · -- nil: returned as it is
    have hl0 : ps.length = 0 := by rw [Hlen.1]; rfl
    have hps : ps = [] := List.eq_nil_of_length_eq_zero hl0
    subst hps
    iapply HΦ
    iexists 0
    simp only [List.take_nil]
    iframe Hsl
    ipureintro; simp
  have hlt : ps.length < 2 ^ 63 := by have := Hlen.1; word
  ihave HI : (∃ m : Nat, "idx" ∷ idx_ptr ↦ (W64 ((m : Int) - 1)) ∗ "vn" ∷ vn_ptr ↦ sl ∗
      "Hsl" ∷ sl ↦*{dq} ps ∗ "%Hm" ∷ ⌜m ≤ ps.length ∧ ∀ p ∈ ps.drop m, p = null⌝ : IProp GF)
      $$ [idx vn Hsl]
  · iexists ps.length
    have hw : sl.len - W64 1 = W64 ((ps.length : Int) - 1) := by have := Hlen.1; have := Hlen.2; word
    rw [hw]
    iframe idx vn Hsl
    ipureintro; simp
  wp_for HI
  obtain ⟨Hmle, Hmd⟩ := Hm
  -- the exit, with `k = m`
  have hexit : ∀ (hk : 0 < m → ps[m - 1]? ≠ some null),
      ⊢ (∀ sl', (∃ k, sl' ↦*{dq} List.take k ps ∗
          ⌜k ≤ ps.length ∧ (∀ (p : Loc), p ∈ List.drop k ps → p = null) ∧
            (0 < k → ps[k - 1]? ≠ some null)⌝) -∗ Φ #sl') -∗
        «$res0_ptr» ↦ zero_val GoSlice -∗ idx_ptr ↦ W64 ((m : Int) - 1) -∗ vn_ptr ↦ sl -∗
        sl ↦*{dq} ps -∗
        WP (exceptionDo
          (executeVal ;;;
            let: "$r0" :=
              let: "$s" := ![go.GoType.SliceType (go.GoType.PointerType Vnode.ty)] #vn_ptr in
                (Slice (go.GoType.SliceType (go.GoType.PointerType Vnode.ty)))
                  (("$s", #(W64 0)), ![go.int] #idx_ptr +⟨go.int⟩ #(W64 1)) in
              do: #«$res0_ptr» <-[go.GoType.SliceType (go.GoType.PointerType Vnode.ty)] "$r0" ;;;
                return: #()) ;;
          ![go.GoType.SliceType (go.GoType.PointerType Vnode.ty)] #«$res0_ptr») {{ Φ }} := by
    intro hk
    iintro HΦ Hres idx vn Hsl
    wp_auto
    have hw : W64 ((m : Int) - 1) + W64 1 = W64 (m : Int) := by word
    have hc : sint.Z sl.len ≤ sint.Z sl.cap := Hwf.2
    have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 (m : Int)) ∧
        sint.Z (W64 (m : Int)) ≤ sint.Z sl.cap := by
      refine ⟨by word, by word, ?_⟩
      have := Hlen.1; have := Hlen.2; word
    rw [hw]
    simp only [hb, and_self, ↓reduceIte]
    wp_auto
    have hb2 : 0 ≤ sint.Z (W64 (m : Int)) ∧ sint.Z (W64 (m : Int)) ≤ sint.Z (W64 (m : Int)) ∧
        sint.Z (W64 (m : Int)) ≤ sint.Z sl.len := by
      refine ⟨by word, Int.le_refl _, ?_⟩
      have := Hlen.1; have := Hlen.2; word
    icases (ownSlice_slice (V := Loc) (W64 (m : Int)) (W64 (m : Int)) sl dq ps hb2).1 $$ Hsl with ⟨Hk, -, -⟩
    have hsm : sint.nat (W64 (m : Int)) = m := by word
    rw [hsm]
    iapply HΦ
    iexists m
    iframe Hk
    ipureintro; exact ⟨Hmle, Hmd, hk⟩
  by_cases hm : 0 < m
  · have hc : sint.Z (W64 0) ≤ sint.Z (W64 ((m : Int) - 1)) := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have hi0 : 0 ≤ sint.Z (W64 ((m : Int) - 1)) := by word
    have hlt2 : sint.Z (W64 ((m : Int) - 1)) < sint.Z sl.len := by
      have := Hlen.1; have := Hlen.2; word
    simp only [hi0, hlt2, and_self, ↓reduceIte]
    have hsi : (sint.Z (W64 ((m : Int) - 1))).toNat = m - 1 := by word
    obtain ⟨x, hx⟩ : ∃ x, ps[m - 1]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    wp_apply (wp_load_slice_index sl (sint.Z (W64 ((m : Int) - 1))) ps dq x hi0) $$ [Hsl] as Hsl
    · iframe; ipureintro; rw [hsi]; exact hx
    by_cases hxn : x = null
    · rw [decide_eq_true hxn]
      cleanup_bool_decide
      wp_auto
      wp_for_post
      iframe
      iexists (m - 1)
      have hw : W64 ((m : Int) - 1) - W64 1 = W64 (((m - 1 : Nat) : Int) - 1) := by word
      rw [hw]
      iframe
      ipureintro
      refine ⟨by omega, ?_⟩
      intro p hp
      have he : ps.drop (m - 1) = x :: ps.drop m := by
        rw [List.drop_eq_getElem_cons (by omega)]
        have := List.getElem?_eq_some_iff.mp hx
        obtain ⟨_, h⟩ := this
        have hm1 : m - 1 + 1 = m := by omega
        rw [h, hm1]
      rw [he] at hp
      rcases List.mem_cons.mp hp with h | h
      · rw [h]; exact hxn
      · exact Hmd p h
    · rw [decide_eq_false hxn]
      cleanup_bool_decide
      iapply (hexit (fun _ => by rw [hx]; intro h; exact hxn (Option.some.inj h))) $$ HΦ «$res0» idx vn Hsl
  · have hc : ¬ sint.Z (W64 0) ≤ sint.Z (W64 ((m : Int) - 1)) := by
      have : m = 0 := by omega
      subst this; word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    cleanup_bool_decide
    iapply (hexit (fun h => absurd h hm)) $$ HΦ «$res0» idx vn Hsl

end proof

end github_com.armon.go_chord

end Perennial
