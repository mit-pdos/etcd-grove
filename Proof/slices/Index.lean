/-
Proof of `Spec/slices/Index.lean`: the loop, no element before the current one being `v`. Lean-first.
-/
module

public import Spec.slices.Index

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
variable [package_sem : _root_.Perennial.slices.Assumptions]
theorem slices.Index.wp_proof : slices.Index.spec (GF := GF) (hG := hG) := by
  intro S _ s dq xs v
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  rename_i i_ptr2
  irename : (i_ptr2 ↦ zero_val w64 : IProp GF) => iv
  ihave IH : iprop(∃ (n iv : w64), "key" ∷ i_ptr ↦ n ∗ "i" ∷ i_ptr2 ↦ iv ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z s.len⌝ ∗
      "%Hpre" ∷ ⌜∀ j : Nat, j < sint.nat n → xs[j]? ≠ some v⌝) $$ [i iv]
  · iexists _, _
    iframe
    ipureintro
    exact ⟨⟨by word, by word⟩, fun j hj => absurd hj (by simp)⟩
  wp_for IH
  (try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false])
  wp_if_destruct
  · have Hb : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z s.len := ⟨Hn.1, Hif⟩
    simp only [Hb, _root_.and_self, ↓reduceIte]
    list_elem xs (sint.nat n) as x
    wp_apply (wp_load_slice_index s (sint.Z n) xs dq x Hn.1) $$ [Hs] as Hs
    · iframe; ipureintro; exact Hx_lookup
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index s (sint.Z n) xs dq x Hn.1) $$ [Hs] as Hs
    · iframe; ipureintro; exact Hx_lookup
    by_cases hv : v = x
    · rw [decide_eq_true hv]
      wp_auto
      wp_for_post
      iapply HΦ
      iframe
      ipureintro
      exact .inr ⟨Hn.1, by rw [Hx_lookup, hv], Hpre⟩
    · rw [decide_eq_false hv]
      wp_auto
      wp_for_post
      iframe
      iexists _, _
      iframe
      ipureintro
      refine ⟨⟨by word, by word⟩, fun j hj => ?_⟩
      by_cases h : j < sint.nat n
      · exact Hpre j h
      · rw [show j = sint.nat n by word, Hx_lookup]
        exact fun h => hv (Option.some.inj h).symm
  · iapply HΦ
    iframe
    ipureintro
    refine .inl ⟨rfl, fun hm => ?_⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
    have := (List.getElem?_eq_some_iff.1 hj).1
    exact Hpre j (by word) hj

end proof

end EtcdGrove
end Perennial
