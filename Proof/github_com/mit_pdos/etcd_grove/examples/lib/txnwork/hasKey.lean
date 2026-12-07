/-
Lean-first (no Rocq counterpart).

The proof of `hasKey`: the loop's invariant is that `k` is not among the keys before the index.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.hasKey

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open Classical

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem hasKey.wp_proof : hasKey.spec (GF := GF) (hG := hG) := by
  intro sl ks dq k
  wp_start as Hs
  ihave %Hl := ownSlice_len $$ Hs
  wp_auto
  ihave HI : (∃ (i : w64) (p0 : GoString),
      "i" ∷ i_ptr ↦ i ∗ "p" ∷ p_ptr ↦ p0 ∗ "Hs" ∷ sl ↦*{dq} ks ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z sl.len ∧ k ∉ ks.take (sint.nat i)⌝ : IProp GF)
      $$ [i p Hs]
  · iexists W64 0, _
    iframe
    ipureintro
    have h2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z sl.len := by constructor <;> word
    refine ⟨h2.1, h2.2, ?_⟩
    rw [show sint.nat (W64 0) = 0 from rfl]; simp
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z sl.len := ⟨Hi.1, Hif⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem ks (sint.nat i) as x
    wp_apply wp_load_slice_index sl (sint.Z i) ks dq x Hi.1 $$ [Hs] as Hs
    · iframe; ipureintro; exact Hx_lookup
    wp_if_destruct
    · wp_for_post
      have hx : x ∈ ks := List.mem_of_getElem? Hx_lookup
      subst Hif
      simp only [hx, _root_.decide_true]
      iapply HΦ; iframe
    · wp_for_post
      iframe
      iexists i + W64 1, _
      iframe
      ipureintro
      have h1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
      have h2 : 0 ≤ sint.Z (i + W64 1) ∧ sint.Z (i + W64 1) ≤ sint.Z sl.len := by
        constructor <;> word
      refine ⟨h2.1, h2.2, ?_⟩
      rw [h1, List.take_add_one, Hx_lookup]
      simp only [Option.toList_some, List.mem_append, List.mem_singleton, not_or]
      exact ⟨Hi.2.2, fun h => Hif h.symm⟩
  · have hle : ks.length ≤ sint.nat i := by word
    have hn : k ∉ ks := by rw [← List.take_of_length_le hle]; exact Hi.2.2
    simp only [hn, _root_.decide_false]
    iapply HΦ; iframe

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
