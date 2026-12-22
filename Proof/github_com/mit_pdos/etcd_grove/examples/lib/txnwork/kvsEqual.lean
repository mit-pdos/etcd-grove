/-
Lean-first (no Rocq counterpart).

The proof of `kvsEqual`: the lengths, then the loop's invariant that the key-values before the index are
equal.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.kvsEqual
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.kvEqual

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

theorem kvsEqual.wp_proof (wp_kvEqual : kvEqual.spec (GF := GF) (hG := hG)) :
    kvsEqual.spec (GF := GF) (hG := hG) := by
  intro sa sb la lb
  wp_start as ⟨#Ha, #Hb⟩
  ihave %Hla := ownSlice_len $$ Ha
  ihave %Hlb := ownSlice_len $$ Hb
  wp_auto
  wp_if_destruct
  rotate_left
  · rw [show kvsEqualL la lb = false by
      unfold kvsEqualL
      rw [decide_eq_false]
      intro h; subst h; apply Hif; word]
    iapply HΦ; itrivial
  have Hlen : sa.len = sb.len := Hif
  clear Hif
  rename_i iu
  irename : (iu ↦ zero_val w64 : IProp GF) => iu
  ihave HI : (∃ (k : w64) (i0 : w64),
      "i" ∷ i_ptr ↦ k ∗ "iu" ∷ iu ↦ i0 ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z sa.len ∧ la.take (sint.nat k) = lb.take (sint.nat k)⌝ : IProp GF)
      $$ [i iu]
  · iexists W64 0, _
    iframe
    ipureintro
    have h0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z sa.len := by constructor <;> word
    exact ⟨h0.1, h0.2, rfl⟩
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sa.len := ⟨Hk.1, Hif⟩
    clear Hif
    have Hbb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sb.len := by rw [← Hlen]; exact Hb'
    list_elem la (sint.nat k) as xa
    list_elem lb (sint.nat k) as xb
    simp only [Hb', _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sa (sint.Z k) la DFrac.discard xa Hk.1 $$ [] as -
    · isplit
      · iexact Ha
      · ipureintro; exact Hxa_lookup
    simp only [Hb', _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sa (sint.Z k) la DFrac.discard xa Hk.1 $$ [] as -
    · isplit
      · iexact Ha
      · ipureintro; exact Hxa_lookup
    simp only [Hbb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sb (sint.Z k) lb DFrac.discard xb Hk.1 $$ [] as -
    · isplit
      · iexact Hb
      · ipureintro; exact Hxb_lookup
    wp_apply wp_kvEqual
    by_cases hx : xa = xb
    · simp only [hx, decide_true]
      wp_auto
      wp_for_post
      iframe
      iexists k + W64 1, k
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [show sint.nat (k + W64 1) = sint.nat k + 1 by word, List.take_add_one, List.take_add_one,
        Hk.2.2, Hxa_lookup, Hxb_lookup, hx]
    · simp only [hx, decide_false]
      wp_auto
      wp_for_post
      rw [show kvsEqualL la lb = false by
        unfold kvsEqualL
        rw [decide_eq_false]
        intro h; subst h; rw [Hxa_lookup] at Hxb_lookup; cases Hxb_lookup; exact hx rfl]
      iapply HΦ; itrivial
  · have h1 : la.length = sint.nat k := by word
    have h2 : lb.length = sint.nat k := by word
    have heq : la = lb := by
      have := Hk.2.2
      rwa [← h1, List.take_length, h1, ← h2, List.take_length] at this
    rw [show kvsEqualL la lb = true by unfold kvsEqualL; simp [heq]]
    iapply HΦ; itrivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
