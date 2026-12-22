/-
Proof of `namingFind.spec`: two scans, the inner one with `namingHas`.
Lean-first (no Rocq counterpart); #102 item 7.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingFind
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingHas
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver naming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

theorem namingFind.wp_proof (wp_namingHas : namingHas.spec (GF := GF) (hG := hG)) :
    namingFind.spec (GF := GF) (hG := hG) := by
  intro sl h i asl l hi
  wp_start as ⟨#Hh, #Ha⟩
  iunfold strsAt at Hh
  icases Hh with ⟨%vs, #Hs, #Hvs⟩
  ihave %Hlen := BigSepL2.bigSepL2_length $$ Hvs
  ihave %Hl := ownSlice_len $$ Hs
  ihave %Hal := ownSlice_len $$ Ha
  wp_auto
  ihave HI : (∃ (j : w64), "i" ∷ i_ptr ↦ j ∗ "%Hj" ∷ ⌜sint.Z i ≤ sint.Z j ∧
      ∀ (k : Nat) x, sint.nat i ≤ k → k < sint.nat j → h[k]? = some x → ¬ nmMatch x l⌝ : IProp GF) $$ [i]
  · iexists i
    iframe
    ipureintro; exact ⟨Int.le_refl _, fun k x h1 h2 => by omega⟩
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len := ⟨by omega, Hif⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem vs (sint.nat j) as v
    obtain ⟨x, hx⟩ : ∃ x, h[sint.nat j]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by rw [← Hlen]; exact (List.getElem?_eq_some_iff.1 Hv_lookup).1)⟩
    ihave #Hv := BigSepL2.bigSepL2_lookup Hv_lookup hx $$ Hvs
    ihave %Hvl := ownSlice_len $$ Hv
    wp_apply wp_load_slice_index sl (sint.Z j) vs DFrac.discard v Hb'.1 $$ [Hs] as -
    · iframe #; ipureintro; exact Hv_lookup
    (try wp_auto)
    simp only [Hb', _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z j) vs DFrac.discard v Hb'.1 $$ [Hs] as -
    · iframe #; ipureintro; exact Hv_lookup
    (try wp_auto)
    rename_i i0_ptr
    irename : (i0_ptr ↦ j : IProp GF) => i0
    have hlen0 : decide (v.len = asl.len) = decide (x.length = l.length ∧ ∀ a ∈ x.take (sint.nat (W64 0)), a ∈ l) := by
      apply decide_eq_decide.2
      rw [show sint.nat (W64 0) = 0 from rfl]
      simp only [List.take_zero, List.not_mem_nil, false_implies, implies_true, and_true]
      constructor
      · intro h; rw [Hvl.1, Hal.1, h]
      · intro h; word
    rw [hlen0]
    ihave HI2 : (∃ (n : w64) (b0 : GoString), "i" ∷ i_ptr ↦ n ∗ "a" ∷ a_ptr ↦ b0 ∗ "i0" ∷ i0_ptr ↦ j ∗
        "same" ∷ same_ptr ↦ decide (x.length = l.length ∧ ∀ a ∈ x.take (sint.nat n), a ∈ l) ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z v.len⌝ : IProp GF) $$ [i a i0 same]
    · iexists W64 0, _
      iframe
      ipureintro; exact ⟨by word, Hvl.2⟩
    wp_for HI2
    wp_if_destruct
    · have Hn' : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z v.len := ⟨Hn.1, by assumption⟩
      simp only [Hn', _root_.and_self, ↓reduceIte]
      list_elem x (sint.nat n) as y
      wp_apply wp_load_slice_index v (sint.Z n) x DFrac.discard y Hn.1 $$ [Hv] as -
      · iframe #; ipureintro; exact Hy_lookup
      (try wp_auto)
      have hnext : decide (x.length = l.length ∧ ∀ a ∈ x.take (sint.nat (n + W64 1)), a ∈ l) =
          (decide (x.length = l.length ∧ ∀ a ∈ x.take (sint.nat n), a ∈ l) && decide (y ∈ l)) := by
        rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word, List.take_add_one, Hy_lookup]
        rw [← Bool.decide_and]
        apply decide_eq_decide.2
        simp only [Option.toList_some, List.mem_append, List.mem_singleton]
        constructor
        · intro h; exact ⟨⟨h.1, fun a ha => h.2 a (Or.inl ha)⟩, h.2 y (Or.inr rfl)⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨h1, fun a ha => ?_⟩
          rcases ha with ha | rfl
          · exact h2 a ha
          · exact h3
      wp_if_destruct
      · wp_apply (wp_namingHas asl l y) $$ []
        · iframe #
        (try wp_auto)
        wp_for_post
        iframe
        iexists n + W64 1, _
        rw [hnext]
        have h1 := Hif
        rw [decide_eq_true h1, Bool.true_and]
        iframe
        ipureintro; exact ⟨by word, by word⟩
      · (try wp_auto)
        wp_for_post
        iframe
        iexists n + W64 1, _
        rw [hnext]
        have h1 := Hif
        rw [decide_eq_false h1, Bool.false_and]
        iframe
        ipureintro; exact ⟨by word, by word⟩
    · have hall : x.take (sint.nat n) = x := List.take_of_length_le (by word)
      rw [hall]
      wp_if_destruct
      · (try wp_auto)
        wp_for_post
        iapply HΦ
        ipureintro
        exact Or.inr ⟨Hj.1, ⟨x, hx, by assumption⟩, Hj.2⟩
      · have hno := Hif
        (try wp_auto)
        wp_for_post
        iframe
        iexists j + W64 1
        iframe
        ipureintro
        refine ⟨by word, fun k z h1 h2 h3 => ?_⟩
        by_cases hk : k = sint.nat j
        · subst hk
          rw [hx] at h3
          obtain rfl := Option.some.inj h3
          exact hno
        · exact Hj.2 k z h1 (by have : sint.nat (j + W64 1) = sint.nat j + 1 := by word
                                omega) h3
  · (try wp_auto)
    iapply HΦ
    ipureintro
    left
    refine ⟨rfl, fun k x h1 h2 => Hj.2 k x h1 ?_ h2⟩
    have := (List.getElem?_eq_some_iff.1 h2).1
    word

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
