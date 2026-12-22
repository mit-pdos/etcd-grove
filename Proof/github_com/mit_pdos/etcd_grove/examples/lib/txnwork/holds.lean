/-
Lean-first (no Rocq counterpart).

The proof of `holds`: the loop's invariant is that `found` says whether an entry before the index is in
the range, and that every such entry holds (`holdsVR`); after it, the empty range's verdict.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.holds
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.inRange
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.holdsVR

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

theorem holds.wp_proof (wp_inRange : inRange.spec (GF := GF) (hG := hG))
    (wp_holdsVR : holdsVR.spec (GF := GF) (hG := hG)) :
    holds.spec (GF := GF) (hG := hG) := by
  intro sl es dq c
  wp_start as ⟨Hs, %Hsort⟩
  ihave %Hl := ownSlice_len $$ Hs
  wp_auto
  ihave HI : (∃ (i : w64) (e0 : entry) (f : Bool),
      "i" ∷ i_ptr ↦ i ∗ "e" ∷ e_ptr ↦ e0 ∗ "found" ∷ found_ptr ↦ f ∗ "Hs" ∷ sl ↦*{dq} es ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z sl.len ∧
        f = !((es.take (sint.nat i)).filter (fun e => inRangeL e.key' c.Key' c.End')).isEmpty ∧
        ((es.take (sint.nat i)).filter (fun e => inRangeL e.key' c.Key' c.End')).all
          (fun e => holdsVRL e.r' c) = true⌝ : IProp GF) $$ [i e found Hs]
  · iexists W64 0, _, false
    iframe
    ipureintro
    have h2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z sl.len := by constructor <;> word
    refine ⟨h2.1, h2.2, ?_, ?_⟩ <;> rw [show sint.nat (W64 0) = 0 from rfl] <;> simp
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z sl.len := ⟨Hi.1, Hif⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem es (sint.nat i) as x
    wp_apply wp_load_slice_index sl (sint.Z i) es dq x Hi.1 $$ [Hs] as Hs
    · iframe; ipureintro; exact Hx_lookup
    wp_apply wp_inRange
    have h1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
    have h2 : 0 ≤ sint.Z (i + W64 1) ∧ sint.Z (i + W64 1) ≤ sint.Z sl.len := by
      constructor <;> word
    cases Hr : inRangeL x.key' c.Key' c.End'
    · wp_auto
      wp_for_post
      iframe
      iexists i + W64 1, _, f
      iframe
      ipureintro
      refine ⟨h2.1, h2.2, ?_, ?_⟩ <;> rw [h1, List.take_add_one, Hx_lookup] <;>
        simp only [Option.toList_some, List.filter_append, List.filter_cons, Hr, Bool.false_eq_true,
          ↓reduceIte, List.filter_nil, List.append_nil]
      · exact Hi.2.2.1
      · exact Hi.2.2.2
    · wp_auto
      wp_apply wp_holdsVR
      cases Hh : holdsVRL x.r' c
      · wp_auto
        wp_for_post
        have hx : x ∈ es.filter (fun e => inRangeL e.key' c.Key' c.End') :=
          List.mem_filter.2 ⟨List.mem_of_getElem? Hx_lookup, Hr⟩
        rw [show holdsL es c = false by
          unfold holdsL
          rw [if_neg (List.ne_nil_of_mem hx)]
          simp only [List.all_eq_false]; exact ⟨x, hx, by simp [Hh]⟩]
        iapply HΦ
        iframe
      · wp_auto
        wp_for_post
        iframe
        iexists i + W64 1, _, true
        iframe
        ipureintro
        refine ⟨h2.1, h2.2, ?_, ?_⟩ <;> rw [h1, List.take_add_one, Hx_lookup] <;>
          simp only [Option.toList_some, List.filter_append, List.filter_cons, Hr, ↓reduceIte,
            List.filter_nil]
        · simp
        · simp only [List.all_append, Hi.2.2.2, List.all_cons, Hh, List.all_nil]; rfl
  · have hle : es.length ≤ sint.nat i := by word
    have : es.take (sint.nat i) = es := List.take_of_length_le hle
    rw [this] at Hi
    obtain ⟨-, -, hf, hall⟩ := Hi
    subst hf
    by_cases hsel : es.filter (fun e => inRangeL e.key' c.Key' c.End') = []
    · simp only [hsel, List.isEmpty_nil, Bool.not_true]
      wp_auto
      rw [show holdsL es c = Bool.and (!decide (c.Kind' = W64 0)) (holdsVRL zVR c) by
        unfold holdsL; rw [if_pos hsel]]
      wp_if_destruct
      · try simp only [Hif, _root_.decide_true, Bool.not_true, Bool.false_and]
        iapply HΦ; iframe
      · wp_apply wp_holdsVR
        try simp only [Hif, _root_.decide_false, Bool.not_false, Bool.true_and]
        rw [show (zero_val VR) = zVR from rfl]
        iapply HΦ; iframe
    · have hne : (es.filter (fun e => inRangeL e.key' c.Key' c.End')).isEmpty = false := by
        cases h : (es.filter (fun e => inRangeL e.key' c.Key' c.End')) with
        | nil => exact absurd h hsel
        | cons _ _ => rfl
      simp only [hne, Bool.not_false]
      wp_auto
      rw [show holdsL es c = true by unfold holdsL; rw [if_neg hsel]; exact hall]
      iapply HΦ; iframe

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
