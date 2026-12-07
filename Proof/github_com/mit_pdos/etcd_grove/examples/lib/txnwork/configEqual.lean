/-
Lean-first (no Rocq counterpart).

The proof of `configEqual`: the stores, the lengths, then the loop's invariant is that the
pending inputs before the index are equal.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.configEqual
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.storeEqual
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.inputEqual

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

theorem configEqual.wp_proof (wp_storeEqual : storeEqual.spec (GF := GF) (hG := hG))
    (wp_inputEqual : inputEqual.spec (GF := GF) (hG := hG)) :
    configEqual.spec (GF := GF) (hG := hG) := by
  intro a b ga gb
  wp_start as ⟨#Ha, #Hb⟩
  unfold cfgOwn
  icases Ha with ⟨#Hast, %xs, #Hap, #Hxs⟩
  icases Hb with ⟨#Hbst, %ys, #Hbp, #Hys⟩
  ihave %Hla0 := ownSlice_len $$ Hap
  ihave %Hlb0 := ownSlice_len $$ Hbp
  ihave %Hxl := BigSepL2.bigSepL2_length $$ Hxs
  ihave %Hyl := BigSepL2.bigSepL2_length $$ Hys
  have Hla : ga.pend.length = sint.nat a.pend'.len ∧ 0 ≤ sint.Z a.pend'.len := by
    rw [← Hxl]; exact Hla0
  have Hlb : gb.pend.length = sint.nat b.pend'.len ∧ 0 ≤ sint.Z b.pend'.len := by
    rw [← Hyl]; exact Hlb0
  wp_auto
  wp_apply wp_storeEqual a.st' b.st' ga.st gb.st $$ [$Hast $Hbst]
  wp_if_destruct
  · have Hst := Hif; clear Hif
    wp_if_destruct
    · have Heq := Hif; clear Hif
      rename_i iu_ptr
      irename : (iu_ptr ↦ zero_val w64 : IProp GF) => Hiu
      ihave HI : (∃ (i j : w64),
          "i" ∷ i_ptr ↦ i ∗ "Hiu" ∷ iu_ptr ↦ j ∗
          "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z a.pend'.len ∧
            ga.pend.take (sint.nat i) = gb.pend.take (sint.nat i)⌝ : IProp GF) $$ [i Hiu]
      · iexists W64 0, _
        iframe
        ipureintro; refine ⟨by word, by word, rfl⟩
      wp_for HI
      wp_if_destruct
      · have Hb' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z a.pend'.len := ⟨Hi.1, Hif⟩
        have Hb2' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z b.pend'.len := by rw [← Heq]; exact Hb'
        list_elem ga.pend (sint.nat i) as w
        list_elem gb.pend (sint.nat i) as w2
        have Hxi : sint.nat i < xs.length := by rw [Hxl]; word
        have Hyi : sint.nat i < ys.length := by rw [Hyl]; word
        list_elem xs (sint.nat i) as x
        list_elem ys (sint.nat i) as y
        ihave #Hxw := BigSepL2.bigSepL2_lookup (Φ := fun _ x m => inOwn (GF := GF) x m) Hx_lookup Hw_lookup $$ Hxs
        ihave #Hyw := BigSepL2.bigSepL2_lookup (Φ := fun _ x m => inOwn (GF := GF) x m) Hy_lookup Hw2_lookup $$ Hys
        simp only [Hb', _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index a.pend' (sint.Z i) xs _ x Hi.1 $$ [Hap] as -
        · isplit
          · iexact Hap
          · ipureintro; exact Hx_lookup
        simp only [Hb', _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index a.pend' (sint.Z i) xs _ x Hi.1 $$ [Hap] as -
        · isplit
          · iexact Hap
          · ipureintro; exact Hx_lookup
        simp only [Hb2', _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index b.pend' (sint.Z i) ys _ y Hi.1 $$ [Hbp] as -
        · isplit
          · iexact Hbp
          · ipureintro; exact Hy_lookup
        wp_apply wp_inputEqual x y w w2 $$ [$Hxw $Hyw]
        wp_if_destruct
        · wp_for_post
          iframe
          iexists i + W64 1, _
          iframe
          ipureintro
          refine ⟨by word, by word, ?_⟩
          rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word, List.take_add_one,
            List.take_add_one, Hi.2.2, Hw_lookup, Hw2_lookup, Hif]
        · have hne : ga ≠ gb := fun h => Hif (by
            subst h; rw [Hw_lookup] at Hw2_lookup; cases Hw2_lookup; rfl)
          wp_for_post
          rw [decide_eq_false hne]
          iapply HΦ; itrivial
      · have h1 : ga.pend.length = sint.nat i := by word
        have h2 : gb.pend.length = sint.nat i := by rw [Hlb.1, ← Heq]; word
        have heq : ga.pend = gb.pend := by
          have := Hi.2.2
          rwa [← h1, List.take_length, h1, ← h2, List.take_length] at this
        have hg : ga = gb := by
          cases ga; cases gb
          simp only [GCfg.mk.injEq] at heq Hst ⊢
          exact ⟨Hst, heq⟩
        rw [decide_eq_true hg]
        iapply HΦ; itrivial
    · rw [decide_eq_false (fun h => Hif (by subst h; word))]
      iapply HΦ; itrivial
  · rw [decide_eq_false (fun h => Hif (by rw [h]))]
    iapply HΦ; itrivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
