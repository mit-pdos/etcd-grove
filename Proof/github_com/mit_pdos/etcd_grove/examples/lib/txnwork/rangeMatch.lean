/-
Lean-first (no Rocq counterpart).

The proof of `rangeMatch`: the loop over the reply's key-values, its invariant that each one before the
index passes the model's checks.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.rangeMatch
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.tgtCmp
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.kvEqual
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.StoreLemmas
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

set_option hygiene false in
/-- Load `got[i]` (`x`, at the loop's index `k`). -/
local macro "rm_ldg" : tactic => `(tactic| (
    try simp only [Hb', _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index g (sint.Z k) gl dq x Hk.1 $$ [Hg] as Hg
    · iframe; ipureintro; exact Hx_lookup))

set_option hygiene false in
/-- Load `all[i]` (`y`). -/
local macro "rm_lda" : tactic => `(tactic| (
    try simp only [Hba, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index a (sint.Z k) al dq' y Hk.1 $$ [Ha] as Ha
    · iframe; ipureintro; exact Hy_lookup))

theorem rangeMatch.wp_proof (wp_tgtCmp : tgtCmp.spec (GF := GF) (hG := hG))
    (wp_kvEqual : kvEqual.spec (GF := GF) (hG := hG)) :
    rangeMatch.spec (GF := GF) (hG := hG) := by
  intro o g a gl al dq dq' gc mc gm mm
  wp_start as ⟨Hg, Ha⟩
  ihave %Hgl := ownSlice_len $$ Hg
  ihave %Hal := ownSlice_len $$ Ha
  wp_auto
  obtain ⟨N, hN⟩ : ∃ N : Nat, N = if 0 < sint.Z o.Limit' ∧ sint.Z o.Limit' < al.length then
      (sint.Z o.Limit').toNat else al.length := ⟨_, rfl⟩
  wp_join iprop(n_ptr ↦ W64 (N : Int) ∗ o_ptr ↦ o) with [n o] as ⟨n, o⟩
  · have Hl0 := Hif
    clear Hif
    wp_if_destruct
    · have hNv : W64 (N : Int) = o.Limit' := by
        have h1 : 0 < sint.Z o.Limit' := by word
        have h2 : sint.Z o.Limit' < al.length := by word
        have : 0 < sint.Z o.Limit' ∧ sint.Z o.Limit' < al.length := ⟨h1, h2⟩
        rw [hN, if_pos this, Int.toNat_of_nonneg (Int.le_of_lt h1)]
        exact BitVec.ofInt_toInt
      rw [hNv]
      wp_join_done
    · have hNv : W64 (N : Int) = a.len := by
        have : ¬ (0 < sint.Z o.Limit' ∧ sint.Z o.Limit' < al.length) := by word
        rw [hN, if_neg this]; word
      rw [hNv]
      wp_join_done
  · have hNv : W64 (N : Int) = a.len := by
      have : ¬ (0 < sint.Z o.Limit' ∧ sint.Z o.Limit' < al.length) := by word
      rw [hN, if_neg this]; word
    rw [hNv]
    iframe
  obtain ⟨Q, hQ⟩ : ∃ Q : Nat → Prop, Q = fun i =>
      tgtCmpL (gl.getD i ⟨[], zVR⟩) (al.getD i ⟨[], zVR⟩) o.Target' = .eq ∧
      (if o.Target' = W64 0 then gl.getD i ⟨[], zVR⟩ = al.getD i ⟨[], zVR⟩
       else gl.getD i ⟨[], zVR⟩ ∈ al ∧
         ∀ j < i, (gl.getD j ⟨[], zVR⟩).Key' ≠ (gl.getD i ⟨[], zVR⟩).Key') := ⟨_, rfl⟩
  have hR : rangeMatchL o gl gc gm al mc mm = true ↔
      (gc = mc ∧ gm = mm ∧ gl.length = N ∧ ∀ i < gl.length, Q i) := by
    subst hN hQ; unfold rangeMatchL; simp only [decide_eq_true_iff]
  have hRf : ¬ (gc = mc ∧ gm = mm ∧ gl.length = N ∧ ∀ i < gl.length, Q i) →
      rangeMatchL o gl gc gm al mc mm = false := by
    intro h; cases hr : rangeMatchL o gl gc gm al mc mm
    · rfl
    · exact absurd (hR.1 hr) h
  have hNl : N ≤ al.length := by rw [hN]; split <;> omega
  wp_if_destruct
  rotate_left
  · rw [hRf (fun h => Hif h.1)]
    iapply HΦ; iframe
  have Hc := Hif
  clear Hif
  wp_if_destruct
  rotate_left
  · rw [hRf (fun h => Hif h.2.1)]
    iapply HΦ; iframe
  have Hm := Hif
  clear Hif
  wp_if_destruct
  rotate_left
  · have hl : ¬ gl.length = N := by
      intro h; apply Hif; word
    rw [hRf (fun h => hl h.2.2.1)]
    iapply HΦ; iframe
  have hlen : gl.length = N := by word
  clear Hif
  rename_i iu
  irename : (iu ↦ zero_val w64 : IProp GF) => iu
  ihave HI : (∃ (k : w64) (i0 : w64),
      "i" ∷ i_ptr ↦ k ∗ "iu" ∷ iu ↦ i0 ∗ "Hg" ∷ g ↦*{dq} gl ∗ "Ha" ∷ a ↦*{dq'} al ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z g.len ∧ ∀ i < sint.nat k, Q i⌝ : IProp GF)
      $$ [i iu Hg Ha]
  · iexists W64 0, _
    iframe
    ipureintro
    have h0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z g.len := by constructor <;> word
    refine ⟨h0.1, h0.2, ?_⟩
    intro i hi; exact absurd hi (by rw [show sint.nat (W64 0) = 0 from rfl]; exact Nat.not_lt_zero i)
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z g.len := ⟨Hk.1, Hif⟩
    clear Hif
    have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by word
    have hk2 : 0 ≤ sint.Z (k + W64 1) := by word
    have hk3 : sint.Z (k + W64 1) ≤ sint.Z g.len := by word
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem gl (sint.nat k) as x
    wp_apply wp_load_slice_index g (sint.Z k) gl dq x Hk.1 $$ [Hg] as Hg
    · iframe; ipureintro; exact Hx_lookup
    have hka : sint.Z k < sint.Z a.len := by word
    have Hba : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z a.len := ⟨Hk.1, hka⟩
    list_elem al (sint.nat k) as y
    simp only [Hb', Hba, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index g (sint.Z k) gl dq x Hk.1 $$ [Hg] as Hg
    · iframe; ipureintro; exact Hx_lookup
    simp only [Hb', Hba, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index a (sint.Z k) al dq' y Hk.1 $$ [Ha] as Ha
    · iframe; ipureintro; exact Hy_lookup
    have hkl : sint.nat k < gl.length := by word
    have hgx : gl.getD (sint.nat k) ⟨[], zVR⟩ = x := by simp [List.getD_eq_getElem?_getD, Hx_lookup]
    have hay : al.getD (sint.nat k) ⟨[], zVR⟩ = y := by simp [List.getD_eq_getElem?_getD, Hy_lookup]
    have hstep : Q (sint.nat k) → 0 ≤ sint.Z (k + W64 1) ∧ sint.Z (k + W64 1) ≤ sint.Z g.len ∧
        ∀ i < sint.nat (k + W64 1), Q i := by
      intro hq
      refine ⟨hk2, hk3, ?_⟩
      intro i hi
      rw [hk1] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact Hk.2.2 i hi
      · rw [hi]; exact hq
    have hfail : ¬ Q (sint.nat k) → rangeMatchL o gl gc gm al mc mm = false := by
      intro hq; exact hRf (fun h => hq (h.2.2.2 _ hkl))
    wp_apply wp_tgtCmp
    wp_if_destruct
    rotate_left
    · wp_for_post
      rw [hfail (by rw [hQ]; dsimp only; rw [hgx, hay]; exact fun h => Hif ((ordW_eq_zero _).2 h.1))]
      iapply HΦ; iframe
    have Ht := Hif
    clear Hif
    have Hteq : tgtCmpL x y o.Target' = .eq := (ordW_eq_zero _).1 Ht
    wp_if_destruct
    · have HT := Hif
      clear Hif
      rm_ldg
      rm_lda
      wp_apply wp_kvEqual
      wp_if_destruct
      rotate_left
      · wp_for_post
        rw [hfail (by rw [hQ]; dsimp only; rw [hgx, hay, if_pos HT]; exact fun h => Hif h.2)]
        iapply HΦ; iframe
      wp_for_post
      iframe
      iexists k + W64 1, k
      iframe
      ipureintro
      exact hstep (by rw [hQ]; dsimp only; rw [hgx, hay, if_pos HT]; exact ⟨Hteq, Hif⟩)
    have HT := Hif
    clear Hif
    rename_i ic
    irename : (ic ↦ k : IProp GF) => ic
    irename : (in_ptr ↦ false : IProp GF) => Hinb
    ihave HJ : (∃ (k2 : w64) (kv0 : KV),
        "i" ∷ i_ptr ↦ k2 ∗ "kv" ∷ kv_ptr ↦ kv0 ∗ "Hinb" ∷ in_ptr ↦ false ∗ "Ha" ∷ a ↦*{dq'} al ∗
        "%Hk2" ∷ ⌜0 ≤ sint.Z k2 ∧ sint.Z k2 ≤ sint.Z a.len ∧ x ∉ al.take (sint.nat k2)⌝ : IProp GF)
        $$ [i kv Hinb Ha]
    · iexists W64 0, _
      iframe
      ipureintro
      have h0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z a.len := by constructor <;> word
      refine ⟨h0.1, h0.2, ?_⟩
      rw [show sint.nat (W64 0) = 0 from rfl]; simp
    wp_for HJ
    wp_if_destruct
    · have Hb2 : 0 ≤ sint.Z k2 ∧ sint.Z k2 < sint.Z a.len := ⟨Hk2.1, Hif⟩
      clear Hif
      simp only [Hb2, _root_.and_self, ↓reduceIte]
      list_elem al (sint.nat k2) as z
      wp_apply wp_load_slice_index a (sint.Z k2) al dq' z Hk2.1 $$ [Ha] as Ha
      · iframe; ipureintro; exact Hz_lookup
      rm_ldg
      wp_apply wp_kvEqual
      wp_if_destruct
      · -- found: the break
        wp_for_post
        have hxa : x ∈ al := by rw [← Hif]; exact List.mem_of_getElem? Hz_lookup
        ihave HK : (∃ (j : w64),
            "j" ∷ j_ptr ↦ j ∗ "Hg" ∷ g ↦*{dq} gl ∗
            "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z k ∧
              ∀ j' < sint.nat j, (gl.getD j' ⟨[], zVR⟩).Key' ≠ x.Key'⌝ : IProp GF)
            $$ [j Hg]
        · iexists W64 0
          iframe
          ipureintro
          have h0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z k := by constructor <;> word
          refine ⟨h0.1, h0.2, ?_⟩
          intro j' hj; exact absurd hj (by rw [show sint.nat (W64 0) = 0 from rfl]; exact Nat.not_lt_zero j')
        wp_for HK
        wp_if_destruct
        · have Hjk0 : sint.Z j < sint.Z k := Hif
          have Hjg : sint.Z j < sint.Z g.len := by word
          have Hbj : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z g.len := ⟨Hj.1, Hjg⟩
          clear Hif
          list_elem gl (sint.nat j) as w
          icases kv_key_acc g gl dq (sint.Z j) w Hj.1 Hw_lookup $$ Hg with ⟨Hw, Hgb⟩
          simp only [Hbj, _root_.and_self, ↓reduceIte]
          wp_auto
          ihave Hg := Hgb $$ Hw
          icases kv_key_acc g gl dq (sint.Z k) x Hk.1 Hx_lookup $$ Hg with ⟨Hw, Hgb⟩
          simp only [Hb', _root_.and_self, ↓reduceIte]
          wp_auto
          ihave Hg := Hgb $$ Hw
          have hgw : gl.getD (sint.nat j) ⟨[], zVR⟩ = w := by simp [List.getD_eq_getElem?_getD, Hw_lookup]
          wp_if_destruct
          · wp_for_post
            wp_for_post
            have hjk : sint.nat j < sint.nat k := by word
            rw [hfail (by
              rw [hQ]; dsimp only; rw [hgx, hay, if_neg HT]
              intro h; exact h.2.2 _ hjk (by rw [hgw]; exact Hif))]
            iapply HΦ; iframe
          · wp_for_post
            iframe
            iexists j + W64 1
            iframe
            ipureintro
            have h1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
            have h2 : 0 ≤ sint.Z (j + W64 1) := by word
            have h3 : sint.Z (j + W64 1) ≤ sint.Z k := by word
            refine ⟨h2, h3, ?_⟩
            intro j' hj'
            rw [h1] at hj'
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | hj'
            · exact Hj.2.2 j' hj'
            · rw [hj', hgw]; exact Hif
        · have hjk : sint.nat k ≤ sint.nat j := by word
          wp_for_post
          iframe
          iexists k + W64 1, k
          iframe
          ipureintro
          refine hstep ?_
          rw [hQ]; dsimp only; rw [hgx, hay, if_neg HT]
          refine ⟨Hteq, hxa, ?_⟩
          intro j' hj'
          rw [hgx] at *
          exact Hj.2.2 j' (Nat.lt_of_lt_of_le hj' hjk)
      · wp_for_post
        iframe
        iexists k2 + W64 1, z
        iframe
        ipureintro
        have h1 : sint.nat (k2 + W64 1) = sint.nat k2 + 1 := by word
        have h2 : 0 ≤ sint.Z (k2 + W64 1) := by word
        have h3 : sint.Z (k2 + W64 1) ≤ sint.Z a.len := by word
        refine ⟨h2, h3, ?_⟩
        rw [h1, List.take_add_one, Hz_lookup]
        simp only [Option.toList_some, List.mem_append, List.mem_singleton, not_or]
        exact ⟨Hk2.2.2, fun h => Hif h.symm⟩
    · have hle : al.length ≤ sint.nat k2 := by word
      have hx : x ∉ al := by rw [← List.take_of_length_le hle]; exact Hk2.2.2
      wp_for_post
      rw [hfail (by rw [hQ]; dsimp only; rw [hgx, hay, if_neg HT]; exact fun h => hx h.2.1)]
      iapply HΦ; iframe
  · have hle : gl.length ≤ sint.nat k := by word
    have hall : ∀ i < gl.length, Q i := fun i hi => Hk.2.2 i (Nat.lt_of_lt_of_le hi hle)
    rw [hR.2 ⟨Hc, Hm, hlen, hall⟩]
    iapply HΦ; iframe

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
