/-
Lean-first (no Rocq counterpart).

The proof of `outEqual`: by the kind; a transaction's results, the loop's invariant that each one before
the index is the model's (`resEqual`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.outEqual
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.resEqual
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.kvsEqual
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.rangeMatch

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem outEqual.wp_proof (wp_rangeMatch : rangeMatch.spec (GF := GF) (hG := hG))
    (wp_kvsEqual : kvsEqual.spec (GF := GF) (hG := hG)) (wp_resEqual : resEqual.spec (GF := GF) (hG := hG)) :
    outEqual.spec (GF := GF) (hG := hG) := by
  intro x m osl ops a b am bm
  wp_start as ⟨#Hin, #Hops, #Ha, #Hb⟩
  ihave %Hx := (show inOwn x m ⊢ ⌜x.Kind' = m.kind ∧ x.Opt' = m.opt⌝ from by
    iintro H; iunfold inOwn at H; icases H with ⟨%Hp, -⟩; ipureintro; exact ⟨Hp.1, Hp.2.2.2.2.2.1⟩) $$ Hin
  iunfold outOwn at Ha Hb
  icases Ha with ⟨%Ha, ⟨%rsa, #Hrsa, #Hra⟩, #Hka, #Hpa⟩
  icases Hb with ⟨%Hb, ⟨%rsb, #Hrsb, #Hrb⟩, #Hkb, #Hpb⟩
  obtain ⟨Ha1, Ha2, Ha3, Ha4, Ha5, Ha6, Ha7⟩ := Ha
  obtain ⟨Hb1, Hb2, Hb3, Hb4, Hb5, Hb6, Hb7⟩ := Hb
  wp_auto
  have hF1 : (am.err ∨ bm.err ∨ am.fail ≠ bm.fail) → outEqualL m ops am bm = false := by
    intro h; unfold outEqualL; rw [if_pos h]
  cases hae : a.Err'
  rotate_left
  · wp_auto
    rw [hF1 (Or.inl (by rw [← Ha1, hae]))]
    iapply HΦ; itrivial
  wp_auto
  cases hbe : b.Err'
  rotate_left
  · wp_auto
    rw [hF1 (Or.inr (Or.inl (by rw [← Hb1, hbe])))]
    iapply HΦ; itrivial
  wp_auto
  wp_if_destruct
  rotate_left
  · rw [hF1 (Or.inr (Or.inr (by rw [← Ha2, ← Hb2]; exact Hif)))]
    iapply HΦ; itrivial
  have hC : ¬ (am.err ∨ bm.err ∨ am.fail ≠ bm.fail) := by
    rw [← Ha1, ← Hb1, ← Ha2, ← Hb2, hae, hbe]; simp [Hif]
  clear Hif
  have hU : outEqualL m ops am bm = (if am.fail ≠ W64 0 then true else if am.rev ≠ bm.rev then false
      else if m.kind = W64 0 then rangeMatchL m.opt am.kvs am.count am.more bm.kvs bm.count bm.more
      else if m.kind = W64 1 then kvsEqualL am.prev bm.prev
      else if m.kind = W64 2 then decide (am.n = bm.n) && kvsEqualL am.prev bm.prev
      else decide (am.ok = bm.ok ∧ am.res.length = bm.res.length ∧ ops.length = bm.res.length ∧
        ∀ i < am.res.length, resEqualL (ops.getD i zTOp) (am.res.getD i (zRes (W64 0)))
          (bm.res.getD i (zRes (W64 0))) = true)) := by
    unfold outEqualL; rw [if_neg hC]
  rw [hU]
  clear hU hF1
  wp_if_destruct
  rotate_left
  · rw [if_pos (by rw [← Ha2]; exact Hif)]
    iapply HΦ; itrivial
  rw [if_neg (by rw [← Ha2]; exact fun h => h Hif)]
  clear Hif
  wp_if_destruct
  rotate_left
  · rw [if_pos (by rw [← Ha3, ← Hb3]; exact Hif)]
    iapply HΦ; itrivial
  rw [if_neg (by rw [← Ha3, ← Hb3]; exact fun h => h Hif)]
  clear Hif
  wp_if_destruct
  · rw [if_pos (by rw [← Hx.1]; exact Hif)]
    wp_apply wp_rangeMatch x.Opt' a.KVs' b.KVs' am.kvs bm.kvs DFrac.discard DFrac.discard $$ [] as -
    · isplit
      · iexact Hka
      · iexact Hkb
    rw [Hx.2, Ha6, Hb6, Ha7, Hb7]
    iapply HΦ; itrivial
  rw [if_neg (by rw [← Hx.1]; exact Hif)]
  clear Hif
  wp_if_destruct
  · rw [if_pos (by rw [← Hx.1]; exact Hif)]
    wp_apply wp_kvsEqual a.Prev' b.Prev' am.prev bm.prev $$ []
    · isplit
      · iexact Hpa
      · iexact Hpb
    iapply HΦ; itrivial
  rw [if_neg (by rw [← Hx.1]; exact Hif)]
  clear Hif
  wp_if_destruct
  · rw [if_pos (by rw [← Hx.1]; exact Hif)]
    clear Hif
    wp_if_destruct
    · rw [show decide (am.n = bm.n) = true by rw [← Ha4, ← Hb4]; simpa using Hif, Bool.true_and]
      wp_apply wp_kvsEqual a.Prev' b.Prev' am.prev bm.prev $$ []
      · isplit
        · iexact Hpa
        · iexact Hpb
      iapply HΦ; itrivial
    · rw [show decide (am.n = bm.n) = false by rw [← Ha4, ← Hb4]; simpa using Hif, Bool.false_and]
      iapply HΦ; itrivial
  rw [if_neg (by rw [← Hx.1]; exact Hif)]
  clear Hif
  ihave %Hla := ownSlice_len $$ Hrsa
  ihave %Hlb := ownSlice_len $$ Hrsb
  ihave %Hlo := ownSlice_len $$ Hops
  ihave %Hra2 := BigSepL2.bigSepL2_length $$ Hra
  ihave %Hrb2 := BigSepL2.bigSepL2_length $$ Hrb
  wp_if_destruct
  rotate_left
  · rw [decide_eq_false (fun h => Hif (by rw [Ha5, Hb5]; exact h.1))]
    iapply HΦ; itrivial
  have Hok := Hif
  clear Hif
  wp_if_destruct
  rotate_left
  · rw [decide_eq_false (fun h => Hif (by have := h.2.1; word))]
    iapply HΦ; itrivial
  have Hl1 : am.res.length = bm.res.length := by word
  clear Hif
  wp_if_destruct
  rotate_left
  · rw [decide_eq_false (fun h => Hif (by have := h.2.2.1; word))]
    iapply HΦ; itrivial
  have Hl2 : ops.length = bm.res.length := by word
  clear Hif
  rename_i iu
  irename : (iu ↦ zero_val w64 : IProp GF) => iu
  ihave HI : (∃ (k : w64) (i0 : w64),
      "i" ∷ i_ptr ↦ k ∗ "iu" ∷ iu ↦ i0 ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z a.Res'.len ∧
        ∀ i < sint.nat k, resEqualL (ops.getD i zTOp) (am.res.getD i (zRes (W64 0)))
          (bm.res.getD i (zRes (W64 0))) = true⌝ : IProp GF)
      $$ [i iu]
  · iexists W64 0, _
    iframe
    ipureintro
    have h0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z a.Res'.len := by constructor <;> word
    refine ⟨h0.1, h0.2, ?_⟩
    intro i hi; exact absurd hi (by rw [show sint.nat (W64 0) = 0 from rfl]; exact Nat.not_lt_zero i)
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z a.Res'.len := ⟨Hk.1, Hif⟩
    clear Hif
    have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by word
    have hk2 : 0 ≤ sint.Z (k + W64 1) := by word
    have hk3 : sint.Z (k + W64 1) ≤ sint.Z a.Res'.len := by word
    have Hbb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z b.Res'.len := by constructor <;> word
    have Hbo : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z osl.len := by constructor <;> word
    list_elem rsa (sint.nat k) as ra
    list_elem rsb (sint.nat k) as rb
    list_elem ops (sint.nat k) as op
    list_elem am.res (sint.nat k) as rma
    list_elem bm.res (sint.nat k) as rmb
    simp only [Hb', _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index a.Res' (sint.Z k) rsa DFrac.discard ra Hk.1 $$ [] as -
    · isplit
      · iexact Hrsa
      · ipureintro; exact Hra_lookup
    simp only [Hbo, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index osl (sint.Z k) ops DFrac.discard op Hk.1 $$ [] as -
    · isplit
      · iexact Hops
      · ipureintro; exact Hop_lookup
    simp only [Hb', _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index a.Res' (sint.Z k) rsa DFrac.discard ra Hk.1 $$ [] as -
    · isplit
      · iexact Hrsa
      · ipureintro; exact Hra_lookup
    simp only [Hbb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index b.Res' (sint.Z k) rsb DFrac.discard rb Hk.1 $$ [] as -
    · isplit
      · iexact Hrsb
      · ipureintro; exact Hrb_lookup
    ihave #Hta := BigSepL2.bigSepL2_lookup (Φ := fun _ r rm => tresOwn (GF := GF) r rm)
      Hra_lookup Hrma_lookup $$ Hra
    ihave #Htb := BigSepL2.bigSepL2_lookup (Φ := fun _ r rm => tresOwn (GF := GF) r rm)
      Hrb_lookup Hrmb_lookup $$ Hrb
    wp_apply wp_resEqual op ra rb rma rmb $$ []
    · isplit
      · iexact Hta
      · iexact Htb
    have hg : resEqualL (ops.getD (sint.nat k) zTOp) (am.res.getD (sint.nat k) (zRes (W64 0)))
        (bm.res.getD (sint.nat k) (zRes (W64 0))) = resEqualL op rma rmb := by
      simp only [List.getD_eq_getElem?_getD, Hop_lookup, Hrma_lookup, Hrmb_lookup, Option.getD_some]
    cases hr : resEqualL op rma rmb
    · wp_auto
      wp_for_post
      have hkl : sint.nat k < am.res.length := by word
      rw [decide_eq_false (fun h => by have := h.2.2.2 _ hkl; rw [hg, hr] at this; exact Bool.false_ne_true this)]
      iapply HΦ; itrivial
    · wp_auto
      wp_for_post
      iframe
      iexists k + W64 1, k
      iframe
      ipureintro
      refine ⟨hk2, hk3, ?_⟩
      intro i hi
      rw [hk1] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact Hk.2.2 i hi
      · rw [hi, hg, hr]
  · have hle : am.res.length ≤ sint.nat k := by word
    rw [decide_eq_true ⟨by rw [← Ha5, ← Hb5]; exact Hok, Hl1, Hl2,
      fun i hi => Hk.2.2 i (Nat.lt_of_lt_of_le hi hle)⟩]
    iapply HΦ; itrivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
