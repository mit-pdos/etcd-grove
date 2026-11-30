/- Lean-first (no Rocq counterpart). The proof of `dropped`. -/
module

public import WalTester.Spec.github_com.mit_pdos.etcd_grove.examples.etcd.wal.dropped

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_wal

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.wal

section pure
variable [GooseExts]

theorem tDropped_take_drop_succ (h : List TOp) (i j : Nat) (p : TOp) (hij : i + 1 ≤ j)
    (hp : h[j]? = some p) :
    (h.take (j + 1)).drop (i + 1) = (h.take j).drop (i + 1) ++ [p] := by
  have hj : j < h.length := by
    rcases Nat.lt_or_ge j h.length with hl | hl
    · exact hl
    · rw [List.getElem?_eq_none hl] at hp; cases hp
  rw [List.take_add_one, hp, Option.toList_some, List.drop_append_of_le_length]
  rw [List.length_take]; omega

theorem tDropped_of (h : List TOp) (i : Nat) (o : TOp) (ho : h[i]? = some o) :
    tDropped h i = tDropsAfter o.idx (h.drop (i + 1)) := by
  unfold tDropped; rw [ho]

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.wal.Assumptions]

theorem dropped.wp_proof : dropped.spec (GF := GF) (hG := hG) := by
  intro s h i hi0 hil
  wp_start as Hr
  iunfold opsRep at Hr
  icases Hr with ⟨%es, #Hs, #Hel⟩
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hel_len := opsElems_length $$ Hel
  ihave HΦ := ret_gen _ _ _ $$ HΦ
  have hil' : sint.nat i < es.length := by omega
  obtain ⟨vi, Hvi⟩ : ∃ v, es[sint.nat i]? = some v := ⟨_, List.getElem?_eq_getElem hil'⟩
  have hbi : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z s.len := ⟨hi0, by
    have : sint.nat i < sint.nat s.len := by omega
    word⟩
  icases ownSlice_elem_acc (sint.Z i) vi s DFrac.discard es hi0 (by simpa [sint.nat] using Hvi) $$ Hs
    with ⟨Hvi, -⟩
  icases opsElems_lookup es h (sint.nat i) vi Hvi $$ Hel with ⟨%oi, %Hoi, Hopi⟩
  iunfold opRep at Hopi
  icases Hopi with ⟨%Hfi, -⟩
  obtain ⟨-, -, -, hixi, -⟩ := Hfi
  iStructNamed Hvi
  have hsucc : sint.nat (i + W64 1) = sint.nat i + 1 := by word
  have hJ0 : sint.nat i + 1 ≤ sint.nat i + 1 ∧ 0 ≤ sint.Z (i + W64 1) ∧
      sint.Z (i + W64 1) ≤ sint.Z s.len := by
    have : sint.nat i + 1 ≤ sint.nat s.len := by omega
    refine ⟨Nat.le_refl _, ?_, ?_⟩ <;> word
  wp_auto
  ihave HI : (∃ (j : w64),
      "j" ∷ j_ptr ↦ j ∗ "h" ∷ h_ptr ↦ s ∗ "i" ∷ i_ptr ↦ i ∗
      "%Ht" ∷ ⌜tDropsAfter oi.idx ((h.take (sint.nat j)).drop (sint.nat i + 1)) = false⌝ ∗
      "%Hj" ∷ ⌜sint.nat i + 1 ≤ sint.nat j ∧ 0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z s.len⌝ : IProp GF) $$ [j h i]
  · iexists i + W64 1
    iframe
    rw [hsucc]
    isplit
    · ipureintro
      rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]; rfl
    · ipureintro; exact hJ0
  wp_for HI
  cleanup_bool_decide
  wp_if_destruct
  · have hjl : sint.nat j < es.length := by
      have : sint.nat j < sint.nat s.len := by word
      omega
    obtain ⟨v, Hv⟩ : ∃ v, es[sint.nat j]? = some v := ⟨_, List.getElem?_eq_getElem hjl⟩
    have hb : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z s.len := ⟨Hj.2.1, Hif⟩
    simp only [hb, _root_.and_self, ↓reduceIte]
    icases ownSlice_elem_acc (sint.Z j) v s DFrac.discard es Hj.2.1 (by simpa [sint.nat] using Hv) $$ Hs
      with ⟨Hv, -⟩
    icases opsElems_lookup es h (sint.nat j) v Hv $$ Hel with ⟨%p, %Hp, Hop⟩
    iunfold opRep at Hop
    icases Hop with ⟨%Hf, -⟩
    obtain ⟨-, hdr, hhs, -, -⟩ := Hf
    iStructNamed Hv
    iStructNamed hs
    have hstep := tDropped_take_drop_succ h (sint.nat i) (sint.nat j) p Hj.1 Hp
    have hj1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
    have hJ : sint.nat i + 1 ≤ sint.nat j + 1 ∧ 0 ≤ sint.Z (j + W64 1) ∧
        sint.Z (j + W64 1) ≤ sint.Z s.len := by
      refine ⟨Nat.le_succ_of_le Hj.1, ?_, ?_⟩ <;> word
    wp_auto
    rw [hdr]
    cases hpd : p.drop
    · wp_auto
      wp_for_post
      iframe
      iexists j + W64 1
      iframe
      rw [hj1, hstep]
      isplit
      · ipureintro
        simp [tDropsAfter, List.any_append] at Ht ⊢
        exact ⟨Ht, by simp [hpd]⟩
      · ipureintro; exact hJ
    · wp_auto
      repeat (simp only [hb, hbi, _root_.and_self, ↓reduceIte]; wp_auto)
      rw [hixi, hhs]
      wp_if_destruct
      · wp_for_post
        iapply HΦ
        isplitl []
        · ipureintro
          rw [tDropped_of h (sint.nat i) oi Hoi]
          symm; unfold tDropsAfter
          rw [List.any_eq_true]
          refine ⟨p, ?_, by simp [hpd]; word⟩
          rw [List.mem_iff_getElem?]
          refine ⟨sint.nat j - (sint.nat i + 1), ?_⟩
          rw [List.getElem?_drop, ← Hp]; congr 1; omega
        · itrivial
      · wp_for_post
        iframe
        iexists j + W64 1
        iframe
        rw [hj1, hstep]
        isplit
        · ipureintro
          simp [tDropsAfter, List.any_append] at Ht ⊢
          refine ⟨Ht, fun _ => Nat.le_of_not_lt fun hc => Hif ?_⟩
          unfold uint.Z; unfold uint.nat at hc; omega
        · ipureintro; exact hJ
  · have hjn : sint.nat j = h.length := by
      have : sint.nat j = sint.nat s.len := by word
      omega
    rw [hjn, List.take_length] at Ht
    iapply HΦ
    isplitl []
    · ipureintro; rw [tDropped_of h (sint.nat i) oi Hoi, Ht]
    · itrivial

end proof

end etcd_wal
end EtcdGrove
end Perennial
