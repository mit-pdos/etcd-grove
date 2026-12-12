/- Lean-first (no Rocq counterpart).

The proof of `distance.spec`: a loop of byte subtractions with borrow into a fresh slice, then `maskBits`.
-/
module

public import Chord.Spec.github_com.armon.go_chord.distance
public import Chord.Spec.github_com.armon.go_chord.maskBits

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem distance.wp_proof (wp_maskBits : maskBits.spec (GF := GF) (hG := hG)) :
    distance.spec (GF := GF) (hG := hG) := by
  intro a b A B da db bits w
  wp_start as ⟨Ha, Hb, %Hw⟩
  ihave %Hal := ownSlice_len $$ Ha
  ihave %Hbl := ownSlice_len $$ Hb
  (try wp_auto)
  wp_apply (wp_slice_make2 (V := w8) w) as %ds ⟨Hd, -⟩
  · ipureintro; exact Hw
  (try wp_auto)
  ihave HJ : (∃ (k : w64) (bor : w64) (cs : List w8), "k" ∷ k_ptr ↦ k ∗ "borrow" ∷ borrow_ptr ↦ bor ∗
      "Hd" ∷ ds ↦* cs ∗ "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ cs.length = sint.nat w⌝ : IProp GF) $$ [k borrow Hd]
  · iexists _, _, _; iframe k borrow Hd; ipureintro; simp
  wp_for HJ
  wp_if_destruct
  · have hkw : sint.Z k < sint.Z w := by simpa using Hif
    (try wp_auto)
    wp_if_destruct
    · list_elem B (sint.nat (b.len - W64 1 - k)) as y
      have hb : 0 ≤ sint.Z (b.len - W64 1 - k) ∧ sint.Z (b.len - W64 1 - k) < sint.Z b.len := by
        constructor <;> word
      simp only [hb, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index b _ B db y hb.1 $$ [Hb] as Hb
      · iframe Hb; ipureintro; exact Hy_lookup
      (try wp_auto)
      wp_if_destruct
      · list_elem A (sint.nat (a.len - W64 1 - k)) as x
        have ha : 0 ≤ sint.Z (a.len - W64 1 - k) ∧ sint.Z (a.len - W64 1 - k) < sint.Z a.len := by
          constructor <;> word
        simp only [ha, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index a _ A da x ha.1 $$ [Ha] as Ha
        · iframe Ha; ipureintro; exact Hx_lookup
        (try wp_auto)
        wp_if_destruct
        all_goals
          (try wp_auto)
          ihave %Hdl := ownSlice_len $$ Hd
          have hd : 0 ≤ sint.Z (w - W64 1 - k) ∧ sint.Z (w - W64 1 - k) < sint.Z ds.len := by
            constructor <;> word
          simp only [hd, _root_.and_self, ↓reduceIte]
          wp_apply wp_store_slice_index ds (sint.Z (w - W64 1 - k)) cs _ $$ [Hd] as Hd
          · iframe Hd; ipureintro; constructor <;> word
          (try wp_auto)
          wp_for_post
          (try wp_auto)
          iframe
          iexists _, _, _; iframe k borrow Hd; ipureintro; simp only [List.length_set]; constructor <;> word
      · (try wp_auto)
        wp_if_destruct
        all_goals
          (try wp_auto)
          ihave %Hdl := ownSlice_len $$ Hd
          have hd : 0 ≤ sint.Z (w - W64 1 - k) ∧ sint.Z (w - W64 1 - k) < sint.Z ds.len := by
            constructor <;> word
          simp only [hd, _root_.and_self, ↓reduceIte]
          wp_apply wp_store_slice_index ds (sint.Z (w - W64 1 - k)) cs _ $$ [Hd] as Hd
          · iframe Hd; ipureintro; constructor <;> word
          (try wp_auto)
          wp_for_post
          (try wp_auto)
          iframe
          iexists _, _, _; iframe k borrow Hd; ipureintro; simp only [List.length_set]; constructor <;> word
    · (try wp_auto)
      wp_if_destruct
      · list_elem A (sint.nat (a.len - W64 1 - k)) as x
        have ha : 0 ≤ sint.Z (a.len - W64 1 - k) ∧ sint.Z (a.len - W64 1 - k) < sint.Z a.len := by
          constructor <;> word
        simp only [ha, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index a _ A da x ha.1 $$ [Ha] as Ha
        · iframe Ha; ipureintro; exact Hx_lookup
        (try wp_auto)
        wp_if_destruct
        all_goals
          (try wp_auto)
          ihave %Hdl := ownSlice_len $$ Hd
          have hd : 0 ≤ sint.Z (w - W64 1 - k) ∧ sint.Z (w - W64 1 - k) < sint.Z ds.len := by
            constructor <;> word
          simp only [hd, _root_.and_self, ↓reduceIte]
          wp_apply wp_store_slice_index ds (sint.Z (w - W64 1 - k)) cs _ $$ [Hd] as Hd
          · iframe Hd; ipureintro; constructor <;> word
          (try wp_auto)
          wp_for_post
          (try wp_auto)
          iframe
          iexists _, _, _; iframe k borrow Hd; ipureintro; simp only [List.length_set]; constructor <;> word
      · (try wp_auto)
        wp_if_destruct
        all_goals
          (try wp_auto)
          ihave %Hdl := ownSlice_len $$ Hd
          have hd : 0 ≤ sint.Z (w - W64 1 - k) ∧ sint.Z (w - W64 1 - k) < sint.Z ds.len := by
            constructor <;> word
          simp only [hd, _root_.and_self, ↓reduceIte]
          wp_apply wp_store_slice_index ds (sint.Z (w - W64 1 - k)) cs _ $$ [Hd] as Hd
          · iframe Hd; ipureintro; constructor <;> word
          (try wp_auto)
          wp_for_post
          (try wp_auto)
          iframe
          iexists _, _, _; iframe k borrow Hd; ipureintro; simp only [List.length_set]; constructor <;> word
  · (try wp_auto)
    wp_apply wp_maskBits ds cs bits $$ [Hd] as ⟨%cs', Hd, -⟩
    · iframe Hd
    (try wp_auto)
    iapply HΦ
    iframe Ha Hb
    iexists cs'; iexact Hd

end proof

end github_com.armon.go_chord

end Perennial
