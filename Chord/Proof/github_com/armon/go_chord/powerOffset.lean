/- Lean-first (no Rocq counterpart).

The proof of `powerOffset.spec`: the sum in a fresh slice of room enough, an add with carry, then `maskBits` and
`trimLeadingZeros`.
-/
module

public import Chord.Spec.github_com.armon.go_chord.powerOffset
public import Chord.Spec.github_com.armon.go_chord.maskBits
public import Chord.Spec.github_com.armon.go_chord.trimLeadingZeros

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

set_option maxHeartbeats 1600000 in
theorem powerOffset.wp_proof (wp_maskBits : maskBits.spec (GF := GF) (hG := hG))
    (wp_trim : trimLeadingZeros.spec (GF := GF) (hG := hG)) :
    powerOffset.spec (GF := GF) (hG := hG) := by
  intro id I d exp mod
  wp_start as ⟨Hid, %Hexp⟩
  ihave %Hil := ownSlice_len $$ Hid
  (try wp_auto)
  have hq : sint.Z (BitVec.sdiv exp (W64 8)) = sint.Z exp / 8 := by
    rcases sdiv_cases exp (W64 8) (by decide) with h | h
    · exact h.2
    · have : sint.Z exp = exp.toInt := rfl
      omega
  wp_if_destruct
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try wp_auto)
  all_goals
    first
    | (generalize hg : BitVec.sdiv mod (W64 8) + W64 1 = wv
       wp_apply (wp_slice_make2 (V := w8) wv) as %sm ⟨Hs, -⟩
       · ipureintro; subst hg; word
       have Hwv : sint.Z id.len ≤ sint.Z wv ∧ sint.Z exp / 8 + 1 ≤ sint.Z wv := by
         subst hg; constructor <;> word)
    | (generalize hg : BitVec.sdiv exp (W64 8) + W64 1 = wv
       wp_apply (wp_slice_make2 (V := w8) wv) as %sm ⟨Hs, -⟩
       · ipureintro; subst hg; word
       have Hwv : sint.Z id.len ≤ sint.Z wv ∧ sint.Z exp / 8 + 1 ≤ sint.Z wv := by
         subst hg; constructor <;> word)
    | (generalize hg : id.len = wv
       wp_apply (wp_slice_make2 (V := w8) wv) as %sm ⟨Hs, -⟩
       · ipureintro; subst hg; word
       have Hwv : sint.Z id.len ≤ sint.Z wv ∧ sint.Z exp / 8 + 1 ≤ sint.Z wv := by
         subst hg; constructor <;> word)
  all_goals
    clear hg
    generalize BitVec.sdiv mod (W64 8) = qm at *
    have hq0 : 0 ≤ sint.Z exp / 8 := Int.ediv_nonneg Hexp (by decide)
    ihave %Hsl := ownSlice_len $$ Hs
    ihave %Hsw := ownSlice_wf $$ Hs
    simp only [List.length_replicate] at Hsl
    have hsl : sint.Z sm.len = sint.Z wv := by word
    (try wp_auto)
    have hk0 : 0 ≤ sint.Z (wv - id.len) ∧ sint.Z (wv - id.len) ≤ sint.Z sm.len ∧
        sint.Z sm.len ≤ sint.Z sm.cap := ⟨by word, by word, Hsw.2⟩
    simp only [hk0, _root_.and_self, ↓reduceIte]
    icases (ownSlice_split_all (wv - id.len) sm (DFrac.own 1) _ ⟨by word, by word⟩).1 $$ Hs
      with ⟨Hs1, Hs2⟩
    (try wp_auto)
    wp_apply (wp_slice_copy (slice.slice sm w8 (wv - id.len) sm.len) _ id I d) $$ [Hs2 Hid]
      as %c ⟨-, Hs2, Hid⟩
    · iframe Hs2 Hid
    have hcopy : ∀ (l m : List w8), m.length = l.length → l.take m.length ++ m.drop l.length = l := by
      intro l m h; rw [h, List.take_length, List.drop_of_length_le (by omega), List.append_nil]
    rw [hcopy I _ (by simp; word)]
    ihave Hs := ownSlice_combine (wv - id.len) sm (DFrac.own 1) _ I (W64 0) sm.len
      ⟨by simp; word, by word, by word, by word⟩ $$ Hs1 Hs2
    ihave Hs := (ownSlice_trivial_slice sm (DFrac.own 1) _).2 $$ Hs
    (try wp_auto)
    generalize BitVec.sdiv exp (W64 8) = q at *
    ihave HJ : (∃ (k carry : w64) (cs : List w8), "k" ∷ k_ptr ↦ k ∗ "carry" ∷ carry_ptr ↦ carry ∗
        "Hs" ∷ sm ↦* cs ∗ "%Hk" ∷ ⌜-1 ≤ sint.Z k ∧ sint.Z k < sint.Z wv ∧ cs.length = sint.nat wv⌝ : IProp GF)
      $$ [k carry Hs]
    · iexists _, _, _; iframe k carry Hs; ipureintro; simp
      have key : ∀ (a b : w64), 0 ≤ sint.Z b → sint.Z b + 1 ≤ sint.Z a →
          sint.Z (a - W64 1 - b) = sint.Z a - 1 - sint.Z b := by
        intro a b h1 h2; word
      have := key wv q (by omega) (by omega)
      have hwl : sint.Z wv < 2 ^ 63 := by word
      have hb : (sint.Z wv - 1 - sint.Z q).bmod 18446744073709551616 = sint.Z wv - 1 - sint.Z q := by
        rw [Int.bmod_eq_of_le] <;> omega
      refine ⟨?_, ?_, ?_⟩ <;> word
    wp_for HJ
    wp_if_destruct
    · (try wp_auto)
      wp_if_destruct
      · ihave %Hcl := ownSlice_len $$ Hs
        have hk : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sm.len := ⟨by word, by word⟩
        list_elem cs (sint.nat k) as x
        simp only [hk, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index sm (sint.Z k) cs _ x hk.1 $$ [Hs] as Hs
        · iframe Hs; ipureintro; exact Hx_lookup
        (try wp_auto)
        simp only [hk, _root_.and_self, ↓reduceIte]
        wp_apply wp_store_slice_index sm (sint.Z k) cs _ $$ [Hs] as Hs
        · iframe Hs; ipureintro; constructor <;> word
        (try wp_auto)
        wp_for_post
        (try wp_auto)
        iframe
        iexists _, _, _; iframe k carry Hs; ipureintro; simp only [List.length_set]
        refine ⟨by word, by word, Hk.2.2⟩
      (try wp_auto)
      have hc : carry = W64 0 := by
        exact Classical.byContradiction fun h => Hif (by have h' : ¬carry = 0#64 := h; simp [h'])
      rw [if_pos (by simp [hc])]
      (try wp_auto)
      wp_apply wp_maskBits sm cs mod $$ [Hs] as ⟨%cs', Hs, -⟩
      · iframe Hs
      (try wp_auto)
      wp_apply wp_trim sm cs' $$ [Hs] as %r ⟨%bs, Hr⟩
      · iframe Hs
      (try wp_auto)
      iapply HΦ
      iframe Hid
      iexists bs; iexact Hr
    · (try wp_auto)
      first
        | rw [if_pos (by simp)]
        | rw [if_neg (by simp)]
        | skip
      (try wp_auto)
      wp_apply wp_maskBits sm cs mod $$ [Hs] as ⟨%cs', Hs, -⟩
      · iframe Hs
      (try wp_auto)
      wp_apply wp_trim sm cs' $$ [Hs] as %r ⟨%bs, Hr⟩
      · iframe Hs
      (try wp_auto)
      iapply HΦ
      iframe Hid
      iexists bs; iexact Hr

end proof

end github_com.armon.go_chord

end Perennial
