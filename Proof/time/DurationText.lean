/-
The text of a duration (`time.durationText`, `Spec/time/ParseDuration.lean`) is no number: `strconv.ParseInt` refuses
it with a syntax error. (real start-up, 2026-12-24)
-/
module

public import Spec.time.ParseDuration

@[expose] public section

noncomputable section

namespace Perennial

open internal.strconv

/-- `c` is not a decimal digit. -/
def time.notDigit (c : w8) : Prop := ∀ d, digitVal c = some d → 10 ≤ d

theorem time.parseInt_natText (n : Nat) (c : w8) (cs : GoString) (hc : time.notDigit c) :
    parseInt (time.natText n ++ c :: cs) 10 0 = .errSyntax := by
  have h := parseUint_fmtUint10 (W64 n)
  obtain ⟨x, xs, hx, h1, h2⟩ := fmtUint10_head (W64 n)
  have hp : parseUint (time.natText n ++ c :: cs) 10 0 = .errSyntax := by
    have hne : time.natText n ++ c :: cs ≠ [] := by simp
    have hne' : fmtUint (W64 n) (W64 10) ≠ [] := by rw [hx]; simp
    rw [parseUint_of_ne hne]
    rw [parseUint_of_ne hne'] at h
    rw [parseDigits_append_ok]
    unfold time.natText
    rw [show effBitSize 0 = effBitSize 64 from rfl, h]
    simp only
    cases hd : digitVal c with
    | none => exact parseDigits_cons_none hd
    | some d => exact parseDigits_cons_ge hd (hc d hd)
  unfold time.natText at hp ⊢
  rw [hx] at hp ⊢
  rw [List.cons_append] at hp ⊢
  simp only [parseInt, if_neg h2, if_neg h1, parseIntOf, hp]

theorem time.notDigit_of (c : w8) (h : (digitVal c).all (fun d => decide (10 ≤ d)) = true) : time.notDigit c := by
  intro d hd
  rw [hd] at h
  simpa using h

/-- A unit's first byte, after a fraction or not. -/
theorem time.parseInt_natFrac (n v p : Nat) (c : w8) (cs : GoString) (hc : time.notDigit c) :
    parseInt (time.natText n ++ (time.fracText v p ++ c :: cs)) 10 0 = .errSyntax := by
  unfold time.fracText
  split
  · exact time.parseInt_natText n c cs hc
  · exact time.parseInt_natText n (W8 46) _ (time.notDigit_of _ (by decide))

/-- The text of a duration is no number. -/
theorem time.parseInt_durationText (u : Nat) : parseInt (time.durationText u) 10 0 = .errSyntax := by
  unfold time.durationText
  split
  · decide
  split
  · exact time.parseInt_natText _ (W8 110) _ (time.notDigit_of _ (by decide))
  split
  · exact time.parseInt_natFrac _ _ _ (W8 194) _ (time.notDigit_of _ (by decide))
  split
  · exact time.parseInt_natFrac _ _ _ (W8 109) _ (time.notDigit_of _ (by decide))
  simp only
  split
  · exact time.parseInt_natFrac _ _ _ (W8 115) _ (time.notDigit_of _ (by decide))
  split
  · exact time.parseInt_natText _ (W8 109) _ (time.notDigit_of _ (by decide))
  · exact time.parseInt_natText _ (W8 104) _ (time.notDigit_of _ (by decide))

end Perennial
