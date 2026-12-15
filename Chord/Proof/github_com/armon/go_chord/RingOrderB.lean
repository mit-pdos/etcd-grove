/- Lean-first (no Rocq counterpart).

`bytes.Compare`'s results (`bytes.compareResult`) read as `go.GoStringLt`, for the functional specs of
`between` and `betweenRightIncl` and chordnet's `Before` (pure).
-/
module

public import Chord.Proof.github_com.armon.go_chord.RingOrder
public import Perennial.Proof.bytes.Base

@[expose] public section

noncomputable section

namespace Perennial

namespace github_com.armon.go_chord

open Perennial.go

/-- `bytes.Compare(a, b) == 1` is `b < a`. -/
theorem cmp_eq_one (a b : List w8) : bytes.compareResult a b = W64 1 ↔ GoStringLt b a := by
  have irr := goStringLt_irrefl
  have tri := goStringLt_trichotomy a b
  have tr := @goStringLt_trans
  unfold bytes.compareResult
  by_cases h : GoStringLt a b
  · simp only [h, ↓reduceIte]
    constructor
    · intro h'; exact absurd h' (by decide)
    · intro h'; exact absurd (tr h h') (irr a)
  · by_cases he : a = b
    · subst he; simp only [h, ↓reduceIte]
      constructor
      · intro h'; exact absurd h' (by decide)
      · intro h'; exact h'.elim
    · simp only [h, he, ↓reduceIte, true_iff]
      rcases tri with h1 | h1 | h1
      · exact absurd h1 h
      · exact absurd h1 he
      · exact h1

/-- `cmp_eq_one` with the literal as the translation writes it. -/
theorem cmp_eq_one' (a b : List w8) : bytes.compareResult a b = 1#64 ↔ GoStringLt b a :=
  cmp_eq_one a b

/-- `bytes.Compare(a, b) == -1` is `a < b`. -/
theorem cmp_eq_neg (a b : List w8) : bytes.compareResult a b = W64 (-1) ↔ GoStringLt a b := by
  unfold bytes.compareResult
  by_cases h : GoStringLt a b
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, iff_false]
    split <;> decide

/-- `bytes.Compare(a, b) >= 0` is `b ≤ a`. -/
theorem cmp_ge (a b : List w8) :
    sint.Z (W64 0) ≤ sint.Z (bytes.compareResult a b) ↔ GoStringLe b a := by
  have tri := goStringLt_trichotomy a b
  unfold bytes.compareResult GoStringLe
  by_cases h : GoStringLt a b
  · simp only [h, ↓reduceIte]
    have irr := goStringLt_irrefl
    have tr := @goStringLt_trans
    constructor
    · intro h'; exact absurd h' (by decide)
    · rintro (rfl | h'); exact absurd h (irr _); exact absurd (tr h h') (irr _)
  · by_cases he : a = b
    · subst he; simp only [h, ↓reduceIte, true_or, iff_true]; decide
    · simp only [h, he, ↓reduceIte]
      rcases tri with h1 | h1 | h1
      · exact absurd h1 h
      · exact absurd h1 he
      · constructor
        · intro _; exact Or.inr h1
        · intro _; decide

/-- `cmp_ge` with `sint.Z (W64 0)` reduced to `0`. -/
theorem cmp_ge' (a b : List w8) :
    0 ≤ sint.Z (bytes.compareResult a b) ↔ GoStringLe b a := by
  have h := cmp_ge a b
  have h0 : sint.Z (W64 0) = 0 := by decide
  rw [h0] at h; exact h

end github_com.armon.go_chord

end Perennial
