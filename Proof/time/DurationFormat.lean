/-
The text of a duration as `Duration.format` writes it: from its end, digit by digit. The decimal form's and the fraction's last step, their lengths,
and `durationText`'s length, at most 24 bytes (the array has 32, and a negative duration needs one more). Pure. Lean-first.
-/
module

public import Spec.time.Duration__format
public import Proof.time.DurationTextFacts

@[expose] public section

noncomputable section

namespace Perennial
namespace time
open internal.strconv

theorem digitChar_lt10 {g : Nat} (h : g < 10) : digitChar g = W8 (48 + (g : Nat) : Int) := by
  unfold digitChar; rw [ite_eq_left h]

theorem natText_eq (n : Nat) (h : n < 2 ^ 64) : natText n = (baseDigits 10 (by decide) n).map digitChar := by
  have hn : (W64 (n : Int)).toNat = n := by
    have : uint.nat (W64 (n : Int)) = n := by word
    exact this
  unfold natText fmtUint
  rw [dite_eq_left (by decide), hn]
  rfl

theorem natText_lt10 {n : Nat} (h : n < 10) : natText n = [W8 (48 + (n : Nat) : Int)] := by
  rw [natText_eq n (by omega), baseDigits, ite_eq_left h, List.map_singleton, digitChar_lt10 h]

theorem natText_step {n : Nat} (h : 10 ≤ n) (hn : n < 2 ^ 64) :
    natText n = natText (n / 10) ++ [W8 (48 + (n % 10 : Nat) : Int)] := by
  rw [natText_eq n hn, natText_eq (n / 10) (by omega), baseDigits, ite_eq_right (by omega), List.map_append, List.map_singleton,
    digitChar_lt10 (Nat.mod_lt _ (by decide))]

/-- The digits of `n`, none for 0 (what `fmtInt`'s loop has left to write). -/
def digitsOf (n : Nat) : GoString := if n = 0 then [] else natText n

theorem digitsOf_step {n : Nat} (h : 0 < n) (hn : n < 2 ^ 64) :
    digitsOf n = digitsOf (n / 10) ++ [W8 (48 + (n % 10 : Nat) : Int)] := by
  unfold digitsOf
  rw [ite_eq_right (by omega)]
  by_cases h10 : n < 10
  · rw [ite_eq_left (by omega), natText_lt10 h10, Nat.mod_eq_of_lt h10]; rfl
  · rw [ite_eq_right (by omega), natText_step (by omega) hn]

theorem natText_length_le {n k : Nat} (hn : n < 2 ^ 64) (h : n < 10 ^ (k + 1)) : (natText n).length ≤ k + 1 := by
  rw [natText_eq n hn, List.length_map]
  exact baseDigits_length_le_pow _ _ k n h

theorem durationText_length_le {u : Nat} (hu : u ≤ 2 ^ 63) : (durationText u).length ≤ 24 := by
  have f3 := fracText_length u 3
  have f6 := fracText_length u 6
  have f9 := fracText_length u 9
  unfold durationText
  dsimp only
  repeat' split
  · decide
  · have := natText_length_le (n := u) (k := 2) (by omega) (by omega)
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · have := natText_length_le (n := u / 1000) (k := 2) (by omega) (by omega)
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · have := natText_length_le (n := u / 1000000) (k := 2) (by omega) (by omega)
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  all_goals
    have h1 := natText_length_le (n := u / 1000000000 % 60) (k := 1) (by omega) (by omega)
    have h2 := natText_length_le (n := u / 1000000000 / 60 % 60) (k := 1) (by omega) (by omega)
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · have := natText_length_le (n := u / 1000000000 / 60) (k := 1) (by omega) (by omega)
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · have := natText_length_le (n := u / 1000000000 / 3600) (k := 6) (by omega) (by omega)
    simp only [List.length_append, List.length_cons, List.length_nil]; omega

/-- `buf` with a byte written before its tail. -/
theorem drop_set_pred {ys : List w8} {i : Nat} (c : w8) (h : i < ys.length) : (ys.set i c).drop i = c :: ys.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h), List.getElem_set_self, List.drop_set_of_lt (by omega)]

end time
end Perennial
