/-
The digits of a duration's text (`time.natText`, `time.fracDigits`): what they are read back as, and how many. Pure; for the proofs of
`ParseDuration` and of `Duration.format`. Lean-first.
-/
module

public import Spec.time.ParseDuration
public import Perennial.Proof.time.ParseDurationBasics
public import Perennial.Proof.internal.strconv.FormatBasics

@[expose] public section

noncomputable section

namespace Perennial

namespace time
open internal.strconv

theorem digitsNat_cons (c : w8) (t : GoString) :
    digitsNat (c :: t) = (c.toNat - 48) * 10 ^ t.length + digitsNat t := by
  have key : ∀ (t : GoString) (a : Nat), t.foldl (fun a c => a * 10 + (c.toNat - 48)) a =
      a * 10 ^ t.length + t.foldl (fun a c => a * 10 + (c.toNat - 48)) 0 := by
    intro t
    induction t with
    | nil => simp
    | cons c t ih =>
      intro a
      simp only [List.foldl_cons, List.length_cons]
      rw [ih, ih (0 * 10 + _), Nat.pow_succ, Nat.add_mul, Nat.zero_mul, Nat.zero_add, Nat.mul_assoc,
        Nat.mul_comm 10, Nat.add_assoc]
  show (c :: t).foldl _ 0 = _
  rw [List.foldl_cons, key]
  simp [digitsNat]

theorem digitChar10 {g : Nat} (h : g < 10) : (digitChar g).toNat = 48 + g := by
  have : ∀ g : Fin 10, (digitChar g.val).toNat = 48 + g.val := by decide +kernel
  exact this ⟨g, h⟩

theorem W8_digit {g : Nat} (h : g < 10) : (W8 (48 + (g : Nat) : Int)).toNat = 48 + g := by
  have : ∀ g : Fin 10, (W8 (48 + (g.val : Nat) : Int)).toNat = 48 + g.val := by decide +kernel
  exact this ⟨g, h⟩

theorem natText_facts (n : Nat) (h : n < 2 ^ 64) :
    (∀ c ∈ natText n, isDecDigit c = true) ∧ digitsNat (natText n) = n ∧ natText n ≠ [] := by
  have hn : (W64 (n : Int)).toNat = n := by
    have : uint.nat (W64 (n : Int)) = n := by word
    exact this
  unfold natText fmtUint
  rw [dite_eq_left (by decide), hn]
  have hlt := baseDigits_lt (W64 10).toNat (by decide) n
  have hv := digitsVal_baseDigits (W64 10).toNat (by decide) n
  have hne := baseDigits_ne_nil (W64 10).toNat (by decide) n
  generalize baseDigits (W64 10).toNat _ n = ds at hlt hv hne ⊢
  have h10 : (W64 10).toNat = 10 := rfl
  rw [h10] at hlt hv
  refine ⟨?_, ?_, by simpa using hne⟩
  · intro c hc
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
    rw [isDecDigit_iff, digitChar10 (hlt g hg)]
    have := hlt g hg
    omega
  · rw [← hv]
    clear hv hne h
    induction ds using list_snoc_induction with
    | nil => rfl
    | append_singleton l a ih =>
      rw [List.map_append, List.map_singleton, digitsNat_snoc,
        ih (fun d hd => hlt d (List.mem_append_left _ hd)), digitsVal_append,
        digitChar10 (hlt a (by simp))]
      omega

theorem fracDigits_facts (p : Nat) : ∀ (v q V : Nat) (acc : GoString),
    (∀ c ∈ acc, isDecDigit c = true) → acc.length ≤ q → digitsNat acc * 10 ^ (q - acc.length) = V →
    (∀ c ∈ fracDigits v p acc, isDecDigit c = true) ∧ (fracDigits v p acc).length ≤ p + q ∧
      digitsNat (fracDigits v p acc) * 10 ^ (p + q - (fracDigits v p acc).length) =
        v % 10 ^ p * 10 ^ q + V := by
  induction p with
  | zero =>
    intro v q V acc h1 h2 h3
    simp only [fracDigits, Nat.zero_add, Nat.pow_zero, Nat.mod_one, Nat.zero_mul]
    exact ⟨h1, h2, h3⟩
  | succ p ih =>
    intro v q V acc h1 h2 h3
    have hg : v % 10 < 10 := Nat.mod_lt _ (by decide)
    have key := ih (v / 10) (q + 1) (v % 10 * 10 ^ q + V)
      (if acc = [] ∧ v % 10 = 0 then [] else W8 (48 + (v % 10 : Nat)) :: acc) (by
        split
        · simp
        · intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · rw [isDecDigit_iff, W8_digit hg]; omega
          · exact h1 c hc) (by split <;> simp <;> omega) (by
        split
        · rename_i h
          obtain ⟨rfl, h⟩ := h
          simp only [digitsNat_nil, Nat.zero_mul] at h3 ⊢
          rw [h, ← h3, Nat.zero_mul]
        · rw [digitsNat_cons, W8_digit hg, List.length_cons, Nat.add_sub_add_right, Nat.add_mul,
            Nat.add_sub_cancel_left, h3, Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' h2])
    rw [fracDigits]
    rw [show p + 1 + q = p + (q + 1) by omega]
    refine ⟨key.1, key.2.1, key.2.2.trans ?_⟩
    have hm : v % 10 ^ (p + 1) = v / 10 % 10 ^ p * 10 + v % 10 := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul]; omega
    rw [hm, Nat.add_mul, Nat.pow_succ, Nat.mul_comm (10 ^ q) 10, ← Nat.mul_assoc, Nat.add_assoc]

theorem fracText_length (v p : Nat) : (fracText v p).length ≤ p + 1 := by
  have := (fracDigits_facts p v 0 0 [] (by simp) (Nat.le_refl _) rfl).2.1
  unfold fracText
  split
  · simp
  · simp only [List.length_cons]; omega

end time

end Perennial
