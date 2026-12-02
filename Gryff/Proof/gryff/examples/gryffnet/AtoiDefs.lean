/- Lean-first (no Rocq counterpart).

The driver's `atoi` (`gryffnet.go`), as pure functions: `decVal` (the value of a string of digits, what
`atoi` computes on one), `isDigit`; and that `atoi` of a port's decimal (`fmt.decimalNat`, what a valid
address's port is: `AddrFacts.addrOk_shape`) is the port (`decVal_decimalNat`). (The definitions moved
from the kit's `KitServer.lean`, unchanged.)
-/
module

public import Gryff.Proof.gryff.examples.gryffnet.AddrFacts

@[expose] public section

noncomputable section

namespace Perennial

namespace gryff.examples.gryffnet

/-- The decimal value of a string of digits. -/
def decVal (s : List w8) : Nat := s.foldl (fun n c => n * 10 + (uint.nat c - 48)) 0

/-- A decimal digit's byte. -/
def isDigit (c : w8) : Prop := 48 ≤ uint.nat c ∧ uint.nat c ≤ 57

theorem decVal_snoc (s : List w8) (c : w8) :
    decVal (s ++ [c]) = decVal s * 10 + (uint.nat c - 48) := by
  unfold decVal; simp [List.foldl_append]

theorem foldl_dec_lt (s : List w8) (h : ∀ c ∈ s, isDigit c) (a : Nat) :
    s.foldl (fun n c => n * 10 + (uint.nat c - 48)) a < (a + 1) * 10 ^ s.length := by
  induction s generalizing a with
  | nil => simp
  | cons c s ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hc := h c (by simp)
    unfold isDigit at hc
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (a * 10 + (uint.nat c - 48))
    calc _ < (a * 10 + (uint.nat c - 48) + 1) * 10 ^ s.length := this
      _ ≤ (a + 1) * 10 * 10 ^ s.length := Nat.mul_le_mul_right _ (by omega)
      _ = (a + 1) * 10 ^ (s.length + 1) := by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 10]

theorem decVal_lt (s : List w8) (h : ∀ c ∈ s, isDigit c) : decVal s < 10 ^ s.length := by
  have := foldl_dec_lt s h 0
  unfold decVal; simpa using this

theorem uint_digitByte {d : Nat} (h : d < 10) : uint.nat (fmt.digitByte d) = 48 + d := by
  have := gryff_dist.digitByte_toNat h
  unfold uint.nat
  rw [← this]

/-- A decimal's bytes are digits. -/
theorem decimalNat_digits (n : Nat) : ∀ c ∈ fmt.decimalNat n, isDigit c := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c hc
    rw [fmt.decimalNat_eq] at hc
    rw [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · split at hc
      · simp at hc
      · exact ih (n / 10) (by omega) c hc
    · unfold isDigit
      rw [uint_digitByte (Nat.mod_lt _ (by decide))]
      have := Nat.mod_lt n (show 10 > 0 by decide)
      omega

/-- **`atoi` of a decimal is its value.** -/
theorem decVal_decimalNat (n : Nat) : decVal (fmt.decimalNat n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [fmt.decimalNat_eq, decVal_snoc, uint_digitByte (Nat.mod_lt _ (by decide))]
    split
    · rename_i h
      simp only [decVal, List.foldl_nil]
      omega
    · rw [ih (n / 10) (by omega)]
      omega

theorem decimalNat_length_port {n : Nat} (h : n ≤ 65535) : (fmt.decimalNat n).length ≤ 5 :=
  fmt.length_decimalNat_le n 5 (by decide) (by omega)

end gryff.examples.gryffnet

end Perennial
