/-
The unknown fields a decoder leaves (`ufWire`) are whole wire fields (`WFields`), which is what the text encoder needs of
them.
-/
module

public import Proof.google_golang_org.protobuf.proto.UfWire

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

theorem varintVal_varintEnc (n : Nat) : varintVal (varintEnc n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold varintEnc
    split
    · rename_i h
      simp only [varintVal]
      have : (W8 n).toNat = n := by simp [BitVec.toNat_ofNat]; omega
      omega
    · rename_i h
      simp only [varintVal]
      rw [ih (n / 128) (by omega)]
      have : (W8 (n % 128 + 128)).toNat = n % 128 + 128 := by simp [BitVec.toNat_ofNat]; omega
      omega

private theorem varintEnc_length_le (k n : Nat) (h : n < 128 ^ (k + 1)) : (varintEnc n).length ≤ k + 1 := by
  induction k generalizing n with
  | zero =>
    unfold varintEnc
    rw [dif_pos (by simpa using h)]; simp
  | succ k ih =>
    unfold varintEnc
    split
    · simp
    · have : n / 128 < 128 ^ (k + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [Nat.pow_succ] at h; exact h
      have := ih _ this
      simp only [List.length_cons]; omega

theorem varintEnc_cont (n : Nat) : ∀ (i : Nat) (h : i + 1 < (varintEnc n).length), 128 ≤ ((varintEnc n)[i]'(by omega)).toNat := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i h
    by_cases hn : n < 128
    · have he : varintEnc n = [W8 n] := by rw [varintEnc, dif_pos hn]
      rw [he] at h; simp at h
    · have he : varintEnc n = W8 (n % 128 + 128) :: varintEnc (n / 128) := by rw [varintEnc, dif_neg hn]
      simp only [he] at h ⊢
      cases i with
      | zero =>
        have : (W8 (n % 128 + 128)).toNat = n % 128 + 128 := by simp [BitVec.toNat_ofNat]; omega
        simp only [List.getElem_cons_zero]; omega
      | succ i =>
        simp only [List.getElem_cons_succ]
        exact ih (n / 128) (by omega) i (by simpa using h)

theorem varintEnc_last (n : Nat) : ∀ b, (varintEnc n).getLast? = some b → b.toNat < 128 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b hb
    by_cases hn : n < 128
    · rw [varintEnc, dif_pos hn] at hb
      simp only [List.getLast?_singleton, Option.some.injEq] at hb
      subst hb
      have : (W8 n).toNat = n := by simp [BitVec.toNat_ofNat]; omega
      omega
    · rw [varintEnc, dif_neg hn] at hb
      have hne : varintEnc (n / 128) ≠ [] := by
        rw [varintEnc]; split <;> simp
      rw [List.getLast?_cons] at hb
      cases hl : (varintEnc (n / 128)).getLast? with
      | none => rw [List.getLast?_eq_none_iff] at hl; exact absurd hl hne
      | some x =>
        rw [hl] at hb; simp only [Option.getD_some, Option.some.injEq] at hb
        subst hb; exact ih _ (by omega) _ hl

theorem isVarint_varintEnc (n : Nat) (h : n < 2 ^ 64) : IsVarint (varintEnc n) := by
  refine ⟨?_, ?_, varintEnc_cont n, varintEnc_last n, ?_⟩
  · rw [varintEnc]; split <;> simp
  · exact varintEnc_length_le 9 n (Nat.lt_of_lt_of_le h (by decide))
  · rw [varintVal_varintEnc]; exact h

/-- **What the decoder leaves is whole fields.** -/
theorem ufWire_WFields {s : FieldSchema} {uf : List w8} (h : ufWire s uf) : WFields 10001 uf := by
  induction h with
  | nil => exact .nil _
  | cons num wt tag v rest ht hv _ _ ih =>
    refine .cons _ num wt tag v rest ?_ hv ih
    obtain ⟨h1, h2, h3⟩ := ht
    simp only [↓reduceIte] at h2 h3
    have hwt : wt ≤ 5 := by cases hv <;> omega
    refine ⟨h1, by simp only [Bool.false_eq_true, ↓reduceIte]; omega, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    subst h3
    exact ⟨isVarint_varintEnc _ (by omega), varintVal_varintEnc _⟩

end EtcdGrove
end Perennial
