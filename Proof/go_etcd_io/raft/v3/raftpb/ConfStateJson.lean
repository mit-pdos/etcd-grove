/-
The length facts behind the JSON of a `raftpb.ConfState` (jsongen's same-package methods,
`json_model_gen.go`; ax-codec item 3, 2026-12-03): a `uint64` in decimal has at most 20 digits.
-/
module

public import Net.Proof.models_lab.jsoncodec.Quote

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- `decNat n` has at most `k + 1` digits for `n < 10 ^ k`. -/
theorem raftpb.decNat_length_le : ∀ (k n : Nat), n < 10 ^ k →
    (models_lab.jsoncodec.decNat n).length ≤ k + 1 := by
  intro k
  induction k with
  | zero => intro n h; rw [models_lab.jsoncodec.decNat]; simp at h; simp [h]
  | succ k ih =>
    intro n hn
    rw [models_lab.jsoncodec.decNat]
    by_cases h : n < 10
    · simp [h]
    · simp only [h, ↓reduceIte, List.length_append, List.length_singleton]
      have := ih (n / 10) (by rw [Nat.pow_succ] at hn; omega)
      omega

/-- A `uint64` in decimal: at most 20 digits. -/
theorem raftpb.decU64_length_le (x : w64) : (models_lab.jsoncodec.decU64 x).length ≤ 20 := by
  unfold models_lab.jsoncodec.decU64
  apply raftpb.decNat_length_le 19
  have := x.isLt
  have h : (2 : Nat) ^ 64 < 10 ^ 20 := by decide
  omega

end EtcdGrove
end Perennial
