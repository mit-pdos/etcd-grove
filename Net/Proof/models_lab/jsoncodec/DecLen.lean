/-
The lengths of jsoncodec's decimal renderings (`decNat`, `decU64`, `Quote.lean`): a natural below `10 ^ (k + 1)` has at
most `k + 1` digits, a `uint64` at most 20. Pure. (#99 gate, 2026-12-20: for etcdserverpb's `JsonEncHashKVLen`, which
had taken raft's copy, `raftpb.decU64_length_le` in `Proof/go_etcd_io/raft/v3/raftpb/ConfStateJson.lean`, outside
raft's API.)
-/
module

public import Net.Proof.models_lab.jsoncodec.Quote

@[expose] public section

noncomputable section

namespace Perennial
namespace models_lab.jsoncodec

/-- `decNat n` has at most `k + 1` digits for `n < 10 ^ (k + 1)`. -/
theorem decNat_length_le : ∀ (k n : Nat), n < 10 ^ (k + 1) → (decNat n).length ≤ k + 1 := by
  intro k
  induction k with
  | zero => intro n h; rw [decNat]; simp at h; simp [h]
  | succ k ih =>
    intro n hn
    rw [decNat]
    by_cases h : n < 10
    · simp [h]
    · simp only [h, ↓reduceIte, List.length_append, List.length_singleton]
      have := ih (n / 10) (by rw [Nat.pow_succ] at hn; omega)
      omega

/-- A `uint64` in decimal: at most 20 digits. -/
theorem decU64_length_le (x : w64) : (decU64 x).length ≤ 20 := by
  unfold decU64
  exact decNat_length_le 19 _ (Nat.lt_trans x.isLt (by decide))

end models_lab.jsoncodec
end Perennial
