/-
The code's bound on the replica count (notes/epaxos-optimized-quorum-plan.md §12.2, problem 2, and
§12.7): the model's `EpN` (`Model/State.lean`, frozen) has only EPaxos*'s validity condition, while the
code's proofs, copied from `Epaxos/` (whose `EpN` was `n = 2f + 1`, `2 ≤ f ≤ 3`), use a bound on `n`
for the `int32`/`int64` ranges of replica ids and slice lengths. `EpBound` is that bound, a `Prop`
class beside `[EpN]` (etc/copy-part.py turns each copy's `[EpN]` into `[EpN] [EpBound]`); the deployment
(`examples.epaxosnet.EpCfg`) provides it. `3 ≤ n ≤ 7` for now (the deployment's `MinReplicas` is 3;
the old proofs' `nR ≤ 7`); milestone M4 replaces it by the bound the code needs (`n < 2 ^ 31`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.State

@[expose] public section

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

/-- The replica count the code's proofs are stated for: `3 ≤ n ≤ 7`, `n = 2f + 1` (the replica
framework's quorum sizes are computed from `F` and `N`; h145 added `n_odd` for `replica.Quorum`/`New`). -/
class EpBound [EpN] : Prop where
  n_ge : 3 ≤ EpN.n
  n_le : EpN.n ≤ 7
  n_odd : EpN.n = 2 * EpN.f + 1

section
variable [EpN] [EpBound]
theorem nR_ge : 3 ≤ nR := by rw [nR_unfold]; exact EpBound.n_ge
theorem nR_le : nR ≤ 7 := by rw [nR_unfold]; exact EpBound.n_le
theorem nR_eq : nR = 2 * fR + 1 := by rw [nR_unfold, fR_unfold]; exact EpBound.n_odd
theorem fR_ge : 1 ≤ fR := by have := nR_eq; have := nR_ge; omega
theorem fR_le : fR ≤ 3 := by have := nR_eq; have := nR_le; omega
/-- The three replica counts (`1 ≤ F ≤ 3`): for the arithmetic that `omega` cannot do with a variable
divisor. -/
theorem nR_cases : nR = 3 ∨ nR = 5 ∨ nR = 7 := by have := nR_eq; have := nR_ge; have := nR_le; omega
end

theorem mod_lt_two {a n : Nat} (h : a < 2 * n) : a % n = if a < n then a else a - n := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The first `k ≤ n` replicas after `r` in the cyclic order are distinct (as `Epaxos/`'s). -/
theorem cyc_nodup {n r k : Nat} (hr : r < n) (hk : k ≤ n) :
    ((List.range k).map (fun j => (r + 1 + j) % n)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro x y hx hy hne h
  simp only [List.mem_range] at hx hy
  rw [mod_lt_two (by omega), mod_lt_two (by omega)] at h
  split at h <;> split at h <;> omega

/-- `ep_n` under `[EpBound]`: also the bounds and `nR_unfold` (as `Epaxos/`'s `ep_n`; without an
`EpBound` instance this expansion fails and the model's, `Model/State.lean`, is used). -/
macro_rules | `(tactic| ep_n) => `(tactic| (
  have := nR_ge_f; have := nR_ge_e; have := eR_le_f; have := nR_ge; have := nR_le;
  have := nR_unfold; have := fR_unfold))

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
