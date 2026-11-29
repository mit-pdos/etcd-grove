/- Lean-first (no Rocq counterpart).

# The hraft kit's machines, by index

Which program each machine of the statements' machine lists runs (`hraft_dist.machines`,
`crashServers`, `stableMachines`; `TopLevelDefs.lean`, `TopLevelCrashDefs.lean`): machine `0` the
orchestrator, `1 + c` client `c`, `1 + nc + k` server `k` (for the crash lists, server `k` at index
`k` of `crashServers`, the orchestrator and the clients at their indexes of `stableMachines`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.TopLevelCrashDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace hraft_dist

section machines
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

theorem getElem?_map_range {α : Type _} (n i : Nat) (f : Nat → α) (a : α)
    (h : ((List.range n).map f)[i]? = some a) : i < n ∧ a = f i := by
  rw [List.getElem?_map] at h
  by_cases hi : i < n
  · rw [List.getElem?_range hi] at h
    exact ⟨hi, (Option.some.inj h).symm⟩
  · rw [List.getElem?_eq_none (by simpa using hi)] at h
    cases h

/-- **Machine `i` of the no-crash deployment**: the orchestrator, a client's or a server's. -/
theorem machines_getElem? (d : Deployment) (σ : Nat → state) (i : Nat) (m : Expr × state)
    (h : (machines d σ)[i]? = some m) :
    (i = 0 ∧ m = (orchProg d, σ 0)) ∨
    (∃ c, c < d.clients.length ∧ i = 1 + c ∧ m = (clientProg d c, σ (1 + c))) ∨
    (∃ k, k < d.servers.length ∧ i = 1 + d.clients.length + k ∧
      m = (serverProg d k, σ (1 + d.clients.length + k))) := by
  unfold machines at h
  cases i with
  | zero =>
    left
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  | succ i =>
    right
    simp only [List.getElem?_cons_succ] at h
    rw [List.getElem?_append] at h
    split at h
    · rename_i hi
      obtain ⟨hc, rfl⟩ := getElem?_map_range _ _ _ _ h
      exact .inl ⟨i, hc, by omega, rfl⟩
    · rename_i hi
      simp only [List.length_map, List.length_range] at hi h
      obtain ⟨hk, rfl⟩ := getElem?_map_range _ _ _ _ h
      refine .inr ⟨i - d.clients.length, hk, by omega, ?_⟩
      congr 2 <;> omega

/-- **Crashing machine `i`**: server `i`'s restartable machine. -/
theorem crashServers_getElem? (d : Deployment) (σ : Nat → state) (i : Nat) (m : Expr × state)
    (h : (crashServers d σ)[i]? = some m) :
    i < d.servers.length ∧ m = (rserverProg d i, σ (1 + d.clients.length + i)) :=
  getElem?_map_range _ _ _ _ h

/-- **Stable machine `i` of the crash deployment**: the orchestrator or a client's. -/
theorem stableMachines_getElem? (d : Deployment) (σ : Nat → state) (i : Nat) (m : Expr × state)
    (h : (stableMachines d σ)[i]? = some m) :
    (i = 0 ∧ m = (orchProg d, σ 0)) ∨
    (∃ c, c < d.clients.length ∧ i = 1 + c ∧ m = (clientProg d c, σ (1 + c))) := by
  unfold stableMachines at h
  cases i with
  | zero =>
    left
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  | succ i =>
    right
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨hc, rfl⟩ := getElem?_map_range _ _ _ _ h
    exact ⟨i, hc, by omega, rfl⟩

theorem machines_length (d : Deployment) (σ : Nat → state) :
    (machines d σ).length = 1 + d.clients.length + d.servers.length := by
  simp [machines]; omega

end machines

end hraft_dist
end Perennial
