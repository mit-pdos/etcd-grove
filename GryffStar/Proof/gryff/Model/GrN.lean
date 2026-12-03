-- The copy for the part `GryffStar/` of `Gryff/Proof/gryff/Model/GrN.lean` (etc/copy-part.py; rerun it, do not edit).
/-
The replica count of the model (`notes/gryff-general-plan.md`, step 2): a class `GrN` carrying
`n` (Go's `e.R.N`, `c.numReplicas`) with `2 ≤ n ≤ 3`, as epaxos's `EpN`.

The deployment supplies `n` (`GryffCfg`'s `cfg_nr`: the deployment's number of replicas); every
unit of the proof is over `[GrN]`.
-/
module

public import Perennial.Std.Word

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.model

/-- **The replica count** `n` (Go's `e.R.N`, `c.numReplicas`), for `2 ≤ n ≤ 3`: every quorum
threshold of the code is the same for both (majority 2, `N/2 = 1`, fast quorum `2F = 2`). -/
class GrN where
  n : Nat
  two_le : 2 ≤ n
  le_three : n ≤ 3

/-- `e.R.N`: the number of replicas. -/
abbrev nR [GrN] : Nat := GrN.n

section
variable [GrN]

theorem nR_two_le : 2 ≤ nR := GrN.two_le
theorem nR_le_three : nR ≤ 3 := GrN.le_three
theorem nR_pos : 0 < nR := by have := nR_two_le; omega
theorem nR_cases : nR = 2 ∨ nR = 3 := by have := nR_two_le; have := nR_le_three; omega

instance : NeZero nR := ⟨by have := nR_two_le; omega⟩

/-- Decides a closed statement over `Fin nR` (revert its variables first) by the cases `nR = 2`,
`nR = 3`. -/
macro "nR_decide" : tactic =>
  `(tactic| (rcases nR_cases with h | h <;> rw [h] <;> decide))

/-- The replica ids as numbers, in increasing order (Go's `for q := 0; q < N; q++`). -/
def replicaNats : List Nat := List.range nR

/-- The replica ids as Go `int32`s (`c.allReplicas`). -/
def replicaIds : List w32 := replicaNats.map (BitVec.ofNat 32)

/-- The offsets of the peers after a replica in the cyclic order (`PreferredPeerOrder`'s
`(Id + 1 + i) % N`, `i < N - 1`). -/
def peerOffsets : List Nat := List.range (nR - 1)
end

end Perennial.gryff.model
