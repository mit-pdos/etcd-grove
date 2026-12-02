/-
The laws M2's theorems take of the command type (notes/epaxos-optimized-quorum-plan.md §11.1):
`EpCmd` leaves `conflict` unrelated to the operations `updateAttributes` reads, and with an arbitrary
`conflict` Visibility is false of the model. Go's `state.Conflict` is symmetric and holds only for the
same key with a write among the two, or a SCAN and a PUT (in its range): `updateAttributes` covers the
first by the key's `last`/`lastWrite` entry and the second by `lastPut`/`lastScan`. And `state.NOOP()` is
one command with op `NONE` (`noop_isNone`), which the code's `isNop` tests.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.State

@[expose] public section

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

open EpCmd

/-- The command laws (`state.Conflict` against `updateAttributes`'s reading of the conflicts map):
`conflict d c` with `d` registered and `c` new is covered by the branch `updateAttributes` takes for
`c`. -/
class LawfulEpCmd (C : Type) [EpCmd C] : Prop where
  conflict_symm : ∀ c d : C, conflict c d = conflict d c
  conflict_cover : ∀ c d : C, conflict d c = true →
    (sameKey d c = true ∧ (isGet c = false ∨ isGet d = false)) ∨
    (isScan c = true ∧ isPut d = true) ∨
    (isScan c = false ∧ isPut c = true ∧ isScan d = true)
  /-- `state.NOOP()`'s one command has op `NONE` (so `noop` is a Nop, `isNop`): without it
  `validateFinds` is false (a `y` committed as `noop` is neither scanned nor excluded). -/
  noop_isNone : isNone (noopCmd : C) = true

variable {C : Type} [EpCmd C] [LawfulEpCmd C]

theorem conflictBatch_symm (a b : List C) : conflictBatch a b = conflictBatch b a := by
  unfold conflictBatch
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨c, hc, d, hd, h⟩; exact ⟨d, hd, c, hc, by rw [LawfulEpCmd.conflict_symm]; exact h⟩
  · rintro ⟨d, hd, c, hc, h⟩; exact ⟨c, hc, d, hd, by rw [LawfulEpCmd.conflict_symm]; exact h⟩

/-- `noop` is a Nop (Go's `state.NOOP()` is one command with op `NONE`). -/
theorem isNop_noop [DecidableEq C] : isNop (noop : List C) = true := by
  unfold isNop noop
  exact LawfulEpCmd.noop_isNone

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
