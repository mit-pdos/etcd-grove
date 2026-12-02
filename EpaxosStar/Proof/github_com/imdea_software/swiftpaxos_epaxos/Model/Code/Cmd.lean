/-
The code's command type for the EPaxos* model (notes/epaxos-optimized-quorum-plan.md §12.4): the
wire's `WCmd` (`state.Command`) with the operations the code applies to it, as `EpCmd WCmd`, and its
laws (`LawfulEpCmd WCmd`), so that the code-level system (`CSys.lean`) is `Sys WCmd`.

* `isGet`/`isPut`/`isScan`/`isNone`: `cmd.Op == GET/PUT/SCAN/NONE` (`state.Operation`, `opGET`, ...);
* `sameKey`: `cmds[i].K` equality (the conflicts map's and `maxSeqPerKey`'s key);
* `conflict`: `state.Conflict` (`state/state.go`) statement by statement: two SCANs never conflict;
  otherwise the key of the non-SCAN must lie in the other's range (`[K, K + count]` for a SCAN, in
  `int64` with Go's wrapping add; `[K, K]` for anything else), and one of the two must be a PUT.
  `binary.LittleEndian.Uint64(V)` reads the first 8 bytes (it panics on a shorter `V`: the Iris spec
  of `Conflict` excludes it, as `rangeKeys`'s S3 does);
* `noopCmd`: `state.NOOP()`'s one command, `{NONE, 0, NIL()}`.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Laws
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Msg

@[expose] public section

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model


/-- `state.Conflict(gamma, delta)`. -/
def wConflict (g d : WCmd) : Bool :=
  if g.op = opSCAN ∧ d.op = opSCAN then false
  else if g.op = opSCAN then
    decide (sint.Z g.key ≤ sint.Z d.key ∧ sint.Z d.key ≤ sint.Z (g.key + leToU64 (g.val.take 8))) &&
      (g.op == opPUT || d.op == opPUT)
  else if d.op = opSCAN then
    decide (sint.Z d.key ≤ sint.Z g.key ∧ sint.Z g.key ≤ sint.Z (d.key + leToU64 (d.val.take 8))) &&
      (g.op == opPUT || d.op == opPUT)
  else
    decide (sint.Z d.key ≤ sint.Z g.key ∧ sint.Z g.key ≤ sint.Z d.key) &&
      (g.op == opPUT || d.op == opPUT)

/-- The command operations of `state.Command`. -/
instance : EpCmd WCmd where
  isGet c := c.op == opGET
  isPut c := c.op == opPUT
  isScan c := c.op == opSCAN
  isNone c := c.op == opNONE
  sameKey c d := c.key == d.key
  conflict := wConflict
  noopCmd := ⟨opNONE, 0, []⟩

theorem opPUT_ne_GET : opPUT ≠ opGET := by decide
theorem opPUT_ne_SCAN : opPUT ≠ opSCAN := by decide

theorem wConflict_symm (c d : WCmd) : wConflict c d = wConflict d c := by
  unfold wConflict
  by_cases hc : c.op = opSCAN <;> by_cases hd : d.op = opSCAN <;>
    simp [hc, hd, Bool.or_comm, and_comm]

theorem wConflict_cover (c d : WCmd) (h : wConflict d c = true) :
    (EpCmd.sameKey d c = true ∧ (EpCmd.isGet c = false ∨ EpCmd.isGet d = false)) ∨
    (EpCmd.isScan c = true ∧ EpCmd.isPut d = true) ∨
    (EpCmd.isScan c = false ∧ EpCmd.isPut c = true ∧ EpCmd.isScan d = true) := by
  simp only [EpCmd.sameKey, EpCmd.isGet, EpCmd.isScan, EpCmd.isPut, beq_iff_eq, beq_eq_false_iff_ne]
  unfold wConflict at h
  by_cases hd : d.op = opSCAN <;> by_cases hc : c.op = opSCAN <;>
    simp only [hc, hd, and_self, ite_true, ite_false, and_false, false_and,
      Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  · -- d a SCAN, c not: the PUT is c
    obtain ⟨-, hp | hp⟩ := h
    · exfalso; exact opPUT_ne_SCAN hp.symm
    · exact Or.inr (Or.inr ⟨hc, hp, hd⟩)
  · -- c a SCAN, d not: the PUT is d
    obtain ⟨-, hp | hp⟩ := h
    · exact Or.inr (Or.inl ⟨hc, hp⟩)
    · exfalso; exact opPUT_ne_SCAN hp.symm
  · -- neither: same key, one a PUT
    obtain ⟨⟨h1, h2⟩, hp⟩ := h
    refine Or.inl ⟨?_, ?_⟩
    · have : sint.Z d.key = sint.Z c.key := by omega
      exact BitVec.eq_of_toInt_eq (by simpa [sint.Z] using this)
    · rcases hp with hp | hp
      · right; rw [hp]; exact opPUT_ne_GET
      · left; rw [hp]; exact opPUT_ne_GET

/-- A client command's range does not wrap (`int64`): a SCAN's last key is not below its first. What
the run's commands meet (`cmdOf` of an input with `k + n < 2^63`), and what makes `state.Conflict`
order a SCAN with a PUT of its own key (`CSys.touches` counts a SCAN's key even when its range is
empty). -/
def scanOk (c : WCmd) : Prop :=
  c.op = opSCAN → sint.Z c.key ≤ sint.Z (c.key + leToU64 (c.val.take 8))

instance : LawfulEpCmd WCmd where
  conflict_symm c d := wConflict_symm c d
  conflict_cover c d h := wConflict_cover c d h
  noop_isNone := rfl

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
