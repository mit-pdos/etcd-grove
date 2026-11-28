/-
The list of appends' porcupine model, pure (notes/dsv-hraft.md, "Appends"), as the register's was (craq's
`craqnet/ModelSet.lean`).

* **The store** `regB` (`Kit.lean`): linkv's pending-writes store of the list (`service.Reg`, the elements
  concatenated), on the kit's inputs `HIn` (an append of an 8-byte element, or a read in a way; an append of
  unknown outcome is pending: it may take effect later, once, or never).
* **The Go model's state** `(L, P)` (`ModelStep.lean`) does not determine the set of configurations the
  history reached, so the kit's `Equal` is always false and the state only **brackets** the set
  (`Sim L P S`).
* **The simulation** `sim_step`: from a bracketed set, the model's step on `(i, o)` is defined exactly when
  the Go step (`goStep`) allows it, and the next set is bracketed by the Go step's next state.

STUB (hraft append, A1): the statements below are the interface `ModelDefs.lean`/`KitProof.lean` use.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.ModelStep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

namespace github_com.hashicorp.raft.examples.hraftnet

open EtcdGrove EtcdGrove.linkv

section pure
variable [GooseExts]

/-- `HIn`'s `BEq` is its decidable equality's (the instance linkv's pending lists erase with). -/
@[reducible] instance (priority := high) HIn.beq : BEq HIn := instBEqOfDecidableEq

/-- A configuration of the store. -/
abbrev Cfg := PCfg service.Reg HIn

/-- **The Go state `(L, P)` brackets the model's set `S`.** -/
def Sim (L : List GoString) (P : List PendA) (S : PSet service.Reg HIn) : Prop :=
  sorry -- hraft append: A1

theorem sim_init : Sim [] [] (pInit regB) := by
  sorry -- hraft append: A1

/-- **The simulation**: on a bracketed set, the model allows `(i, o)` exactly when the Go step
does, and its next set is bracketed by the Go step's next state. -/
theorem sim_step {k : Nat} {L : List GoString} {P : List PendA} {S : PSet service.Reg HIn}
    (hS : Sim L P S) (hinv : GoInv k L P) (i : HIn) (o : Ans HOut) :
    ((pSeq regB).step S (i, o)).isSome = (goStep L P i o).isSome ∧
    ∀ L' P' S', goStep L P i o = some (L', P') → (pSeq regB).step S (i, o) = some S' →
      Sim L' P' S' := by
  sorry -- hraft append: A1

end pure

end github_com.hashicorp.raft.examples.hraftnet
end Perennial
