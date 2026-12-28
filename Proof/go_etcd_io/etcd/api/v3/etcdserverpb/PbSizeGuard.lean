/-
**A size-cache witness guarded by its level's size** (`guardF`): shared by `TxnRequest`'s and `TxnResponse`'s witnesses
(`PbTxnRequestOwn.lean`, `PbTxnResponseOwn.lean`).
-/
module

public import Proof.go_etcd_io.raft.v3.InvPbCore

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- **`P`, if a level's size `n` fits an `int`** (persistent): what `PbModelSize` leaves of a level's cache. A larger
level's cache holds the wrapped sum, of which nothing is said; its sub-messages are still each said to be fresh. -/
def guardF (n : Nat) (P : IProp GF) : IProp GF := iprop(□ (⌜n < 2 ^ 63⌝ -∗ P))

instance guardF_persistent (n : Nat) (P : IProp GF) : Persistent (guardF n P) := by
  unfold guardF; infer_instance

theorem guardF_intro (n : Nat) (P : IProp GF) [Persistent P] : (⌜n < 2 ^ 63⌝ -∗ P) ⊢ guardF n P := by
  unfold guardF
  by_cases h : n < 2 ^ 63
  · iintro H
    ihave #HP := H $$ %h
    imodintro
    iintro -
    iexact HP
  · iintro -
    imodintro
    iintro %h'
    exact absurd h' h

theorem guardF_elim (n : Nat) (P : IProp GF) (h : n < 2 ^ 63) : guardF n P ⊢ P := by
  unfold guardF
  iintro #H
  iapply H
  ipureintro; exact h

theorem guardFr {fr : Bool} (h : fr = true) {n : Nat} (hn : n < 2 ^ 63) : (fr && decide (n < 2 ^ 63)) = true := by
  simp [h, hn]

/-- A guarded witness, as the size call of the level takes it. -/
theorem guardF_ite (fr : Bool) (n : Nat) (P : IProp GF) :
    (if fr then guardF n P else True) ⊢ (if (fr && decide (n < 2 ^ 63)) then P else True) := by
  by_cases h : n < 2 ^ 63
  · cases fr
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact .rfl
    · simp only [h, _root_.decide_true, Bool.and_self, ↓reduceIte]; exact guardF_elim n P h
  · simp only [h, _root_.decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    iintro -; itrivial

end defs

end EtcdPb

end EtcdGrove
end Perennial
