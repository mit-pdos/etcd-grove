/-
Lean-first (no Rocq counterpart). #33 parity B2: the kill fields' steps (`emitStep`, `causeStep`) in
the cases the kill-aware specs' proofs take (dead, recorded, killed now, no fuse burning), and the
`if` on a step's outcome.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessDur

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts]

theorem emitStepR_dead (f : w64) : emitStep true f = (false, true, f) := by unfold emitStep; rfl

theorem emitStepR_rec {f : w64} (h : (emitStep false f).1 = true) : (emitStep false f).2.1 = false := by
  by_cases h1 : uint.Z f > 0 <;> by_cases h2 : f - W64 1 = W64 0 <;> simp_all [emitStep]

theorem emitStepR_kill {f : w64} (h : (emitStep false f).1 = false) : (emitStep false f).2.1 = true := by
  by_cases h1 : uint.Z f > 0 <;> by_cases h2 : f - W64 1 = W64 0 <;> simp_all [emitStep]

theorem emitStepR_zero (f : w64) (h : uint.Z f = 0) : emitStep false f = (true, false, f) := by
  unfold emitStep; simp [h]

theorem causeStepR_none (d : Bool) (f : w64) : causeStep none d f = (true, d, f) := by
  unfold causeStep; rfl

theorem causeStepR_some (e : AntCheck.Event) (d : Bool) (f : w64) : causeStep (some e) d f = emitStep d f := by
  unfold causeStep; rfl

theorem causeStepR_rec {o : Option AntCheck.Event} {f : w64} (h : (causeStep o false f).1 = true) :
    (causeStep o false f).2.1 = false := by
  cases o with
  | none => rw [causeStepR_none]
  | some e => rw [causeStepR_some] at h ⊢; exact emitStepR_rec h

theorem causeStepR_kill {o : Option AntCheck.Event} {f : w64} (h : (causeStep o false f).1 = false) :
    (causeStep o false f).2.1 = true := by
  cases o with
  | none => rw [causeStepR_none] at h; cases h
  | some e => rw [causeStepR_some] at h ⊢; exact emitStepR_kill h

theorem causeStepR_zero (o : Option AntCheck.Event) (f : w64) (h : uint.Z f = 0) :
    causeStep o false f = (true, false, f) := by
  cases o with
  | none => rw [causeStepR_none]
  | some e => rw [causeStepR_some, emitStepR_zero f h]

theorem causeStepR_dead (o : Option AntCheck.Event) (f : w64) :
    (causeStep o true f).2.1 = true ∧ (causeStep o true f).2.2 = f := by
  cases o with
  | none => rw [causeStepR_none]; exact ⟨rfl, rfl⟩
  | some e => rw [causeStepR_some, emitStepR_dead]; exact ⟨rfl, rfl⟩

theorem causeStepR_norec {o : Option AntCheck.Event} {d : Bool} {f : w64} (h : (causeStep o d f).1 = false) :
    (causeStep o d f).2.1 = true := by
  cases d
  · exact causeStepR_kill h
  · exact (causeStepR_dead o f).1

end pure

section ite
variable {GF : BundledGFunctors}

theorem ite_true_entR {P Q : IProp GF} {b : Bool} (h : b = true) : (if b then P else Q) ⊢ P := by
  subst h; exact .rfl

theorem ite_false_entR {P Q : IProp GF} {b : Bool} (h : b = false) : (if b then P else Q) ⊢ Q := by
  subst h; exact .rfl

theorem ite_true_introR {P Q : IProp GF} {b : Bool} (h : b = true) : P ⊢ (if b then P else Q) := by
  subst h; exact .rfl

theorem ite_false_introR {P Q : IProp GF} {b : Bool} (h : b = false) : Q ⊢ (if b then P else Q) := by
  subst h; exact .rfl

end ite

end AntHarness
end EtcdGrove
end Perennial
