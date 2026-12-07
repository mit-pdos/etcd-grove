/-
The definitions, specs and lemmas of `RecOrder.lean` that its proofs do not need (split out for the import tiers, CLAUDE.md "Import tiers": its importers that are not linking modules import this module, and see no proof).
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.swift.RecReachesDefs
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.Hyps

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256 netShaExts_hasClock

namespace sp

theorem find?_idx {α : Type} (l : List α) (q : α → Bool) (i : Nat) (hi : i < l.length)
    (hq : q l[i] = true) (hpre : ∀ j (hj : j < i), q (l[j]'(by omega)) = false) :
    l.find? q = some l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => simp at hq; simp [List.find?_cons, hq]
    | succ i =>
      have ha := hpre 0 (by omega)
      simp only [List.getElem_cons_zero] at ha
      rw [List.find?_cons, ha]
      exact ih i (by simp at hi; omega) hq (fun j hj => by
        have := hpre (j + 1) (by omega); simpa using this)

/-- `recOrder`'s readiness test of `c` against the placed list `P`. -/
def readyIn (k : Kept) (P : List CmdId) (c : CmdId) : Bool :=
  ((k.get c).map RecEntry.dep).getD [] |>.all (fun d => (k.get d).isNone || d ∈ P)

/-- The step when the first ready unplaced id is `ids[i]`. -/
theorem recOrderStep_readyI (k : Kept) (ids P : List CmdId) (i : Nat) (hi : i < ids.length)
    (hP : ids[i] ∉ P) (hr : readyIn k P ids[i] = true)
    (hpre : ∀ j (hj : j < i), ids[j]'(by omega) ∈ P ∨ readyIn k P (ids[j]'(by omega)) = false) :
    recOrderStep k ids P = P ++ [ids[i]] := by
  have hf : (ids.filter (· ∉ P)).find? (readyIn k P) = some ids[i] := by
    rw [List.find?_filter]
    apply find?_idx ids _ i hi
    · simp [hP]; exact hr
    · intro j hj
      rcases hpre j hj with h | h
      · simp [h]
      · simp [h]
  unfold recOrderStep
  simp only
  have : (List.find? (fun c => (((k.get c).map RecEntry.dep).getD []).all
      (fun d => (k.get d).isNone || decide (d ∈ P))) (ids.filter (· ∉ P))) = some ids[i] := hf
  rw [this]

/-- The step when no unplaced id is ready and the first unplaced one is `ids[i]`. -/
theorem recOrderStep_first (k : Kept) (ids P : List CmdId) (i : Nat) (hi : i < ids.length)
    (hnone : ∀ j (hj : j < ids.length), ids[j] ∈ P ∨ readyIn k P ids[j] = false)
    (hP : ids[i] ∉ P) (hpre : ∀ j (hj : j < i), ids[j]'(by omega) ∈ P) :
    recOrderStep k ids P = P ++ [ids[i]] := by
  have hf : (ids.filter (· ∉ P)).find? (readyIn k P) = none := by
    rw [List.find?_eq_none]
    intro x hx
    rw [List.mem_filter] at hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx.1
    rcases hnone j hj with h | h
    · simp [h] at hx
    · simp [h]
  have hh : (ids.filter (· ∉ P)).head? = some ids[i] := by
    rw [List.head?_filter]
    apply find?_idx ids _ i hi
    · simp [hP]
    · intro j hj; simp [hpre j hj]
  unfold recOrderStep
  simp only
  have : (List.find? (fun c => (((k.get c).map RecEntry.dep).getD []).all
      (fun d => (k.get d).isNone || decide (d ∈ P))) (ids.filter (· ∉ P))) = none := hf
  rw [this, hh]

end sp

/-- After `recOrder`'s search for a ready id: none (`next = -1`, every unplaced id blocked),
or the step's id at `next`. -/
def swift.findOk (k : sp.Kept) (ids : List swift.CommandId) (P : List sp.CmdId) (nx : w64) : Prop :=
  (sint.Z nx = -1 ∧ ∀ j (hj : j < ids.length), toCmdId ids[j] ∈ P ∨
      sp.readyIn k P (toCmdId ids[j]) = false) ∨
  (∃ i0, ∃ h : i0 < ids.length, sint.Z nx = i0 ∧
    sp.recOrderStep k (ids.map toCmdId) P = P ++ [toCmdId ids[i0]])

section proof
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF] [SwiftHyps netDistGF] [SwiftBufioDeps netDistGF] [SwiftNetDeps netDistGF] [SwCfg]
variable [swift.Assumptions]

end proof

end Perennial.github_com.imdea_software.swiftpaxos
