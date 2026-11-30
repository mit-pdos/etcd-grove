/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): the GC part's shared laws (the proofs of `GC`, `Garbage`, ...).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Raft

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

theorem gcl_strsNil : ⊢ strsRO (GF := GF) slice.nil [] := by
  iunfold strsRO; iapply ownSlice_nil

theorem gcl_factsNil : ⊢ factsRO (GF := GF) slice.nil [] := by
  iunfold factsRO; iexists []; isplit
  · iapply ownSlice_nil
  iapply BigSepL2.bigSepL2_nil.2; iempintro

theorem gcl_intsNil : ⊢ intsRO (GF := GF) slice.nil [] := by
  iunfold intsRO; iexists []; isplit
  · iapply ownSlice_nil
  ipureintro; rfl

theorem gcl_intsHas_mem (ws : List w64) (w : w64) :
    intsHas (ws.map sint.Z) (sint.Z w) = decide (w ∈ ws) := by
  have hinj : ∀ a b : w64, sint.Z a = sint.Z b → a = b := fun a b h => BitVec.toInt_inj.mp h
  unfold intsHas
  by_cases h : w ∈ ws
  · rw [decide_eq_true h, List.any_eq_true]; exact ⟨sint.Z w, List.mem_map.2 ⟨w, h, rfl⟩, by simp⟩
  · rw [decide_eq_false h, Bool.eq_false_iff, ne_eq, List.any_eq_true]
    rintro ⟨z, hz, hzw⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    exact h (hinj _ _ (by simpa using hzw) ▸ hy)

theorem gcl_staleLed_eq (s : State) :
    s.staleLed = (s.ledLog.filter (fun p => s.over p.1)).map Prod.fst := by
  unfold State.staleLed
  induction s.ledLog with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    by_cases h : s.over q.1 <;> simp [h, ih]

theorem gcl_any_take_succ {α : Type} [Inhabited α] (l : List α) (f : α → Bool) (n : Nat) (h : n < l.length) :
    (l.take (n + 1)).any f = ((l.take n).any f || f l[n]!) := by
  have e1 : l[n]! = l[n] := by rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  rw [e1, List.take_succ_eq_append_getElem h, List.any_append]
  simp

theorem gcl_all_take_succ {α : Type} [Inhabited α] (l : List α) (f : α → Bool) (n : Nat) (h : n < l.length) :
    (l.take (n + 1)).all f = ((l.take n).all f && f l[n]!) := by
  have e1 : l[n]! = l[n] := by rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  rw [e1, List.take_succ_eq_append_getElem h, List.all_append]
  simp

theorem gcl_sint_eq_iff (a b : w64) : a = b ↔ sint.Z a = sint.Z b :=
  ⟨fun h => h ▸ rfl, fun h => BitVec.toInt_inj.mp h⟩

theorem getElem!_mem' {α : Type} [Inhabited α] {l : List α} {n : Nat} (h : n < l.length) : l[n]! ∈ l := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

/-- One step of `filterM`'s loop. -/
def gcl_fstep {α : Type} (f : α → EvalM Bool) (out : List α) (x : α) : EvalM (List α) :=
  do if (← f x) then pure (out ++ [x]) else pure out

theorem gcl_filterM_eq {α : Type} (xs : List α) (f : α → EvalM Bool) :
    filterM xs f = xs.foldlM (gcl_fstep f) [] := rfl

theorem gcl_fold_step {α : Type} {xs : List α} {f : α → EvalM Bool} {k : Nat} {acc r : List α}
    (hk : k < xs.length) (H : (xs.drop k).foldlM (gcl_fstep f) acc = .ok r) :
    ∃ c, f xs[k] = .ok c ∧ (xs.drop (k + 1)).foldlM (gcl_fstep f) (if c then acc ++ [xs[k]] else acc) = .ok r := by
  rw [List.drop_eq_getElem_cons hk, List.foldlM_cons] at H
  obtain ⟨o, ho, H⟩ := bind_ok H
  unfold gcl_fstep at ho
  obtain ⟨c, hc, ho⟩ := bind_ok ho
  refine ⟨c, hc, ?_⟩
  cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true, pure_ok, Except.ok.injEq] at ho <;> subst ho <;> simpa using H

theorem gcl_fold_end {α : Type} {xs : List α} {g : List α → α → EvalM (List α)} {acc r : List α}
    (H : (xs.drop xs.length).foldlM g acc = .ok r) : acc = r := by
  rw [List.drop_length] at H; simpa using H

/-- A state within budget: one more than a term is an `int` (`CurrentTerm[k]+1`). -/
theorem gcl_ct_lt {s : State} (h : s.Bounded) (k : Nat) : s.currentTerm[k]! < 2 ^ 63 - 1 ∧ -2 ^ 63 ≤ s.currentTerm[k]! := by
  obtain ⟨b, hb, hs⟩ := h
  have := (WOps.ct_in hs k).lt hb
  omega

theorem gcl_doneRO_len (sl : GoSlice) (dss : List (List DoneItem)) :
    doneRO (GF := GF) sl dss ⊢ ⌜sint.Z sl.len = dss.length⌝ := by
  iintro #H
  iunfold doneRO at H
  icases H with ⟨%gs, #Hgs, #Hb⟩
  iapply sliceRO_len (fun g d => doneItemsRO (GF := GF) g d) sl gs dss
  iframe Hgs Hb

theorem gcl_set_fill {α : Type} (Ds : List α) (z d : α) (m : Nat) (hm : 1 ≤ m) :
    (Ds ++ List.replicate m z).set Ds.length d = (Ds ++ [d]) ++ List.replicate (m - 1) z := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [List.set_append_right _ _ (by simp)]
  simp [List.replicate_succ]

end proof

end HraftCheck
end EtcdGrove
end Perennial
