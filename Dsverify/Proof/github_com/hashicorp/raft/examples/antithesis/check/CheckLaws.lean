/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): the pure laws of `check.go`'s proofs
(`Checker.Next`, `Checker.End`, `Run`), as etcd's checker's `CheckLaws.lean`: `Checker.next` and
`gcLoop` taken apart, the budget carried through `next` (from `StepWithin`, `GCWithin`), a checker
with a verdict left as it is by the rest of the stream, and `Run`'s budget after `n` reports.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Laws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck
namespace CheckLaws

set_option linter.unusedSimpArgs false

/-- `violated` is empty only where `viol` is. -/
theorem viol_nil_of_violated_nil {s : State} (h : violated s = []) : s.viol = [] := by
  unfold violated at h
  split at h
  · cases h
  · split at h
    · cases h
    · exact h

/-- A checker with a verdict takes no report. -/
theorem next_of_done {c : Checker} (ev : Event) (h : c.done = true) : c.next ev = .ok c := by
  unfold Checker.next; simp [h]

/-- One iteration of `gcLoop`, where it evaluates. -/
theorem gcLoop_ok {k : Nat} {s : State} {r : State × Option Verdict} (h : gcLoop k s = .ok r) :
    ∃ k', k = k' + 1 ∧ ∃ due, s.gcDue = .ok due ∧
      (due = false → r = (s, none)) ∧
      (due = true → ∃ s1, s.gc = .ok s1 ∧
        (violated s1 ≠ [] → r = (s1, some { kind := .violated, k := s1.i - 1, names := violated s1 })) ∧
        (violated s1 = [] → gcLoop k' s1 = .ok r)) := by
  cases k with
  | zero => unfold gcLoop evalError at h; cases h
  | succ k' =>
    refine ⟨k', rfl, ?_⟩
    unfold gcLoop at h
    cases hd : s.gcDue with
    | error e => rw [hd] at h; cases h
    | ok due =>
      refine ⟨due, rfl, ?_, ?_⟩
      · intro hf; subst hf; rw [hd] at h
        simp only [ok_bind, Bool.not_false, ↓reduceIte, pure_ok, Except.ok.injEq] at h
        exact h.symm
      · intro ht; subst ht; rw [hd] at h
        simp only [ok_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hg : s.gc with
        | error e => rw [hg] at h; cases h
        | ok s1 =>
          rw [hg] at h
          simp only [ok_bind] at h
          refine ⟨s1, rfl, ?_, ?_⟩
          · intro hv
            rw [ite_eq_left (by simpa using hv)] at h
            simp only [pure_ok, Except.ok.injEq] at h
            exact h.symm
          · intro hv
            rw [ite_eq_right (by simp [hv])] at h
            exact h

/-- `Checker.next` on a checker without a verdict, where it evaluates. -/
theorem next_ok {c c' : Checker} {ev : Event} (hd : c.done = false) (h : c.next ev = .ok c') :
    ∃ s vo, gcLoop (gcFuel c.state) c.state = .ok (s, vo) ∧
      (∀ v, vo = some v → c' = { state := s, done := true, verdict := v }) ∧
      (vo = none → ∃ o, s.step ev = .ok o ∧
        (o = none → c' = { state := s, done := true, verdict := { kind := .rejected, k := s.i } }) ∧
        (∀ ns xs, o = some (ns, xs) →
          (violated ns ≠ [] →
            c' = { state := ns, done := true, verdict := { kind := .violated, k := s.i, names := violated ns } }) ∧
          (violated ns = [] → c' = { c with state := ns }))) := by
  unfold Checker.next at h
  simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
  cases hg : gcLoop (gcFuel c.state) c.state with
  | error e => rw [hg] at h; cases h
  | ok r =>
    obtain ⟨s, vo⟩ := r
    rw [hg] at h
    simp only [ok_bind] at h
    refine ⟨s, vo, rfl, ?_, ?_⟩
    · intro v hv; subst hv
      simp only [pure_ok, Except.ok.injEq] at h
      exact h.symm
    · intro hv; subst hv
      simp only at h
      cases hs : s.step ev with
      | error e => rw [hs] at h; cases h
      | ok o =>
        rw [hs] at h
        simp only [ok_bind] at h
        refine ⟨o, rfl, ?_, ?_⟩
        · intro ho; subst ho
          simp only [pure_ok, Except.ok.injEq] at h
          exact h.symm
        · intro ns xs hns; subst hns
          refine ⟨fun hv => ?_, fun hv => ?_⟩
          · simp only at h
            rw [ite_eq_left (by simpa using hv)] at h
            simp only [pure_ok, Except.ok.injEq] at h
            exact h.symm
          · simp only at h
            rw [ite_eq_right (by simp [hv])] at h
            simp only [pure_ok, Except.ok.injEq] at h
            rw [hd]; exact h.symm

/-- `gcLoop` keeps the state within budget. -/
theorem gcLoop_within_of (gc_within : GCWithin) :
    ∀ (k : Nat) (s s' : State) (vo : Option Verdict) (b : Nat),
      gcLoop k s = .ok (s', vo) → s.Within b → s'.Within b := by
  intro k
  induction k with
  | zero => intro s s' vo b h; unfold gcLoop evalError at h; cases h
  | succ k ih =>
    intro s s' vo b h hW
    obtain ⟨k', hk, due, -, hf, ht⟩ := gcLoop_ok h
    cases hk
    cases due
    · cases hf rfl; exact hW
    · obtain ⟨s1, hg, hv, hn⟩ := ht rfl
      have hW1 := gc_within s s1 b hW hg
      by_cases h0 : violated s1 = []
      · exact ih s1 s' vo b (hn h0) hW1
      · cases hv h0; exact hW1

/-- **`next` keeps the budget**: a checker within `b` that takes report `ev` without reaching a
verdict is within `b + ev.weight`. -/
theorem next_within_of (step_within : StepWithin) (gc_within : GCWithin)
    {c c' : Checker} {ev : Event} {b : Nat} (hd : c.done = false) (hW : c.state.Within b)
    (hNO : ev.NumsOk) (hb : ((b + ev.weight : Nat) : Int) < numBound)
    (h : c.next ev = .ok c') (hd' : c'.done = false) : c'.state.Within (b + ev.weight) := by
  obtain ⟨s, vo, hg, hsome, hnone⟩ := next_ok hd h
  have hWs := gcLoop_within_of gc_within _ _ _ _ _ hg hW
  cases vo with
  | some v => rw [hsome v rfl] at hd'; cases hd'
  | none =>
    obtain ⟨o, hs, hno, hso⟩ := hnone rfl
    cases o with
    | none => rw [hno rfl] at hd'; cases hd'
    | some p =>
      obtain ⟨ns, xs⟩ := p
      obtain ⟨hv1, hv0⟩ := hso ns xs rfl
      by_cases h0 : violated ns = []
      · rw [hv0 h0]
        exact step_within s ev b ns xs hWs hNO hb hs (viol_nil_of_violated_nil h0)
      · rw [hv1 h0] at hd'; cases hd'

/-- The weight of the first `n + 1` reports. -/
theorem take_weight_succ (evs : List Event) (n : Nat) (h : n < evs.length) :
    ((evs.take (n + 1)).map Event.weight).sum = ((evs.take n).map Event.weight).sum + evs[n].weight := by
  simp only [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- The weight of the first `n` reports is at most the stream's. -/
theorem take_weight_le (evs : List Event) (n : Nat) :
    ((evs.take n).map Event.weight).sum ≤ (evs.map Event.weight).sum := by
  conv => rhs; rw [← List.take_append_drop n evs]
  simp only [List.map_append, List.sum_append]; omega

/-- `Run`'s budget after `n` reports: below `numBound`. -/
theorem run_budget_lt (evs : List Event) (n : Nat) (hsb : Stream.Bounded evs) :
    ((1 + ((evs.take n).map Event.weight).sum : Nat) : Int) < numBound := by
  have h1 := take_weight_le evs n
  have h2 := hsb.1
  have : ((1 + ((evs.take n).map Event.weight).sum : Nat) : Int) ≤
      ((1 + (evs.map Event.weight).sum : Nat) : Int) := by omega
  omega

/-- The room for report `n` within `Run`'s budget. -/
theorem run_room (evs : List Event) (n : Nat) (h : n < evs.length) (hsb : Stream.Bounded evs) :
    ((1 + ((evs.take n).map Event.weight).sum + evs[n].weight : Nat) : Int) < numBound := by
  have := run_budget_lt evs (n + 1) hsb
  rw [take_weight_succ evs n h] at this
  push_cast at this ⊢; omega

/-- `Run`'s invariant gives `Next`'s premise. -/
theorem run_boundedFor {evs : List Event} {n : Nat} {s : State} (h : n < evs.length)
    (hsb : Stream.Bounded evs) (hW : s.Within (1 + ((evs.take n).map Event.weight).sum)) :
    s.BoundedFor evs[n] :=
  ⟨_, hW, hsb.2 _ (List.getElem_mem h), by have := run_room evs n h hsb; push_cast at this ⊢; omega⟩

/-- A checker within `Run`'s budget after `n` reports is bounded (`End`'s premise). -/
theorem run_bounded {evs : List Event} {n : Nat} {s : State} (hsb : Stream.Bounded evs)
    (hW : s.Within (1 + ((evs.take n).map Event.weight).sum)) : s.Bounded :=
  ⟨_, run_budget_lt evs n hsb, hW⟩

/-- `Run`'s invariant after report `n`. -/
theorem run_step_of (step_within : StepWithin) (gc_within : GCWithin)
    {evs : List Event} {n : Nat} {ck ck' : Checker} (h : n < evs.length) (hsb : Stream.Bounded evs)
    (hd : ck.done = false) (hW : ck.state.Within (1 + ((evs.take n).map Event.weight).sum))
    (hn : ck.next evs[n] = .ok ck') (hd' : ck'.done = false) :
    ck'.state.Within (1 + ((evs.take (n + 1)).map Event.weight).sum) := by
  have hroom := run_room evs n h hsb
  have := next_within_of step_within gc_within hd hW (hsb.2 _ (List.getElem_mem h))
    (by push_cast at hroom ⊢; omega) hn hd'
  rw [take_weight_succ evs n h]
  rwa [Nat.add_assoc] at this

/-- `nextAll` on a report: `next`, then (no verdict) the rest. -/
theorem nextAll_cons {c c' : Checker} {ev : Event} {evs : List Event} (h : c.nextAll (ev :: evs) = .ok c') :
    ∃ c1, c.next ev = .ok c1 ∧ (c1.done = true → c' = c1) ∧ (c1.done = false → c1.nextAll evs = .ok c') := by
  unfold Checker.nextAll at h
  obtain ⟨c1, h1, h⟩ := bind_ok h
  refine ⟨c1, h1, fun hd => ?_, fun hd => ?_⟩
  · simp only [hd, ↓reduceIte, pure_ok, Except.ok.injEq] at h; exact h.symm
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; exact h

end CheckLaws
end HraftCheck
end EtcdGrove
end Perennial
