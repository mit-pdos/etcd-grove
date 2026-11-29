/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): `OkP m P`, "every value `m` evaluates to
satisfies `P`", and its rules, to take an action's `do` block apart from the goal (`okp_step`), for
the budget laws (pure, namespace `WOps`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Helpers

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck
namespace WOps

/-- Every value `m` evaluates to satisfies `P` (nothing for an error). -/
def OkP {α : Type} (m : EvalM α) (P : α → Prop) : Prop := ∀ x, m = .ok x → P x

theorem OkP.bind {α β : Type} {m : EvalM α} {f : α → EvalM β} {P : β → Prop}
    (h : ∀ x, m = .ok x → OkP (f x) P) : OkP (m >>= f) P := by
  intro r hr
  obtain ⟨x, hx, hr⟩ := bind_ok hr
  exact h x hx r hr

theorem OkP.pure {α : Type} {x : α} {P : α → Prop} (h : P x) : OkP (Pure.pure x : EvalM α) P := by
  intro r hr; cases hr; exact h

theorem OkP.ok {α : Type} {x : α} {P : α → Prop} (h : P x) : OkP (Except.ok x : EvalM α) P := by
  intro r hr; cases hr; exact h

theorem OkP.evalError {α : Type} {w : String} {P : α → Prop} : OkP (evalError w : EvalM α) P := by
  intro r hr; exact absurd hr (evalError_ne_ok _ _)

theorem OkP.nondet {α : Type} {w : String} {P : α → Prop} : OkP (nondet w : EvalM α) P := by
  intro r hr; exact absurd hr (nondet_ne_ok _ _)

theorem OkP.error {α : Type} {e : String} {P : α → Prop} : OkP (Except.error e : EvalM α) P := by
  intro r hr; cases hr

theorem OkP.map {α β : Type} {m : EvalM α} {f : α → β} {P : β → Prop}
    (h : ∀ x, m = .ok x → P (f x)) : OkP (f <$> m) P := by
  intro r hr
  cases hm : m with
  | error e => rw [hm] at hr; cases hr
  | ok x => rw [hm] at hr; cases hr; exact h x hm

theorem OkP.of {α : Type} {m : EvalM α} {P : α → Prop} {x : α} (h : OkP m P) (hm : m = .ok x) : P x :=
  h x hm

theorem OkP.bind_P {α β : Type} {m : EvalM α} {f : α → EvalM β} {Q : α → Prop} {P : β → Prop}
    (hm : OkP m Q) (hf : ∀ x, Q x → OkP (f x) P) : OkP (m >>= f) P :=
  OkP.bind (fun x hx => hf x (hm x hx))

theorem OkP.weaken {α : Type} {m : EvalM α} {P Q : α → Prop} (h : OkP m P) (hPQ : ∀ x, P x → Q x) :
    OkP m Q := fun x hx => hPQ x (h x hx)

/-- The successors an action evaluates to are within budget `B`. -/
abbrev SuccIn (B : Nat) (o : Option State) : Prop := ∀ s', o = some s' → s'.Within B

theorem SuccIn.mono {B B' : Nat} (hB : B ≤ B') {o : Option State} (h : SuccIn B o) : SuccIn B' o :=
  fun s' hs' => (h s' hs').mono hB

theorem SuccIn.none (B : Nat) : SuccIn B none := fun _ h => by cases h

theorem SuccIn.some {B : Nat} {s : State} (h : s.Within B) : SuccIn B (some s) := fun _ h' => by
  cases h'; exact h

/-! ## A report's accessors evaluated: the field -/

theorem Event.e__eq {ev : Event} {x : Str} (h : ev.e_ = .ok x) : x = ev.e := (need_pure_ok h).2
theorem Event.node__eq {ev : Event} {x : Str} (h : ev.node_ = .ok x) : x = ev.node := (need_pure_ok h).2
theorem Event.term__eq {ev : Event} {x : Int} (h : ev.term_ = .ok x) : x = ev.term := (need_pure_ok h).2
theorem Event.voteTerm__eq {ev : Event} {x : Int} (h : ev.voteTerm_ = .ok x) : x = ev.voteTerm := (need_pure_ok h).2
theorem Event.voteFor__eq {ev : Event} {x : Str} (h : ev.voteFor_ = .ok x) : x = ev.voteFor := (need_pure_ok h).2
theorem Event.lastIndex__eq {ev : Event} {x : Int} (h : ev.lastIndex_ = .ok x) : x = ev.lastIndex := (need_pure_ok h).2
theorem Event.lastTerm__eq {ev : Event} {x : Int} (h : ev.lastTerm_ = .ok x) : x = ev.lastTerm := (need_pure_ok h).2
theorem Event.snapIndex__eq {ev : Event} {x : Int} (h : ev.snapIndex_ = .ok x) : x = ev.snapIndex := (need_pure_ok h).2
theorem Event.snapTerm__eq {ev : Event} {x : Int} (h : ev.snapTerm_ = .ok x) : x = ev.snapTerm := (need_pure_ok h).2
theorem Event.firstIndex__eq {ev : Event} {x : Int} (h : ev.firstIndex_ = .ok x) : x = ev.firstIndex := (need_pure_ok h).2
theorem Event.key__eq {ev : Event} {x : Str} (h : ev.key_ = .ok x) : x = ev.key := (need_pure_ok h).2
theorem Event.value__eq {ev : Event} {x : Scalar} (h : ev.value_ = .ok x) : x = ev.value := (need_pure_ok h).2
theorem Event.first__eq {ev : Event} {x : Int} (h : ev.first_ = .ok x) : x = ev.first := (need_pure_ok h).2
theorem Event.entries__eq {ev : Event} {x : List Entry} (h : ev.entries_ = .ok x) : x = ev.entries := (need_pure_ok h).2
theorem Event.to__eq {ev : Event} {x : Int} (h : ev.to_ = .ok x) : x = ev.to := (need_pure_ok h).2
theorem Event.role__eq {ev : Event} {x : Str} (h : ev.role_ = .ok x) : x = ev.role := (need_pure_ok h).2
theorem Event.kind__eq {ev : Event} {x : Str} (h : ev.kind_ = .ok x) : x = ev.kind := (need_pure_ok h).2
theorem Event.peer__eq {ev : Event} {x : Str} (h : ev.peer_ = .ok x) : x = ev.peer := (need_pure_ok h).2
theorem Event.src__eq {ev : Event} {x : Str} (h : ev.src_ = .ok x) : x = ev.src := (need_pure_ok h).2
theorem Event.req__eq {ev : Event} {x : Req} (h : ev.req_ = .ok x) : x = ev.req := (need_pure_ok h).2
theorem Event.resp__eq {ev : Event} {x : Resp} (h : ev.resp_ = .ok x) : x = ev.resp := (need_pure_ok h).2
theorem Event.commit__eq {ev : Event} {x : Int} (h : ev.commit_ = .ok x) : x = ev.commit := (need_pure_ok h).2
theorem Event.index__eq {ev : Event} {x : Int} (h : ev.index_ = .ok x) : x = ev.index := (need_pure_ok h).2
theorem Event.entry__eq {ev : Event} {x : Entry} (h : ev.entry_ = .ok x) : x = ev.entry := (need_pure_ok h).2
theorem Event.from__eq {ev : Event} {x : Int} (h : ev.from_ = .ok x) : x = ev.frm := (need_pure_ok h).2
theorem Req.term__eq {r : Req} {x : Int} (h : r.term_ = .ok x) : x = r.term := (need_pure_ok h).2
theorem Req.lastLogIndex__eq {r : Req} {x : Int} (h : r.lastLogIndex_ = .ok x) : x = r.lastLogIndex := (need_pure_ok h).2
theorem Req.lastLogTerm__eq {r : Req} {x : Int} (h : r.lastLogTerm_ = .ok x) : x = r.lastLogTerm := (need_pure_ok h).2
theorem Req.prevLogIndex__eq {r : Req} {x : Int} (h : r.prevLogIndex_ = .ok x) : x = r.prevLogIndex := (need_pure_ok h).2
theorem Req.prevLogTerm__eq {r : Req} {x : Int} (h : r.prevLogTerm_ = .ok x) : x = r.prevLogTerm := (need_pure_ok h).2
theorem Req.entries__eq {r : Req} {x : List Entry} (h : r.entries_ = .ok x) : x = r.entries := (need_pure_ok h).2
theorem Req.commit__eq {r : Req} {x : Int} (h : r.commit_ = .ok x) : x = r.commit := (need_pure_ok h).2
theorem Req.index__eq {r : Req} {x : Int} (h : r.index_ = .ok x) : x = r.index := (need_pure_ok h).2
theorem Req.lastTerm__eq {r : Req} {x : Int} (h : r.lastTerm_ = .ok x) : x = r.lastTerm := (need_pure_ok h).2
theorem Resp.granted__eq {r : Resp} {x : Bool} (h : r.granted_ = .ok x) : x = r.granted := (need_pure_ok h).2
theorem Resp.success__eq {r : Resp} {x : Bool} (h : r.success_ = .ok x) : x = r.success := (need_pure_ok h).2
theorem Resp.term__eq {r : Resp} {x : Int} (h : r.term_ = .ok x) : x = r.term := (need_pure_ok h).2
theorem Scalar.int__eq {v : Scalar} {x : Int} (h : v.int_ = .ok x) : x = v.int := by
  unfold Scalar.int_ at h; split at h
  · exact absurd h (evalError_ne_ok _ _)
  · cases h; rfl

/-- One step of taking a `do` block apart from the goal `OkP m P`. -/
macro "okp_step" : tactic => `(tactic| first
  | (with_reducible_and_instances apply OkP.pure)
  | (with_reducible_and_instances apply OkP.ok)
  | (with_reducible_and_instances exact OkP.evalError)
  | (with_reducible_and_instances exact OkP.nondet)
  | (with_reducible_and_instances exact OkP.error)
  | (with_reducible_and_instances apply OkP.bind; intro _ _)
  | (with_reducible_and_instances apply OkP.map; intro _ _)
  | split
  | (dsimp only))

/-- Takes a `do` block apart as far as it goes: the goals left are the `P x` of its results. -/
macro "okp" : tactic => `(tactic| repeat' okp_step)

end WOps
end HraftCheck
end EtcdGrove
end Perennial
