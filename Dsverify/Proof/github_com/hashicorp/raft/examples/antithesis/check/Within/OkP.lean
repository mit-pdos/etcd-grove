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
