/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): pure laws for the proofs of `Notes`
(and `Track`): a `do` block's join point taken apart (`trl_ite_app`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Raft

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

/-- The two branches of an `if` calling one join point `jp`: `jp` of the `if`. -/
theorem trl_ite_app {α β : Type} (jp : α → β) (c : Bool) (a b : α) :
    (if c = true then jp a else jp b) = jp (if c = true then a else b) := by
  cases c <;> rfl

/-- A conjunction `a && b` with `a` a value: `false` stops, `true` evaluates `b`. -/
theorem trl_andM_pure {a : Bool} {b : EvalM Bool} {r : Bool} (h : andM (pure a) b = .ok r) :
    (a = false ∧ r = false) ∨ (a = true ∧ b = .ok r) := by
  cases a
  · left; simp at h; exact ⟨rfl, h⟩
  · right; simp at h; exact ⟨rfl, h⟩

/-- A conjunction `a && b`: `a` evaluated to `x`; `false` stops, `true` evaluates `b`. -/
theorem trl_andM {a b : EvalM Bool} {r : Bool} (h : andM a b = .ok r) :
    ∃ x, a = .ok x ∧ ((x = false ∧ r = false) ∨ (x = true ∧ b = .ok r)) := by
  obtain ⟨x, hx, ht, hf⟩ := andM_ok h
  refine ⟨x, hx, ?_⟩
  cases x
  · left; exact ⟨rfl, hf rfl⟩
  · right; exact ⟨rfl, ht rfl⟩

/-- `do let x ← m; pure (f x)` evaluated. -/
theorem trl_bind_pure {α β : Type} {m : EvalM α} {f : α → β} {r : β}
    (h : (m >>= fun x => pure (f x)) = .ok r) : ∃ x, m = .ok x ∧ r = f x := by
  obtain ⟨x, hx, h⟩ := bind_ok h; cases h; exact ⟨x, hx, rfl⟩

theorem trl_beq_str (a b : Str) : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

theorem trl_bne_str (a b : Str) : (a != b) = !decide (a = b) := by
  by_cases h : a = b <;> simp [h]

theorem trl_bind2_pure {α β γ : Type} {m1 : EvalM α} {m2 : EvalM β} {f : α → β → γ} {r : γ}
    (h : (m1 >>= fun a => m2 >>= fun b => pure (f a b)) = .ok r) :
    ∃ a b, m1 = .ok a ∧ m2 = .ok b ∧ r = f a b := by
  obtain ⟨a, ha, h⟩ := bind_ok h
  obtain ⟨b, hb, h⟩ := bind_ok h
  cases h; exact ⟨a, b, ha, hb, rfl⟩

theorem trl_notM {a : EvalM Bool} {x : Bool} (h : notM a = .ok x) : ∃ y, a = .ok y ∧ x = !y := by
  unfold notM at h
  obtain ⟨y, hy, h⟩ := bind_ok h
  cases h; exact ⟨y, hy, rfl⟩

theorem trl_ite_true {α : Type} {c : Bool} {a b : α} (h : c = true) : (if c = true then a else b) = a := by
  subst h; rfl

theorem trl_ite_false {α : Type} {c : Bool} {a b : α} (h : c = false) : (if c = true then a else b) = b := by
  subst h; rfl

theorem trl_setAdd_len {O : SSet} {i : Nat} (h : O.length ≤ i) (x : Str) : (setAdd O x).length ≤ i + 1 :=
  Nat.le_trans (WOps.setAdd_length O x) (by omega)

theorem trl_setAdd_pre {O : SSet} {i : Nat} (h : O.length ≤ i) (hi : i < 100) :
    (O.length : Int) + 1 < 2 ^ 63 := by
  have : (O.length : Int) ≤ i := by exact_mod_cast h
  omega

theorem trl_beq_int (a b : Int) : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

theorem trl_bind3_pure {α β γ δ : Type} {m1 : EvalM α} {m2 : α → EvalM β} {m3 : EvalM γ}
    {f : β → γ → δ} {r : δ}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 >>= fun c => pure (f b c)) = .ok r) :
    ∃ a b c, m1 = .ok a ∧ m2 a = .ok b ∧ m3 = .ok c ∧ r = f b c := by
  obtain ⟨a, ha, h⟩ := bind_ok h
  obtain ⟨b, hb, h⟩ := bind_ok h
  obtain ⟨c, hc, h⟩ := bind_ok h
  cases h; exact ⟨a, b, c, ha, hb, hc, rfl⟩

theorem trl_bind2_pure' {α β γ : Type} {m1 : EvalM α} {m2 : α → EvalM β} {f : β → γ} {r : γ}
    (h : (m1 >>= fun a => m2 a >>= fun b => pure (f b)) = .ok r) :
    ∃ a b, m1 = .ok a ∧ m2 a = .ok b ∧ r = f b := by
  obtain ⟨a, ha, h⟩ := bind_ok h
  obtain ⟨b, hb, h⟩ := bind_ok h
  cases h; exact ⟨a, b, ha, hb, rfl⟩

end HraftCheck
end EtcdGrove
end Perennial
