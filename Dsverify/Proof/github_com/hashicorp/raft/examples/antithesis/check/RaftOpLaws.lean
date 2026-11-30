/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): pure lemmas for the proofs of `raft.go`'s
operators and of `state.go` (ops-b's): list searches and folds as the Go's loops compute them.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Tla.Raft

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

/-- The first index satisfying `p` is `n` when `xs[n]` does and none before it does. -/
theorem pos_findIdx {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (n : Nat) (x : α), xs[n]? = some x → (xs.take n).all (fun y => !p y) = true →
      p x = true → xs.findIdx? p = some n
  | [], _, _, h, _, _ => by simp at h
  | y :: ys, 0, x, h, _, hx => by
    simp at h; subst h; simp [List.findIdx?_cons, hx]
  | y :: ys, n + 1, x, h, hall, hx => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hall
    rw [List.findIdx?_cons, hall.1]
    simp only [Bool.false_eq_true, ite_false]
    rw [pos_findIdx p ys n x h hall.2 hx]
    rfl

/-- No index satisfies `p` when no element does. -/
theorem pos_none {α : Type} (p : α → Bool) (xs : List α)
    (h : xs.all (fun y => !p y) = true) : xs.findIdx? p = none := by
  rw [List.findIdx?_eq_none_iff]
  intro y hy
  have := List.all_eq_true.1 h y hy
  simpa using this

end HraftCheck
end EtcdGrove
end Perennial
