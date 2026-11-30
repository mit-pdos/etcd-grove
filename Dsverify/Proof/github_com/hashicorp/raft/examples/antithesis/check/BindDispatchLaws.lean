/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): pure laws for the proofs of `State.Bind`
and `State.Replied` (names `bdl_`; `State.replied`'s two parts are definitions of their own,
`repliedDone` and `repliedPending`, since #68 H1 P4).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Laws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.SpecVocab
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Ops

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

theorem bdl_ite_bind {α β : Type} {c : Prop} [Decidable c] (a b : EvalM α) (f : α → EvalM β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
  split <;> rfl

theorem bdl_pos_lt {s : State} {n : Str} (h : 0 ≤ s.pos n) : (s.pos n).toNat < s.cfg.server.length := by
  unfold State.pos at h ⊢
  split
  · rename_i k hk; simp only [Int.toNat_natCast]; exact (List.idxOf?_eq_some_iff.mp hk).1
  · rename_i hk; rw [hk] at h; simp at h

theorem bdl_pos_nat {s : State} {n : Str} (h : 0 ≤ s.pos n) : ((s.pos n).toNat : Int) = s.pos n := by
  omega

/-- The counts of a node's `done` within `bigOk` and its length below `2^63` (`Bump`'s premise). -/
theorem bdl_done_ok {s : State} {ev : Event} (h : s.BoundedFor ev) (k : Nat) :
    (∀ it ∈ s.done[k]!, bigOk it.c) ∧ ((s.done[k]!).length : Int) + 1 < 2 ^ 63 := by
  obtain ⟨b, hs, -, hb⟩ := h
  have hd := WOps.getElem!_P (P := fun d : List DoneItem => d.length ≤ b ∧ ∀ it ∈ d, it.m.NumsIn b ∧ numIn b it.c)
    k hs.done ⟨Nat.zero_le _, fun it hit => by cases hit⟩
  have hb' : (b : Int) < numBound := by push_cast at hb; omega
  refine ⟨fun it hit => ?_, ?_⟩
  · have := (hd.2 it hit).2.lt hb'; unfold bigOk; omega
  · have := hd.1; unfold numBound at hb'; omega

end HraftCheck
end EtcdGrove
end Perennial
