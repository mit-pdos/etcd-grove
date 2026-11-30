/-
Lean-first (no Rocq counterpart). #68 H1 (2026-11-29): `State.Within`'s parts by name (its
29 conjuncts, in `Rep.lean`'s order), for the budget laws and the actions' arithmetic, as etcd's
checker's `Within/Parts.lean`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Rep

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

namespace State.Within
variable {b : Nat} {s : State}

theorem cfg (h : s.Within b) : Config.Bounded s.cfg := h.1
theorem i_pos (h : s.Within b) : 1 ≤ s.i := h.2.1
theorem i_le (h : s.Within b) : s.i ≤ b := h.2.2.1
theorem currentTerm (h : s.Within b) : ∀ x ∈ s.currentTerm, numIn b x := h.2.2.2.1
theorem voteTerm (h : s.Within b) : ∀ x ∈ s.voteTerm, numIn b x := h.2.2.2.2.1
theorem base (h : s.Within b) : ∀ x ∈ s.base, numIn b x := h.2.2.2.2.2.1
theorem commitIndex (h : s.Within b) : ∀ x ∈ s.commitIndex, numIn b x := h.2.2.2.2.2.2.1
theorem lastApplied (h : s.Within b) : ∀ x ∈ s.lastApplied, numIn b x := h.2.2.2.2.2.2.2.1
theorem confirmed (h : s.Within b) : ∀ c ∈ s.confirmed, numIn b c.term ∧ numIn b c.index := h.2.2.2.2.2.2.2.2.1
theorem log (h : s.Within b) : ∀ l ∈ s.log, logWithin b l := h.2.2.2.2.2.2.2.2.2.1
theorem snap (h : s.Within b) : ∀ l ∈ s.snap, logWithin b l := h.2.2.2.2.2.2.2.2.2.2.1
theorem msgs_len (h : s.Within b) : s.msgs.length ≤ 2 * b := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem msgs (h : s.Within b) : ∀ f ∈ s.msgs, f.Within b := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem votes_len (h : s.Within b) : s.votes.length ≤ b := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem votes (h : s.Within b) : ∀ v ∈ s.votes, numIn b v.term := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem leaders_len (h : s.Within b) : s.leaders.length ≤ b := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem leaders (h : s.Within b) : ∀ l ∈ s.leaders, numIn b l.term := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ledLog_len (h : s.Within b) : s.ledLog.length ≤ b := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ledLog (h : s.Within b) : ∀ p ∈ s.ledLog, numIn b p.1 ∧ logWithin b p.2 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ready_len (h : s.Within b) : s.ready.length ≤ b := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem undo (h : s.Within b) : ∀ o ∈ s.undo, ∀ u, o = some u → u.Within b := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem done (h : s.Within b) : ∀ d ∈ s.done, d.length ≤ b ∧ ∀ it ∈ d, it.m.NumsIn b ∧ numIn b it.c := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pending (h : s.Within b) : ∀ o ∈ s.pending, ∀ f, o = some f → f.NumsIn b := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem chain (h : s.Within b) : logWithin b s.chain := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem termLen (h : s.Within b) : termIntsWithin b s.termLen := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem srvLen (h : s.Within b) : ∀ x ∈ s.srvLen, numIn b x := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem viol (h : s.Within b) : s.viol.length ≤ b := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem tn (h : s.Within b) : s.tn.length ≤ b := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem junk (h : s.Within b) : ∀ x ∈ s.junk, numIn b x := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- `s.Within b` from its 29 parts. -/
theorem intro (h0 : Config.Bounded s.cfg) (h1 : 1 ≤ s.i) (h2 : s.i ≤ b) (h3 : ∀ x ∈ s.currentTerm, numIn b x) (h4 : ∀ x ∈ s.voteTerm, numIn b x) (h5 : ∀ x ∈ s.base, numIn b x) (h6 : ∀ x ∈ s.commitIndex, numIn b x) (h7 : ∀ x ∈ s.lastApplied, numIn b x) (h8 : ∀ c ∈ s.confirmed, numIn b c.term ∧ numIn b c.index) (h9 : ∀ l ∈ s.log, logWithin b l) (h10 : ∀ l ∈ s.snap, logWithin b l) (h11 : s.msgs.length ≤ 2 * b) (h12 : ∀ f ∈ s.msgs, f.Within b) (h13 : s.votes.length ≤ b) (h14 : ∀ v ∈ s.votes, numIn b v.term) (h15 : s.leaders.length ≤ b) (h16 : ∀ l ∈ s.leaders, numIn b l.term) (h17 : s.ledLog.length ≤ b) (h18 : ∀ p ∈ s.ledLog, numIn b p.1 ∧ logWithin b p.2) (h19 : s.ready.length ≤ b) (h20 : ∀ o ∈ s.undo, ∀ u, o = some u → u.Within b) (h21 : ∀ d ∈ s.done, d.length ≤ b ∧ ∀ it ∈ d, it.m.NumsIn b ∧ numIn b it.c) (h22 : ∀ o ∈ s.pending, ∀ f, o = some f → f.NumsIn b) (h23 : logWithin b s.chain) (h24 : termIntsWithin b s.termLen) (h25 : ∀ x ∈ s.srvLen, numIn b x) (h26 : s.viol.length ≤ b) (h27 : s.tn.length ≤ b) (h28 : ∀ x ∈ s.junk, numIn b x) : s.Within b :=
  ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩

end State.Within

/-- A list's element, by membership (`l[n]!` of an in-bounds `n`). -/
theorem getElem!_mem {α : Type} [Inhabited α] {l : List α} {n : Nat} (h : n < l.length) : l[n]! ∈ l := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

/-- Every element of `l.set n x` is `x` or one of `l`'s. -/
theorem mem_set_or {α : Type} {l : List α} {n : Nat} {x y : α} (h : y ∈ l.set n x) : y = x ∨ y ∈ l := by
  induction l generalizing n with
  | nil => simp at h
  | cons a t ih =>
    cases n with
    | zero => simp at h; rcases h with h | h; exact .inl h; exact .inr (List.mem_cons_of_mem _ h)
    | succ m =>
      simp at h; rcases h with h | h
      · exact .inr (h ▸ List.mem_cons_self)
      · rcases ih h with h' | h'; exact .inl h'; exact .inr (List.mem_cons_of_mem _ h')

end HraftCheck
end EtcdGrove
end Perennial
