/-
Lean-first (no Rocq counterpart). #68 H1 (2026-11-29): the budget's generic laws, as etcd's
checker's `Within/Laws.lean`: every part of `State.Within` is monotone in the budget
(`State.Within.mono`: a state within a budget is within any larger one), a report within budget
leaves its state bounded (`State.BoundedFor.bounded`), and a list updated at one position stays
within budget (`forall_mem_set`). Pure, outside any section of Goose instances.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Parts

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

/-! ## The budget is monotone -/

theorem numIn.mono {b b' : Nat} (hb : b ≤ b') {x : Int} (h : numIn b x) : numIn b' x := by
  unfold numIn at h ⊢; have : (b : Int) ≤ b' := by exact_mod_cast hb
  omega

theorem logWithin.mono {b b' : Nat} (hb : b ≤ b') {l : List Entry}
    (h : logWithin b l) : logWithin b' l :=
  ⟨Nat.le_trans h.1 hb, fun e he => (h.2 e he).mono hb⟩

theorem Fact.NumsIn.mono {b b' : Nat} (hb : b ≤ b') {f : Fact} (h : f.NumsIn b) : f.NumsIn b' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1.mono hb, h2.mono hb, h3.mono hb, h4.mono hb, h5.mono hb, h6.mono hb, h7.mono hb, h8.mono hb⟩

theorem Fact.Within.mono {b b' : Nat} (hb : b ≤ b') {f : Fact} (h : f.Within b) : f.Within b' :=
  ⟨h.1.mono hb, by have := h.2; have : (b : Int) ≤ b' := by exact_mod_cast hb
                   omega⟩

theorem termIntsWithin.mono {b b' : Nat} (hb : b ≤ b') {f : TermFn Int}
    (h : termIntsWithin b f) : termIntsWithin b' f :=
  ⟨Nat.le_trans h.1 hb, fun p hp => ⟨(h.2 p hp).1.mono hb, (h.2 p hp).2.mono hb⟩⟩

theorem Undo.Within.mono {b b' : Nat} (hb : b ≤ b') {u : Undo} (h : u.Within b) : u.Within b' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have hb' : (b : Int) ≤ b' := by exact_mod_cast hb
  exact ⟨h1.mono hb, h2.mono hb, h3.mono hb, h4.mono hb, h5.mono hb, h6.mono hb, h7.mono hb,
    h8.mono hb, Nat.le_trans h9 hb, by omega, fun f hf => (h11 f hf).mono hb, by omega,
    fun v hv => (h13 v hv).mono hb⟩

/-- **A state within a budget is within any larger one** (an action's successor, within
`b + ev.weight`, passed on; `Run`'s invariant). -/
theorem State.Within.mono {b b' : Nat} (hb : b ≤ b') {s : State} (h : s.Within b) : s.Within b' := by
  have hb' : (b : Int) ≤ b' := by exact_mod_cast hb
  have hi := h.i_le
  exact State.Within.intro h.cfg h.i_pos (by omega)
    (fun x hx => (h.currentTerm x hx).mono hb) (fun x hx => (h.voteTerm x hx).mono hb)
    (fun x hx => (h.base x hx).mono hb) (fun x hx => (h.commitIndex x hx).mono hb)
    (fun x hx => (h.lastApplied x hx).mono hb)
    (fun c hc => ⟨(h.confirmed c hc).1.mono hb, (h.confirmed c hc).2.mono hb⟩)
    (fun l hl => (h.log l hl).mono hb) (fun l hl => (h.snap l hl).mono hb)
    (by have := h.msgs_len; omega) (fun f hf => (h.msgs f hf).mono hb)
    (by have := h.votes_len; omega) (fun v hv => (h.votes v hv).mono hb)
    (by have := h.leaders_len; omega) (fun l hl => (h.leaders l hl).mono hb)
    (by have := h.ledLog_len; omega)
    (fun p hp => ⟨(h.ledLog p hp).1.mono hb, (h.ledLog p hp).2.mono hb⟩)
    (by have := h.ready_len; omega)
    (fun o ho u hu => (h.undo o ho u hu).mono hb)
    (fun d hd => ⟨by have := (h.done d hd).1; omega,
      fun it hit => ⟨((h.done d hd).2 it hit).1.mono hb, ((h.done d hd).2 it hit).2.mono hb⟩⟩)
    (fun o ho f hf => (h.pending o ho f hf).mono hb)
    (h.chain.mono hb) (h.termLen.mono hb) (fun x hx => (h.srvLen x hx).mono hb)
    (by have := h.viol; omega) (by have := h.tn; omega) (fun x hx => (h.junk x hx).mono hb)

/-- A state and a report within budget: the state is bounded (`GCDue`'s, `End`'s premise). -/
theorem State.BoundedFor.bounded {s : State} {ev : Event} (h : s.BoundedFor ev) : s.Bounded := by
  obtain ⟨b, hs, -, hb⟩ := h
  refine ⟨b, ?_, hs⟩
  push_cast at hb
  omega

/-- A state within budget below `numBound` and a report within `numBound`, with room for it, is
within budget for it (`Run`'s step: the invariant gives the state's budget, `Stream.Bounded` the
room). -/
theorem State.BoundedFor.intro {s : State} {ev : Event} {b : Nat} (hs : s.Within b) (he : ev.NumsOk)
    (hb : ((b + ev.weight : Nat) : Int) < numBound) : s.BoundedFor ev :=
  ⟨b, hs, he, hb⟩

/-! ## One position updated -/

/-- A list updated at one position keeps a property every element had, if the new one has it (the
`set*` helpers: `s.f.set k x`). -/
theorem forall_mem_set {α : Type} {P : α → Prop} {l : List α} {k : Nat} {x : α}
    (hl : ∀ y ∈ l, P y) (hx : P x) : ∀ y ∈ l.set k x, P y := by
  intro y hy
  rcases mem_set_or hy with h | h
  · exact h ▸ hx
  · exact hl y h

/-- `numIn` is symmetric (`0 - s.Junk[k]`). -/
theorem numIn.neg {b : Nat} {x : Int} (h : numIn b x) : numIn b (-x) := by
  unfold numIn at h ⊢; omega

/-- A length within budget is `numIn` (`len(s.Log[k])` stored as a number: `Pre`'s `keep`,
`junk`, `srvLen`, `lastApplied`). -/
theorem numIn_of_le {b : Nat} {n : Nat} (h : n ≤ b) : numIn b n := by
  unfold numIn numBound; have : (n : Int) ≤ b := by exact_mod_cast h
  omega

/-- One more than a state's number is within one more budget (`CurrentTerm[k] + 1`, a count
`C + 1`). -/
theorem numIn.succ {b : Nat} {x : Int} (h : numIn b x) : numIn (b + 1) (x + 1) := by
  unfold numIn at h ⊢; push_cast; omega

theorem numIn.pred {b : Nat} {x : Int} (h : numIn b x) : numIn (b + 1) (x - 1) := by
  unfold numIn at h ⊢; push_cast; omega

end HraftCheck
end EtcdGrove
end Perennial
