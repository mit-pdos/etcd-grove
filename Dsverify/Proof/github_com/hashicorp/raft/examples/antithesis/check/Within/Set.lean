/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): a state with one field replaced within
budget, from the state's other parts and the new field's (`State.Within.with_<f>`: the budget laws
take an action's successor `{ s with f := x, ... }` apart field by field).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Laws

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

namespace State.Within
variable {b : Nat} {s : State}

/-- `{ s with currentTerm := v }` within budget `b`. -/
theorem with_currentTerm (h : s.Within b) {v : List Int} (h_currentTerm : ∀ x ∈ v, numIn b x) :
    ({ s with currentTerm := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h_currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h.pending h.chain h.termLen h.srvLen h.viol h.tn h.junk

/-- `{ s with voteTerm := v }` within budget `b`. -/
theorem with_voteTerm (h : s.Within b) {v : List Int} (h_voteTerm : ∀ x ∈ v, numIn b x) :
    ({ s with voteTerm := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h_voteTerm h.base h.commitIndex h.lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h.pending h.chain h.termLen h.srvLen h.viol h.tn h.junk

/-- `{ s with base := v }` within budget `b`. -/
theorem with_base (h : s.Within b) {v : List Int} (h_base : ∀ x ∈ v, numIn b x) :
    ({ s with base := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h_base h.commitIndex h.lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h.pending h.chain h.termLen h.srvLen h.viol h.tn h.junk

/-- `{ s with commitIndex := v }` within budget `b`. -/
theorem with_commitIndex (h : s.Within b) {v : List Int} (h_commitIndex : ∀ x ∈ v, numIn b x) :
    ({ s with commitIndex := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h_commitIndex h.lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h.pending h.chain h.termLen h.srvLen h.viol h.tn h.junk

/-- `{ s with lastApplied := v }` within budget `b`. -/
theorem with_lastApplied (h : s.Within b) {v : List Int} (h_lastApplied : ∀ x ∈ v, numIn b x) :
    ({ s with lastApplied := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h.commitIndex h_lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h.pending h.chain h.termLen h.srvLen h.viol h.tn h.junk

/-- `{ s with confirmed := v }` within budget `b`. -/
theorem with_confirmed (h : s.Within b) {v : List Confirmed} (h_confirmed : ∀ c ∈ v, numIn b c.term ∧ numIn b c.index) :
    ({ s with confirmed := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h_confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h.pending h.chain h.termLen h.srvLen h.viol h.tn h.junk

/-- `{ s with log := v }` within budget `b`. -/
theorem with_log (h : s.Within b) {v : List (List Entry)} (h_log : ∀ l ∈ v, logWithin b l) :
    ({ s with log := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h.confirmed h_log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h.pending h.chain h.termLen h.srvLen h.viol h.tn h.junk

/-- `{ s with snap := v }` within budget `b`. -/
theorem with_snap (h : s.Within b) {v : List (List Entry)} (h_snap : ∀ l ∈ v, logWithin b l) :
    ({ s with snap := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h.confirmed h.log h_snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h.pending h.chain h.termLen h.srvLen h.viol h.tn h.junk

/-- `{ s with msgs := v }` within budget `b`. -/
theorem with_msgs (h : s.Within b) {v : List Fact} (h_msgs_len : v.length ≤ 2 * b) (h_msgs : ∀ f ∈ v, f.Within b) :
    ({ s with msgs := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h.confirmed h.log h.snap h_msgs_len h_msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h.pending h.chain h.termLen h.srvLen h.viol h.tn h.junk

/-- `{ s with votes := v }` within budget `b`. -/
theorem with_votes (h : s.Within b) {v : List VoteRec} (h_votes_len : v.length ≤ b) (h_votes : ∀ w ∈ v, numIn b w.term) :
    ({ s with votes := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h_votes_len h_votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h.pending h.chain h.termLen h.srvLen h.viol h.tn h.junk

/-- `{ s with leaders := v }` within budget `b`. -/
theorem with_leaders (h : s.Within b) {v : List LeaderRec} (h_leaders_len : v.length ≤ b) (h_leaders : ∀ l ∈ v, numIn b l.term) :
    ({ s with leaders := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h_leaders_len h_leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h.pending h.chain h.termLen h.srvLen h.viol h.tn h.junk

/-- `{ s with ledLog := v }` within budget `b`. -/
theorem with_ledLog (h : s.Within b) {v : TermFn (List Entry)} (h_ledLog_len : v.length ≤ b) (h_ledLog : ∀ p ∈ v, numIn b p.1 ∧ logWithin b p.2) :
    ({ s with ledLog := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h_ledLog_len h_ledLog h.ready_len h.undo h.done h.pending h.chain h.termLen h.srvLen h.viol h.tn h.junk

/-- `{ s with ready := v }` within budget `b`. -/
theorem with_ready (h : s.Within b) {v : SSet} (h_ready_len : v.length ≤ b) :
    ({ s with ready := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h_ready_len h.undo h.done h.pending h.chain h.termLen h.srvLen h.viol h.tn h.junk

/-- `{ s with undo := v }` within budget `b`. -/
theorem with_undo (h : s.Within b) {v : List (Option Undo)} (h_undo : ∀ o ∈ v, ∀ u, o = some u → u.Within b) :
    ({ s with undo := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h_undo h.done h.pending h.chain h.termLen h.srvLen h.viol h.tn h.junk

/-- `{ s with done := v }` within budget `b`. -/
theorem with_done (h : s.Within b) {v : List (List DoneItem)} (h_done : ∀ d ∈ v, d.length ≤ b ∧ ∀ it ∈ d, it.m.NumsIn b ∧ numIn b it.c) :
    ({ s with done := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h_done h.pending h.chain h.termLen h.srvLen h.viol h.tn h.junk

/-- `{ s with pending := v }` within budget `b`. -/
theorem with_pending (h : s.Within b) {v : List (Option Fact)} (h_pending : ∀ o ∈ v, ∀ f, o = some f → f.NumsIn b) :
    ({ s with pending := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h_pending h.chain h.termLen h.srvLen h.viol h.tn h.junk

/-- `{ s with chain := v }` within budget `b`. -/
theorem with_chain (h : s.Within b) {v : List Entry} (h_chain : logWithin b v) :
    ({ s with chain := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h.pending h_chain h.termLen h.srvLen h.viol h.tn h.junk

/-- `{ s with termLen := v }` within budget `b`. -/
theorem with_termLen (h : s.Within b) {v : TermFn Int} (h_termLen : termIntsWithin b v) :
    ({ s with termLen := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h.pending h.chain h_termLen h.srvLen h.viol h.tn h.junk

/-- `{ s with srvLen := v }` within budget `b`. -/
theorem with_srvLen (h : s.Within b) {v : List Int} (h_srvLen : ∀ x ∈ v, numIn b x) :
    ({ s with srvLen := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h.pending h.chain h.termLen h_srvLen h.viol h.tn h.junk

/-- `{ s with viol := v }` within budget `b`. -/
theorem with_viol (h : s.Within b) {v : SSet} (h_viol : v.length ≤ b) :
    ({ s with viol := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h.pending h.chain h.termLen h.srvLen h_viol h.tn h.junk

/-- `{ s with tn := v }` within budget `b`. -/
theorem with_tn (h : s.Within b) {v : SSet} (h_tn : v.length ≤ b) :
    ({ s with tn := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h.pending h.chain h.termLen h.srvLen h.viol h_tn h.junk

/-- `{ s with junk := v }` within budget `b`. -/
theorem with_junk (h : s.Within b) {v : List Int} (h_junk : ∀ x ∈ v, numIn b x) :
    ({ s with junk := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h.pending h.chain h.termLen h.srvLen h.viol h.tn h_junk

/-- `{ s with voteFor := v }` within budget `b`. -/
theorem with_voteFor (h : s.Within b) {v : List Str}  :
    ({ s with voteFor := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h.pending h.chain h.termLen h.srvLen h.viol h.tn h.junk

/-- `{ s with role := v }` within budget `b`. -/
theorem with_role (h : s.Within b) {v : List Str}  :
    ({ s with role := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h.pending h.chain h.termLen h.srvLen h.viol h.tn h.junk

/-- `{ s with transfer := v }` within budget `b`. -/
theorem with_transfer (h : s.Within b) {v : List Bool}  :
    ({ s with transfer := v } : State).Within b :=
  State.Within.intro h.cfg h.i_pos h.i_le h.currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h.pending h.chain h.termLen h.srvLen h.viol h.tn h.junk

/-- `{ s with i := v }` within budget `b`. -/
theorem with_i (h : s.Within b) {v : Int} (h_i_pos : 1 ≤ v) (h_i_le : v ≤ b) :
    ({ s with i := v } : State).Within b :=
  State.Within.intro h.cfg h_i_pos h_i_le h.currentTerm h.voteTerm h.base h.commitIndex h.lastApplied h.confirmed h.log h.snap h.msgs_len h.msgs h.votes_len h.votes h.leaders_len h.leaders h.ledLog_len h.ledLog h.ready_len h.undo h.done h.pending h.chain h.termLen h.srvLen h.viol h.tn h.junk

end State.Within

/-- `within_parts h`: for a goal `s'.Within b` with `s'` a record update of a state `s` and
`h : s.Within b`, splits the goal into `State.Within`'s 29 parts, reduces each (`dsimp only`), and
closes every part `h` gives (the fields the update keeps); the parts left are the updated fields',
in `Rep.lean`'s order. -/
macro "within_parts " h:term : tactic =>
  `(tactic| (refine State.Within.intro ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
             all_goals (try dsimp only)
             all_goals (try first | (with_reducible exact ($h).cfg) | (with_reducible exact ($h).i_pos) | (with_reducible exact ($h).i_le) | (with_reducible exact ($h).currentTerm) | (with_reducible exact ($h).voteTerm) | (with_reducible exact ($h).base) | (with_reducible exact ($h).commitIndex) | (with_reducible exact ($h).lastApplied) | (with_reducible exact ($h).confirmed) | (with_reducible exact ($h).log) | (with_reducible exact ($h).snap) | (with_reducible exact ($h).msgs_len) | (with_reducible exact ($h).msgs) | (with_reducible exact ($h).votes_len) | (with_reducible exact ($h).votes) | (with_reducible exact ($h).leaders_len) | (with_reducible exact ($h).leaders) | (with_reducible exact ($h).ledLog_len) | (with_reducible exact ($h).ledLog) | (with_reducible exact ($h).ready_len) | (with_reducible exact ($h).undo) | (with_reducible exact ($h).done) | (with_reducible exact ($h).pending) | (with_reducible exact ($h).chain) | (with_reducible exact ($h).termLen) | (with_reducible exact ($h).srvLen) | (with_reducible exact ($h).viol) | (with_reducible exact ($h).tn) | (with_reducible exact ($h).junk))))

end HraftCheck
end EtcdGrove
end Perennial
