/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): the binding's writing actions within
budget (`Send`, `LogStore`, `LogDelete`, `Boot`, `SnapStore`), as `Within/Actions.lean`'s.
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Actions

@[expose] public section

-- Build speed: the unused-variables linter cost 1.6s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

namespace Perennial
namespace EtcdGrove
namespace HraftCheck
namespace WOps

variable {b : Nat} {s : State}

/-! ## Facts from requests -/

theorem a2_appendFact_eq {src dst : Str} {r : Req} {f : Fact} (h : appendFact src dst r = .ok f) :
    f = { type := go!"append", src, dst, term := r.term, prevLogIndex := r.prevLogIndex,
          prevLogTerm := r.prevLogTerm, entries := r.entries, commit := r.commit } := by
  unfold appendFact at h
  obtain ⟨t, ht, h⟩ := bind_ok h
  obtain ⟨p, hp, h⟩ := bind_ok h
  obtain ⟨pt, hpt, h⟩ := bind_ok h
  obtain ⟨es, hes, h⟩ := bind_ok h
  obtain ⟨c, hc, h⟩ := bind_ok h
  cases h
  rw [Req.term__eq ht, Req.prevLogIndex__eq hp, Req.prevLogTerm__eq hpt, Req.entries__eq hes,
    Req.commit__eq hc]

/-! ## Accessors bound in a `do` block: their field (no variable) -/

theorem a2_bind_ev_e {ev : Event} {β : Type} {f : Str → EvalM β} {P : β → Prop} (h : OkP (f ev.e) P) :
    OkP ((ev.e_ : EvalM Str) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.e__eq hy] at hx; exact h x hx

theorem a2_bind_ev_node {ev : Event} {β : Type} {f : Str → EvalM β} {P : β → Prop} (h : OkP (f ev.node) P) :
    OkP ((ev.node_ : EvalM Str) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.node__eq hy] at hx; exact h x hx

theorem a2_bind_ev_term {ev : Event} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f ev.term) P) :
    OkP ((ev.term_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.term__eq hy] at hx; exact h x hx

theorem a2_bind_ev_voteTerm {ev : Event} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f ev.voteTerm) P) :
    OkP ((ev.voteTerm_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.voteTerm__eq hy] at hx; exact h x hx

theorem a2_bind_ev_voteFor {ev : Event} {β : Type} {f : Str → EvalM β} {P : β → Prop} (h : OkP (f ev.voteFor) P) :
    OkP ((ev.voteFor_ : EvalM Str) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.voteFor__eq hy] at hx; exact h x hx

theorem a2_bind_ev_lastIndex {ev : Event} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f ev.lastIndex) P) :
    OkP ((ev.lastIndex_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.lastIndex__eq hy] at hx; exact h x hx

theorem a2_bind_ev_lastTerm {ev : Event} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f ev.lastTerm) P) :
    OkP ((ev.lastTerm_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.lastTerm__eq hy] at hx; exact h x hx

theorem a2_bind_ev_snapIndex {ev : Event} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f ev.snapIndex) P) :
    OkP ((ev.snapIndex_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.snapIndex__eq hy] at hx; exact h x hx

theorem a2_bind_ev_snapTerm {ev : Event} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f ev.snapTerm) P) :
    OkP ((ev.snapTerm_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.snapTerm__eq hy] at hx; exact h x hx

theorem a2_bind_ev_firstIndex {ev : Event} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f ev.firstIndex) P) :
    OkP ((ev.firstIndex_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.firstIndex__eq hy] at hx; exact h x hx

theorem a2_bind_ev_key {ev : Event} {β : Type} {f : Str → EvalM β} {P : β → Prop} (h : OkP (f ev.key) P) :
    OkP ((ev.key_ : EvalM Str) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.key__eq hy] at hx; exact h x hx

theorem a2_bind_ev_value {ev : Event} {β : Type} {f : Scalar → EvalM β} {P : β → Prop} (h : OkP (f ev.value) P) :
    OkP ((ev.value_ : EvalM Scalar) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.value__eq hy] at hx; exact h x hx

theorem a2_bind_ev_first {ev : Event} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f ev.first) P) :
    OkP ((ev.first_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.first__eq hy] at hx; exact h x hx

theorem a2_bind_ev_entries {ev : Event} {β : Type} {f : List Entry → EvalM β} {P : β → Prop} (h : OkP (f ev.entries) P) :
    OkP ((ev.entries_ : EvalM (List Entry)) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.entries__eq hy] at hx; exact h x hx

theorem a2_bind_ev_from {ev : Event} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f ev.frm) P) :
    OkP ((ev.from_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.from__eq hy] at hx; exact h x hx

theorem a2_bind_ev_to {ev : Event} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f ev.to) P) :
    OkP ((ev.to_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.to__eq hy] at hx; exact h x hx

theorem a2_bind_ev_role {ev : Event} {β : Type} {f : Str → EvalM β} {P : β → Prop} (h : OkP (f ev.role) P) :
    OkP ((ev.role_ : EvalM Str) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.role__eq hy] at hx; exact h x hx

theorem a2_bind_ev_kind {ev : Event} {β : Type} {f : Str → EvalM β} {P : β → Prop} (h : OkP (f ev.kind) P) :
    OkP ((ev.kind_ : EvalM Str) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.kind__eq hy] at hx; exact h x hx

theorem a2_bind_ev_peer {ev : Event} {β : Type} {f : Str → EvalM β} {P : β → Prop} (h : OkP (f ev.peer) P) :
    OkP ((ev.peer_ : EvalM Str) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.peer__eq hy] at hx; exact h x hx

theorem a2_bind_ev_src {ev : Event} {β : Type} {f : Str → EvalM β} {P : β → Prop} (h : OkP (f ev.src) P) :
    OkP ((ev.src_ : EvalM Str) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.src__eq hy] at hx; exact h x hx

theorem a2_bind_ev_req {ev : Event} {β : Type} {f : Req → EvalM β} {P : β → Prop} (h : OkP (f ev.req) P) :
    OkP ((ev.req_ : EvalM Req) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.req__eq hy] at hx; exact h x hx

theorem a2_bind_ev_resp {ev : Event} {β : Type} {f : Resp → EvalM β} {P : β → Prop} (h : OkP (f ev.resp) P) :
    OkP ((ev.resp_ : EvalM Resp) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.resp__eq hy] at hx; exact h x hx

theorem a2_bind_ev_commit {ev : Event} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f ev.commit) P) :
    OkP ((ev.commit_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.commit__eq hy] at hx; exact h x hx

theorem a2_bind_ev_index {ev : Event} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f ev.index) P) :
    OkP ((ev.index_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.index__eq hy] at hx; exact h x hx

theorem a2_bind_ev_entry {ev : Event} {β : Type} {f : Entry → EvalM β} {P : β → Prop} (h : OkP (f ev.entry) P) :
    OkP ((ev.entry_ : EvalM Entry) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Event.entry__eq hy] at hx; exact h x hx

theorem a2_bind_req_term {r : Req} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f r.term) P) :
    OkP ((r.term_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Req.term__eq hy] at hx; exact h x hx

theorem a2_bind_req_lastLogIndex {r : Req} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f r.lastLogIndex) P) :
    OkP ((r.lastLogIndex_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Req.lastLogIndex__eq hy] at hx; exact h x hx

theorem a2_bind_req_lastLogTerm {r : Req} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f r.lastLogTerm) P) :
    OkP ((r.lastLogTerm_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Req.lastLogTerm__eq hy] at hx; exact h x hx

theorem a2_bind_req_prevLogIndex {r : Req} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f r.prevLogIndex) P) :
    OkP ((r.prevLogIndex_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Req.prevLogIndex__eq hy] at hx; exact h x hx

theorem a2_bind_req_prevLogTerm {r : Req} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f r.prevLogTerm) P) :
    OkP ((r.prevLogTerm_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Req.prevLogTerm__eq hy] at hx; exact h x hx

theorem a2_bind_req_entries {r : Req} {β : Type} {f : List Entry → EvalM β} {P : β → Prop} (h : OkP (f r.entries) P) :
    OkP ((r.entries_ : EvalM (List Entry)) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Req.entries__eq hy] at hx; exact h x hx

theorem a2_bind_req_commit {r : Req} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f r.commit) P) :
    OkP ((r.commit_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Req.commit__eq hy] at hx; exact h x hx

theorem a2_bind_req_index {r : Req} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f r.index) P) :
    OkP ((r.index_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Req.index__eq hy] at hx; exact h x hx

theorem a2_bind_req_lastTerm {r : Req} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f r.lastTerm) P) :
    OkP ((r.lastTerm_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Req.lastTerm__eq hy] at hx; exact h x hx

theorem a2_bind_resp_granted {r : Resp} {β : Type} {f : Bool → EvalM β} {P : β → Prop} (h : OkP (f r.granted) P) :
    OkP ((r.granted_ : EvalM Bool) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Resp.granted__eq hy] at hx; exact h x hx

theorem a2_bind_resp_success {r : Resp} {β : Type} {f : Bool → EvalM β} {P : β → Prop} (h : OkP (f r.success) P) :
    OkP ((r.success_ : EvalM Bool) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Resp.success__eq hy] at hx; exact h x hx

theorem a2_bind_resp_term {r : Resp} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f r.term) P) :
    OkP ((r.term_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Resp.term__eq hy] at hx; exact h x hx

theorem a2_bind_int {v : Scalar} {β : Type} {f : Int → EvalM β} {P : β → Prop} (h : OkP (f v.int) P) :
    OkP ((v.int_ : EvalM Int) >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; rw [Scalar.int__eq hy] at hx; exact h x hx

theorem a2_bind_appendFact {src dst : Str} {r : Req} {β : Type} {f : Fact → EvalM β} {P : β → Prop}
    (h : ∀ m : Fact, m = ⟨go!"append", src, dst, r.term, 0, 0, r.prevLogIndex, r.prevLogTerm,
          r.entries, r.commit, 0⟩ → OkP (f m) P) :
    OkP (appendFact src dst r >>= f) P := fun x hx => by
  obtain ⟨y, hy, hx⟩ := bind_ok hx; exact h y (a2_appendFact_eq hy) x hx

theorem a2_bind_ite {α β : Type} {c : Prop} [Decidable c] {a d : EvalM α} {f : α → EvalM β}
    {P : β → Prop} (h : OkP (if c then a >>= f else d >>= f) P) :
    OkP ((if c then a else d) >>= f) P := by
  split <;> simp_all only [ite_true, ite_false]

theorem a2_bind_pure {α β : Type} {x : α} {f : α → EvalM β} {P : β → Prop} (h : OkP (f x) P) :
    OkP ((Pure.pure x : EvalM α) >>= f) P := h

theorem a2_ite {α : Type} {c : Prop} [Decidable c] {a d : EvalM α} {P : α → Prop}
    (h1 : c → OkP a P) (h2 : ¬c → OkP d P) : OkP (if c then a else d) P := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact h1 hc
  · rw [ite_eq_right hc]; exact h2 hc

/-- `okp_step`, an accessor's bind taken as its field first. -/
macro "okp2_step" : tactic => `(tactic| first
  | (with_reducible apply a2_ite <;> intro _)
  | (with_reducible apply a2_bind_ite)
  | (with_reducible apply a2_bind_pure)
  | (with_reducible apply a2_bind_ev_e)
  | (with_reducible apply a2_bind_ev_node)
  | (with_reducible apply a2_bind_ev_term)
  | (with_reducible apply a2_bind_ev_voteTerm)
  | (with_reducible apply a2_bind_ev_voteFor)
  | (with_reducible apply a2_bind_ev_lastIndex)
  | (with_reducible apply a2_bind_ev_lastTerm)
  | (with_reducible apply a2_bind_ev_snapIndex)
  | (with_reducible apply a2_bind_ev_snapTerm)
  | (with_reducible apply a2_bind_ev_firstIndex)
  | (with_reducible apply a2_bind_ev_key)
  | (with_reducible apply a2_bind_ev_value)
  | (with_reducible apply a2_bind_ev_first)
  | (with_reducible apply a2_bind_ev_entries)
  | (with_reducible apply a2_bind_ev_from)
  | (with_reducible apply a2_bind_ev_to)
  | (with_reducible apply a2_bind_ev_role)
  | (with_reducible apply a2_bind_ev_kind)
  | (with_reducible apply a2_bind_ev_peer)
  | (with_reducible apply a2_bind_ev_src)
  | (with_reducible apply a2_bind_ev_req)
  | (with_reducible apply a2_bind_ev_resp)
  | (with_reducible apply a2_bind_ev_commit)
  | (with_reducible apply a2_bind_ev_index)
  | (with_reducible apply a2_bind_ev_entry)
  | (with_reducible apply a2_bind_req_term)
  | (with_reducible apply a2_bind_req_lastLogIndex)
  | (with_reducible apply a2_bind_req_lastLogTerm)
  | (with_reducible apply a2_bind_req_prevLogIndex)
  | (with_reducible apply a2_bind_req_prevLogTerm)
  | (with_reducible apply a2_bind_req_entries)
  | (with_reducible apply a2_bind_req_commit)
  | (with_reducible apply a2_bind_req_index)
  | (with_reducible apply a2_bind_req_lastTerm)
  | (with_reducible apply a2_bind_resp_granted)
  | (with_reducible apply a2_bind_resp_success)
  | (with_reducible apply a2_bind_resp_term)
  | (with_reducible apply a2_bind_int)
  | (with_reducible apply a2_bind_appendFact; intro _ _)
  | okp_step)

macro "okp2" : tactic => `(tactic| repeat' okp2_step)

/-! ## `FromLed`: the request is a prefix of a leader log -/

theorem a2_fromLed_ok {n : Str} {ev : Event} {r : Req} :
    OkP (s.fromLed n ev r) (fun x => x = true →
      ∃ l, s.ledLog.get r.term = .ok l ∧ r.prevLogIndex + r.entries.length ≤ l.length) := by
  unfold State.fromLed
  okp2
  all_goals (try (intro h; cases h; done))
  all_goals (intro _; refine ⟨_, ‹s.ledLog.get _ = Except.ok _›, ?_⟩)
  all_goals (simpa using ‹¬ (!decide (_ ≤ _)) = true›)

/-- A request's numbers and entries within budget `B` (the report's, `SnapReq`'s). -/
def A2ReqIn (B : Nat) (r : Req) : Prop :=
  numIn B r.term ∧ numIn B r.prevLogIndex ∧ numIn B r.prevLogTerm ∧ logWithin B r.entries ∧
  numIn B r.commit ∧ numIn B r.index ∧ numIn B r.lastTerm

theorem a2_evReqIn {ev : Event} (he : ev.NumsOk) : A2ReqIn (b + ev.weight) ev.req := by
  have hq := he.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨numOk_in hq.1, numOk_in hq.2.2.2.1, numOk_in hq.2.2.2.2.1,
    ev_req_entries_in he (by omega), numOk_in hq.2.2.2.2.2.2.1, numOk_in hq.2.2.2.2.2.2.2.1,
    numOk_in hq.2.2.2.2.2.2.2.2⟩

/-- The append fact of a request that `FromLed` passed. -/
theorem a2_appendFact_within {B : Nat} {src dst : Str} {r : Req} (hr : A2ReqIn B r)
    (hl : r.prevLogIndex + r.entries.length ≤ B) :
    (⟨go!"append", src, dst, r.term, 0, 0, r.prevLogIndex, r.prevLogTerm, r.entries, r.commit, 0⟩ :
      Fact).Within B :=
  ⟨⟨hr.1, numIn_zero _, numIn_zero _, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, numIn_zero _⟩, hl⟩

theorem a2_sawc_ok {B : Nat} {n j : Str} {r : Req} (hs : s.Within b) (hB : b + 1 ≤ B)
    (hr : A2ReqIn B r) (hl : r.prevLogIndex + r.entries.length ≤ b) :
    OkP (s.sendAppendWithCommit n j r) (fun ns => ns.Within B) := by
  unfold State.sendAppendWithCommit
  okp2
  all_goals (rename_i hm; subst hm)
  all_goals (within_parts (hs.mono (show b ≤ B by omega)))
  all_goals first
    | exact msgs_add_len' hs hB _
    | exact msgs_add_within' hs hB (a2_appendFact_within hr (by omega))
    | (refine setAt_P (fun y hy => (hs.commitIndex y hy).mono (by omega)) ?_
       unfold imax; split
       · exact (ci_in hs _).mono (by omega)
       · exact hr.2.2.2.2.1)

theorem a2_ledLog_get_in {t : Int} {l : List Entry} (hs : s.Within b) (h : s.ledLog.get t = .ok l) :
    logWithin b l := by
  obtain ⟨p, hp, rfl⟩ := TermFn.get_mem h
  exact (hs.ledLog p hp).2

theorem a2_snapReq_ok {B : Nat} {q : Req} (hs : s.Within b) (hB : b ≤ B) (hq : A2ReqIn B q) :
    OkP (s.snapReq q) (fun r => A2ReqIn B r ∧ r.prevLogIndex + r.entries.length ≤ b) := by
  unfold State.snapReq
  okp2
  all_goals first
    | (refine ⟨⟨hq.1, numIn_zero _, numIn_zero _, logWithin_nil _, hq.2.2.2.2.2.1, numIn_zero _,
        numIn_zero _⟩, ?_⟩; simp)
    | (have hl := logWithin_subSeq (a2_ledLog_get_in hs ‹s.ledLog.get _ = Except.ok _›) ‹subSeq _ _ _ = Except.ok _›
       exact ⟨⟨hq.1, numIn_zero _, numIn_zero _, hl.mono hB, hq.2.2.2.2.2.1, numIn_zero _,
        numIn_zero _⟩, by have := hl.1; simp; omega⟩)

theorem a2_bind_fromLed {n : Str} {ev : Event} {r : Req} {β : Type} {f : Bool → EvalM β}
    {P : β → Prop}
    (h : ∀ x, (x = true → ∃ l, s.ledLog.get r.term = .ok l ∧ r.prevLogIndex + r.entries.length ≤ l.length) →
      OkP (f x) P) :
    OkP (s.fromLed n ev r >>= f) P :=
  OkP.bind fun x hx => h x (a2_fromLed_ok x hx)

theorem a2_bind_snapReq {B : Nat} {q : Req} {β : Type} {f : Req → EvalM β} {P : β → Prop}
    (hs : s.Within b) (hB : b ≤ B) (hq : A2ReqIn B q)
    (h : ∀ r, A2ReqIn B r ∧ r.prevLogIndex + r.entries.length ≤ b → OkP (f r) P) :
    OkP (s.snapReq q >>= f) P :=
  OkP.bind fun x hx => h x (a2_snapReq_ok hs hB hq x hx)

theorem a2_sawc_succ {B : Nat} {n j : Str} {r : Req} {x : State} (hs : s.Within b) (hB : b + 1 ≤ B)
    (hr : A2ReqIn B r) (hfl : ∃ l, s.ledLog.get r.term = .ok l ∧ r.prevLogIndex + r.entries.length ≤ l.length)
    (hx : s.sendAppendWithCommit n j r = .ok x) : SuccIn B (some x) := by
  obtain ⟨l, hl, hle⟩ := hfl
  have := (a2_ledLog_get_in hs hl).1
  exact SuccIn.some ((a2_sawc_ok hs hB hr (by omega)).of hx)

theorem send_ok (hs : s.Within b) {ev : Event} (he : ev.NumsOk) (n : Str) :
    OkP (s.send n ev) (SuccIn (b + ev.weight)) := by
  have hw : b + 1 ≤ b + ev.weight := by unfold Event.weight; omega
  unfold State.send
  okp2
  all_goals first
    | (guard_target =ₛ SuccIn (b + ev.weight) none; exact SuccIn.none _)
    | (guard_target =ₛ SuccIn (b + ev.weight) (some s); exact SuccIn.some (hs.mono (by omega)))
    | with_reducible exact fun s' h => (sendPreVote_within hs h).mono hw
    | with_reducible exact fun s' h => (sendTimeoutNow_within hs h).mono hw
    | (rename_i fl hfl hnfl x hx
       have hfl' := a2_fromLed_ok fl hfl (by simpa using hnfl)
       first
        | exact a2_sawc_succ hs hw (a2_evReqIn he) hfl' hx
        | (have hr := a2_snapReq_ok (B := b + ev.weight) hs (by omega) (a2_evReqIn he) _
              ‹s.snapReq _ = Except.ok _›
           exact a2_sawc_succ hs hw hr.1 hfl' hx))

/-! ## `StoreEntries`, `DeleteSuffix` -/

theorem a2_factsHas_of {m : Fact} {c d : Bool} (h : ¬(!(factsHas s.msgs m && c && d)) = true) :
    factsHas s.msgs m = true := by
  revert h; cases factsHas s.msgs m <;> simp

theorem a2_notnot {p : Prop} [Decidable p] (h : ¬(!decide p) = true) : p := by simpa using h

theorem a2_bne {α : Type} [BEq α] [LawfulBEq α] {a c : α} (h : ¬(a != c) = true) : a = c := by
  simpa using h

theorem a2_storeEntries_ok {k : Nat} {m : Fact} {q : Int} (hs : s.Within b) :
    OkP (s.storeEntries k m q) (SuccIn b) := by
  unfold State.storeEntries
  okp2
  all_goals first
    | (guard_target =ₛ SuccIn b none; exact SuccIn.none _)
    | skip
  all_goals (
    rename_i hf _ _ _ _ hq _ _ _ hp _ hes
    have hm := msgs_fact hs (a2_factsHas_of hf)
    have hq := a2_notnot hq
    have hp := a2_bne hp
    have h1 := subSeq_length_le hes
    have h2 := logWithin_subSeq hm.1.2.2.2.2.2.1 hes
    have hl := log_in hs k
    have hlast := fact_last_in hm
    have hf2 := hm.2
    refine SuccIn.some ?_
    within_parts hs
    · refine setAt_P hs.confirmed ⟨hm.1.1, hlast⟩
    · refine setAt_P hs.log ⟨?_, ?_⟩
      · simp only [concat, List.length_append]
        rw [Int.max_eq_right (by omega)] at h1
        omega
      · intro e he; simp only [concat, List.mem_append] at he
        rcases he with he | he
        · exact hl.2 e he
        · exact h2.2 e he)

theorem a2_deleteSuffix_ok {k : Nat} {m : Fact} {q : Int} (hs : s.Within b) :
    OkP (s.deleteSuffix k m q)
      (fun o => ∀ s', o = some s' → s'.Within b ∧ m.prevLogIndex + q ≤ (s.log[k]!).length) := by
  unfold State.deleteSuffix
  okp2
  all_goals first
    | (intro s' h; cases h; done)
    | skip
  all_goals (
    rename_i hf _ _ _ _ hq _ _ _ hp _ _ _ _ _ _ _ hsub
    have hm := msgs_fact hs (a2_factsHas_of hf)
    have hq := a2_notnot hq
    have hp := a2_notnot hp
    have hl := log_in hs k
    have h2 := logWithin_subSeq hl hsub
    have hpi := hm.1.2.2.2.1
    intro s' h; cases h
    refine ⟨?_, hp⟩
    within_parts hs
    · refine setAt_P hs.confirmed ⟨hm.1.1, ?_⟩
      dsimp only
      have := hl.1; unfold numIn numBound at *; omega
    · exact setAt_P hs.log h2)

/-! ## `LogStore` -/

theorem logStore_ok (hs : s.Within b) {ev : Event} (he : ev.NumsOk) (n : Str) :
    OkP (s.logStore n ev) (SuccIn (b + ev.weight)) := by
  have hw : b + 1 ≤ b + ev.weight := by unfold Event.weight; omega
  have hwe : b + ev.entries.length + 1 ≤ b + ev.weight := by
    unfold Event.weight Event.size; omega
  unfold State.logStore
  okp2
  all_goals first
    | (guard_target =ₛ SuccIn (b + ev.weight) none; exact SuccIn.none _)
    | (refine SuccIn.some ?_
       within_parts (hs.mono (show b ≤ b + ev.weight by omega))
       have := setAdd_length s.ready n; have := hs.ready_len; omega)
    | (rename_i ns heq
       exact remember_succ (B := b + ev.weight) hs (by omega)
         ((leaderAppend_within hs he.2.2.2.2.2.2.2.2.2.1 heq).mono hwe))
    | (rename_i ns hx
       exact remember_succ (B := b + ev.weight) hs (by omega)
         ((witnesses_P (P := fun w => w.Within b) hx
           (fun m _ w hw => a2_storeEntries_ok hs (some w) hw w rfl)).mono (by omega)))

/-! ## `LogDelete` -/

theorem a2_preDel_ok {k : Nat} {fr : Int} {x : List Entry} (hs : s.Within b)
    (hk : fr ≤ (s.log[k]!).length) (hx : subSeq (s.log[k]!) fr (s.log[k]!).length = .ok x)
    (hfr : numOk fr) : PreOk (b + 1) { s.pre k with keep := fr - 1, suffix := x } := by
  obtain ⟨h1, h2, -, h4, h5, h6, -, h8, -⟩ := pre_ok hs k
  have hl := log_in hs k
  have hsub := logWithin_subSeq hl hx
  have hlen := subSeq_length_le hx
  have hsl := (subSeq_sub hx).1
  rw [Int.max_eq_right (by omega)] at hlen
  refine ⟨h1.mono (by omega), h2.mono (by omega), ?_, h4.mono (by omega), h5.mono (by omega),
    h6.mono (by omega), hsub.mono (by omega), h8.mono (by omega), ?_⟩
  · dsimp only; unfold numOk at hfr; unfold numIn; push_cast; omega
  · dsimp only; have := hl.1; omega

theorem a2_del_succ {B k : Nat} {ev : Event} {w : State} {x : List Entry} {what : String}
    {ok : Fact → EvalM Bool} (hs : s.Within b) (he : ev.NumsOk) (hB : b + 1 ≤ B)
    (hwit : s.witnesses k what ok (fun m => s.deleteSuffix k m (ev.frm - m.prevLogIndex)) = .ok (some w))
    (hx : subSeq (s.log[k]!) ev.frm (s.log[k]!).length = .ok x) :
    SuccIn B (some (s.remember w k { s.pre k with keep := ev.frm - 1, suffix := x })) := by
  have hwit' := witnesses_P (P := fun w => w.Within b ∧ ev.frm ≤ (s.log[k]!).length) hwit
    (fun m _ w hw => by
      have := a2_deleteSuffix_ok hs (some w) hw w rfl
      exact ⟨this.1, by have := this.2; omega⟩)
  exact SuccIn.some (remember_within hs (hwit'.1.mono (by omega)) (by omega)
    ((a2_preDel_ok hs hwit'.2 hx he.2.2.2.2.2.2.2.2.2.2.1).mono (by omega)))

theorem logDelete_ok (hs : s.Within b) {ev : Event} (he : ev.NumsOk) (n : Str) :
    OkP (s.logDelete n ev) (SuccIn (b + ev.weight)) := by
  have hw : b + 1 ≤ b + ev.weight := by unfold Event.weight; omega
  unfold State.logDelete
  okp2
  all_goals first
    | (guard_target =ₛ SuccIn (b + ev.weight) none; exact SuccIn.none _)
    | (guard_target =ₛ SuccIn (b + ev.weight) (some s); exact SuccIn.some (hs.mono (by omega)))
    | exact absurd ‹nondet _ = Except.ok _› (nondet_ne_ok _ _)
    | exact remember_succ (B := b + ev.weight) hs (by omega)
        ((compactLog_within hs ‹s.compactLog _ _ = some _›).mono (by omega))
    | exact a2_del_succ hs he hw ‹_› ‹_›

/-! ## `Boot` -/

theorem a2_undo_in {k : Nat} {u : Undo} (hs : s.Within b) (h : s.undo[k]! = some u) : u.Within b := by
  by_cases hk : k < s.undo.length
  · exact hs.undo _ (getElem!_mem hk) u h
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h; cases h

theorem a2_restartAs_within {k : Nat} {u : Undo} {l : List Entry} (hs : s.Within b) (hu : u.Within b)
    (hl : logWithin b l) : (s.restartAs k u l).Within (b + 1) := by
  obtain ⟨h1, h2, -, h4, h5, h6, -, h8, -, -, -, -, -⟩ := hu
  have hs1 := hs.mono (Nat.le_succ b)
  have hns : ({ s with
    currentTerm := setInt s.currentTerm k u.term, voteTerm := setInt s.voteTerm k u.voteTerm,
    voteFor := setStr s.voteFor k u.voteFor, log := setLog s.log k (effLog l u.snap u.base),
    snap := setLog s.snap k u.snap, base := setInt s.base k u.base,
    confirmed := setConfirmed s.confirmed k u.confirmed, role := setStr s.role k follower,
    commitIndex := setInt s.commitIndex k 0, lastApplied := setInt s.lastApplied k u.snap.length,
    transfer := setBool s.transfer k false, msgs := factsMinus s.msgs u.msgs,
    votes := votesMinus s.votes u.votes } : State).Within (b + 1) := by
    within_parts hs1
    · exact setAt_P hs1.currentTerm (h1.mono (by omega))
    · exact setAt_P hs1.voteTerm (h2.mono (by omega))
    · exact setAt_P hs1.base (h6.mono (by omega))
    · exact setAt_P hs1.commitIndex (numIn_zero _)
    · exact setAt_P hs1.lastApplied ((length_in h8).mono (by omega))
    · exact setAt_P hs1.confirmed ⟨h4.mono (by omega), h5.mono (by omega)⟩
    · exact setAt_P hs1.log (effLog_P (P := logWithin (b + 1)) _ (hl.mono (by omega)) (h8.mono (by omega)))
    · exact setAt_P hs1.snap (h8.mono (by omega))
    · exact Nat.le_trans (factsMinus_length _ _) hs1.msgs_len
    · exact factsMinus_P hs1.msgs
    · exact Nat.le_trans (votesMinus_length _ _) hs1.votes_len
    · exact votesMinus_P hs1.votes
  unfold State.restartAs
  dsimp only
  split
  · within_parts hns
    · have := TermFn.with_length s.ledLog (s.currentTerm[k]!) l; have := hs.ledLog_len; omega
    · exact TermFn.with_P _ _ _ hs1.ledLog ⟨(ct_in hs k).mono (by omega), hl.mono (by omega)⟩
  · exact hns

theorem a2_boot_restart {B k : Nat} (hs : s.Within b) (hB : b ≤ B) :
    SuccIn B (some { s.restart k with undo := setUndo s.undo k none }) := by
  refine SuccIn.some ?_
  have h := (restart_within hs k).mono hB
  within_parts h
  exact setAt_P (fun o ho u hu => (hs.undo o ho u hu).mono hB) (fun u hu => by cases hu)

theorem a2_boot_restartAs {B k : Nat} {u : Undo} {r : List Entry} (hs : s.Within b) (hB : b + 1 ≤ B)
    (hu : s.undo[k]! = some u) (hr : subSeq (s.log[k]!) 1 u.keep = .ok r) :
    SuccIn B (some { s.restartAs k u (concat r u.suffix) with undo := setUndo s.undo k none }) := by
  have hu' := a2_undo_in hs hu
  have hrw := logWithin_subSeq (log_in hs k) hr
  have hrl := subSeq_length_le hr
  have hl : logWithin b (concat r u.suffix) := by
    refine ⟨?_, fun e he => ?_⟩
    · simp only [concat, List.length_append]
      have := hu'.2.2.2.2.2.2.2.2.1
      rcases Int.le_total 0 (u.keep - 1 + 1) with hm | hm
      · rw [Int.max_eq_right hm] at hrl; omega
      · rw [Int.max_eq_left hm] at hrl; omega
    · simp only [concat, List.mem_append] at he
      rcases he with he | he
      · exact hrw.2 e he
      · exact hu'.2.2.2.2.2.2.1.2 e he
  refine SuccIn.some ?_
  have h := (a2_restartAs_within (k := k) hs hu' hl).mono hB
  within_parts h
  exact setAt_P (fun o ho u hu => (hs.undo o ho u hu).mono (by omega)) (fun u hu => by cases hu)

theorem boot_ok (hs : s.Within b) {ev : Event} (he : ev.NumsOk) (n : Str) :
    OkP (s.boot n ev) (SuccIn (b + ev.weight)) := by
  have hw : b + 1 ≤ b + ev.weight := by unfold Event.weight; omega
  unfold State.boot
  okp2
  all_goals first
    | (guard_target =ₛ SuccIn (b + ev.weight) none; exact SuccIn.none _)
    | with_reducible exact a2_boot_restart hs (by omega)
    | with_reducible exact a2_boot_restartAs hs hw ‹_› ‹_›
    | (refine SuccIn.some ?_
       within_parts (hs.mono (show b ≤ b + ev.weight by omega))
       all_goals (have := setAdd_length s.ready n; have := hs.ready_len
                  first
                    | omega
                    | (split <;> omega)))

/-! ## `SnapStore` -/

theorem a2_pre0_ok (hs : s.Within b) (k : Nat) :
    PreOk b { s.pre k with keep := 0, suffix := s.log[k]! } := by
  obtain ⟨h1, h2, -, h4, h5, h6, -, h8, -⟩ := pre_ok hs k
  exact ⟨h1, h2, numIn_zero _, h4, h5, h6, log_in hs k, h8, by have := (log_in hs k).1; dsimp only; omega⟩

theorem a2_andM_pure_left {p : Prop} [Decidable p] {r : EvalM Bool} {x : Bool}
    (h : andM (pure (decide p)) r = .ok x) (hx : ¬(!x) = true) : p := by
  have hx' : x = true := by simpa using hx
  subst hx'
  by_cases hp : p
  · exact hp
  · rw [decide_eq_false hp] at h; unfold andM at h; simp at h

theorem a2_fh2 {m : Fact} {c : Bool} (h : ¬(or (!factsHas s.msgs m) c) = true) :
    factsHas s.msgs m = true := by
  revert h; cases factsHas s.msgs m <;> simp

theorem a2_take_succ {B k : Nat} {ev : Event} {ns : State} {mach : List Entry} {r : EvalM Bool} {x : Bool}
    (hs : s.Within b) (hB : b + 1 ≤ B) (he : ev.NumsOk) (hwB : b + ev.weight ≤ B)
    (hsc : s.seeCommit s k ev.commit = .ok (some ns))
    (hq : andM (pure (decide (ev.index ≤ (s.log[k]!).length))) r = .ok x) (hnx : ¬(!x) = true)
    (hm : s.machine k ev.index = .ok mach) :
    SuccIn B (some (s.remember { ns with lastApplied := setInt s.lastApplied k (imax s.lastApplied[k]! ev.index), snap := setLog s.snap k mach } k (s.pre k))) := by
  have hix : numIn B ev.index := numOk_in he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hns := seeCommit_within (hs.mono (by omega)) hs hB
    (numOk_in he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hsc
  have hmach := machine_within hs (a2_andM_pure_left hq hnx) hm
  refine remember_succ hs (by omega) ?_
  within_parts hns
  · refine setAt_P (fun y hy => (hs.lastApplied y hy).mono (by omega)) ?_
    unfold imax; split
    · exact (la_in hs k).mono (by omega)
    · exact hix
  · exact setAt_P (fun l hl => (hs.snap l hl).mono (by omega)) (hmach.mono (by omega))

theorem a2_replace_succ {B k : Nat} {ev : Event} {m : Fact} {c : Bool} (hs : s.Within b) (hB : b ≤ B)
    (he : ev.NumsOk) (hwB : b + ev.weight ≤ B)
    (hfm : ¬(or (!factsHas s.msgs m) c) = true) :
    SuccIn B (some (s.remember { s with log := setLog s.log k m.entries, snap := setLog s.snap k m.entries, base := setInt s.base k ev.index, lastApplied := setInt s.lastApplied k ev.index, confirmed := setConfirmed s.confirmed k { term := m.term, index := ev.index } } k { s.pre k with keep := 0, suffix := s.log[k]! })) := by
  have hix : numIn B ev.index := numOk_in he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hm := (msgs_fact hs (a2_fh2 hfm)).mono hB
  have hs1 := hs.mono hB
  refine SuccIn.some (remember_within hs ?_ hB ((a2_pre0_ok hs k).mono hB))
  within_parts hs1
  · exact setAt_P hs1.base hix
  · exact setAt_P hs1.lastApplied hix
  · exact setAt_P hs1.confirmed ⟨hm.1.1, hix⟩
  · exact setAt_P hs1.log hm.1.2.2.2.2.2.1
  · exact setAt_P hs1.snap hm.1.2.2.2.2.2.1

theorem snapStore_ok (hs : s.Within b) {ev : Event} (he : ev.NumsOk) (n : Str) :
    OkP (s.snapStore n ev) (SuccIn (b + ev.weight)) := by
  have hw : b + 1 ≤ b + ev.weight := by unfold Event.weight; omega
  unfold State.snapStore
  okp2
  all_goals first
    | (guard_target =ₛ SuccIn (b + ev.weight) none; exact SuccIn.none _)
    | (guard_target =ₛ SuccIn (b + ev.weight) (some s); exact SuccIn.some (hs.mono (by omega)))
    | exact absurd ‹evalError _ = Except.ok _› (evalError_ne_ok _ _)
    | with_reducible exact a2_take_succ hs hw he (Nat.le_refl _) ‹_› ‹_› ‹_› ‹_›
    | with_reducible exact a2_replace_succ hs (by omega) he (Nat.le_refl _) ‹_›
    | exact SuccIn.some (remember_within hs (installSnapshot_within (hs.mono (by omega))
        ‹s.installSnapshot _ _ = Except.ok (some _)›) (by omega) ((a2_pre0_ok hs _).mono (by omega)))

end WOps
end HraftCheck
end EtcdGrove
end Perennial
