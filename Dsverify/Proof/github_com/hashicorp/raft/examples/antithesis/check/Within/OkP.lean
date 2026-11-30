/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): `OkP m P`, "every value `m` evaluates to
satisfies `P`", and its rules, to take an action's `do` block apart from the goal (`okp_step`), for
the budget laws (pure, namespace `WOps`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Helpers
public import Lean
public meta import Lean.Elab.Tactic.ElabTerm

@[expose] public section

set_option autoImplicit false
set_option linter.iris.style.nameCheck false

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

theorem OkP.ite {α : Type} {c : Prop} [Decidable c] {a b : EvalM α} {P : α → Prop}
    (h1 : c → OkP a P) (h2 : ¬c → OkP b P) : OkP (if c then a else b) P := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact h1 hc
  · rw [ite_eq_right hc]; exact h2 hc

/-- A `do` block's join point with an invariant `Q` of its argument (`okp_jp_with`). -/
theorem OkP.jp {α β γ : Type} {k : α → EvalM β} {e : (α → EvalM β) → EvalM β} {P : β → Prop}
    (Q : α → Prop) (hK : ∀ x, Q x → OkP (k x) P) (hE : ∀ jp : α → EvalM β, (∀ x, Q x → OkP (jp x) P) →
      OkP (e jp) P) : OkP (e k) P := hE k hK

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

/-! ## Facts built from a request -/

theorem preGrantFact_eq {src dst : Str} {r : Req} {f : Fact} (h : preGrantFact src dst r = .ok f) :
    f = { type := go!"pregrant", src, dst, term := r.term } := by
  unfold preGrantFact at h
  obtain ⟨t, ht, h⟩ := bind_ok h
  rw [Req.term__eq ht] at h; cases h; rfl

theorem ackFact_eq {src dst : Str} {r : Req} {f : Fact} (h : ackFact src dst r = .ok f) :
    f = { type := go!"ack", src, dst, term := r.term, index := r.prevLogIndex + r.entries.length } := by
  unfold ackFact at h
  obtain ⟨t, ht, h⟩ := bind_ok h
  obtain ⟨p, hp, h⟩ := bind_ok h
  obtain ⟨es, hes, h⟩ := bind_ok h
  rw [Req.term__eq ht, Req.prevLogIndex__eq hp, Req.entries__eq hes] at h; cases h; rfl

theorem appendFact_eq {src dst : Str} {r : Req} {f : Fact} (h : appendFact src dst r = .ok f) :
    f = { type := go!"append", src, dst, term := r.term, prevLogIndex := r.prevLogIndex,
          prevLogTerm := r.prevLogTerm, entries := r.entries, commit := r.commit } := by
  unfold appendFact at h
  obtain ⟨t, ht, h⟩ := bind_ok h
  obtain ⟨p, hp, h⟩ := bind_ok h
  obtain ⟨pt, hpt, h⟩ := bind_ok h
  obtain ⟨es, hes, h⟩ := bind_ok h
  obtain ⟨c, hc, h⟩ := bind_ok h
  rw [Req.term__eq ht, Req.prevLogIndex__eq hp, Req.prevLogTerm__eq hpt, Req.entries__eq hes,
    Req.commit__eq hc] at h
  cases h; rfl


/-! ## Accessors as equations (`ev_subst`) -/

theorem Event.e__iff {ev : Event} {x : Str} : ev.e_ = .ok x ↔ (ev.need fE = .ok () ∧ x = ev.e) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.e_; rw [h1]; rfl
theorem Event.node__iff {ev : Event} {x : Str} : ev.node_ = .ok x ↔ (ev.need fNode = .ok () ∧ x = ev.node) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.node_; rw [h1]; rfl
theorem Event.term__iff {ev : Event} {x : Int} : ev.term_ = .ok x ↔ (ev.need fTerm = .ok () ∧ x = ev.term) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.term_; rw [h1]; rfl
theorem Event.voteTerm__iff {ev : Event} {x : Int} : ev.voteTerm_ = .ok x ↔ (ev.need fVoteTerm = .ok () ∧ x = ev.voteTerm) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.voteTerm_; rw [h1]; rfl
theorem Event.voteFor__iff {ev : Event} {x : Str} : ev.voteFor_ = .ok x ↔ (ev.need fVoteFor = .ok () ∧ x = ev.voteFor) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.voteFor_; rw [h1]; rfl
theorem Event.lastIndex__iff {ev : Event} {x : Int} : ev.lastIndex_ = .ok x ↔ (ev.need fLastIndex = .ok () ∧ x = ev.lastIndex) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.lastIndex_; rw [h1]; rfl
theorem Event.lastTerm__iff {ev : Event} {x : Int} : ev.lastTerm_ = .ok x ↔ (ev.need fLastTerm = .ok () ∧ x = ev.lastTerm) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.lastTerm_; rw [h1]; rfl
theorem Event.snapIndex__iff {ev : Event} {x : Int} : ev.snapIndex_ = .ok x ↔ (ev.need fSnapIndex = .ok () ∧ x = ev.snapIndex) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.snapIndex_; rw [h1]; rfl
theorem Event.snapTerm__iff {ev : Event} {x : Int} : ev.snapTerm_ = .ok x ↔ (ev.need fSnapTerm = .ok () ∧ x = ev.snapTerm) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.snapTerm_; rw [h1]; rfl
theorem Event.firstIndex__iff {ev : Event} {x : Int} : ev.firstIndex_ = .ok x ↔ (ev.need fFirstIndex = .ok () ∧ x = ev.firstIndex) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.firstIndex_; rw [h1]; rfl
theorem Event.key__iff {ev : Event} {x : Str} : ev.key_ = .ok x ↔ (ev.need fKey = .ok () ∧ x = ev.key) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.key_; rw [h1]; rfl
theorem Event.value__iff {ev : Event} {x : Scalar} : ev.value_ = .ok x ↔ (ev.need fValue = .ok () ∧ x = ev.value) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.value_; rw [h1]; rfl
theorem Event.first__iff {ev : Event} {x : Int} : ev.first_ = .ok x ↔ (ev.need fFirst = .ok () ∧ x = ev.first) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.first_; rw [h1]; rfl
theorem Event.entries__iff {ev : Event} {x : List Entry} : ev.entries_ = .ok x ↔ (ev.need fEntries = .ok () ∧ x = ev.entries) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.entries_; rw [h1]; rfl
theorem Event.to__iff {ev : Event} {x : Int} : ev.to_ = .ok x ↔ (ev.need fTo = .ok () ∧ x = ev.to) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.to_; rw [h1]; rfl
theorem Event.role__iff {ev : Event} {x : Str} : ev.role_ = .ok x ↔ (ev.need fRole = .ok () ∧ x = ev.role) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.role_; rw [h1]; rfl
theorem Event.kind__iff {ev : Event} {x : Str} : ev.kind_ = .ok x ↔ (ev.need fKind = .ok () ∧ x = ev.kind) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.kind_; rw [h1]; rfl
theorem Event.peer__iff {ev : Event} {x : Str} : ev.peer_ = .ok x ↔ (ev.need fPeer = .ok () ∧ x = ev.peer) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.peer_; rw [h1]; rfl
theorem Event.src__iff {ev : Event} {x : Str} : ev.src_ = .ok x ↔ (ev.need fSrc = .ok () ∧ x = ev.src) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.src_; rw [h1]; rfl
theorem Event.req__iff {ev : Event} {x : Req} : ev.req_ = .ok x ↔ (ev.need fReq = .ok () ∧ x = ev.req) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.req_; rw [h1]; rfl
theorem Event.resp__iff {ev : Event} {x : Resp} : ev.resp_ = .ok x ↔ (ev.need fResp = .ok () ∧ x = ev.resp) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.resp_; rw [h1]; rfl
theorem Event.commit__iff {ev : Event} {x : Int} : ev.commit_ = .ok x ↔ (ev.need fCommit = .ok () ∧ x = ev.commit) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.commit_; rw [h1]; rfl
theorem Event.index__iff {ev : Event} {x : Int} : ev.index_ = .ok x ↔ (ev.need fIndex = .ok () ∧ x = ev.index) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.index_; rw [h1]; rfl
theorem Event.entry__iff {ev : Event} {x : Entry} : ev.entry_ = .ok x ↔ (ev.need fEntry = .ok () ∧ x = ev.entry) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.entry_; rw [h1]; rfl
theorem Event.from__iff {ev : Event} {x : Int} : ev.from_ = .ok x ↔ (ev.need fFrom = .ok () ∧ x = ev.frm) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Event.from_; rw [h1]; rfl
theorem Req.term__iff {r : Req} {x : Int} : r.term_ = .ok x ↔ (r.need qTerm = .ok () ∧ x = r.term) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Req.term_; rw [h1]; rfl
theorem Req.lastLogIndex__iff {r : Req} {x : Int} : r.lastLogIndex_ = .ok x ↔ (r.need qLastLogIndex = .ok () ∧ x = r.lastLogIndex) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Req.lastLogIndex_; rw [h1]; rfl
theorem Req.lastLogTerm__iff {r : Req} {x : Int} : r.lastLogTerm_ = .ok x ↔ (r.need qLastLogTerm = .ok () ∧ x = r.lastLogTerm) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Req.lastLogTerm_; rw [h1]; rfl
theorem Req.prevLogIndex__iff {r : Req} {x : Int} : r.prevLogIndex_ = .ok x ↔ (r.need qPrevLogIndex = .ok () ∧ x = r.prevLogIndex) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Req.prevLogIndex_; rw [h1]; rfl
theorem Req.prevLogTerm__iff {r : Req} {x : Int} : r.prevLogTerm_ = .ok x ↔ (r.need qPrevLogTerm = .ok () ∧ x = r.prevLogTerm) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Req.prevLogTerm_; rw [h1]; rfl
theorem Req.entries__iff {r : Req} {x : List Entry} : r.entries_ = .ok x ↔ (r.need qEntries = .ok () ∧ x = r.entries) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Req.entries_; rw [h1]; rfl
theorem Req.commit__iff {r : Req} {x : Int} : r.commit_ = .ok x ↔ (r.need qCommit = .ok () ∧ x = r.commit) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Req.commit_; rw [h1]; rfl
theorem Req.index__iff {r : Req} {x : Int} : r.index_ = .ok x ↔ (r.need qIndex = .ok () ∧ x = r.index) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Req.index_; rw [h1]; rfl
theorem Req.lastTerm__iff {r : Req} {x : Int} : r.lastTerm_ = .ok x ↔ (r.need qLastTerm = .ok () ∧ x = r.lastTerm) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Req.lastTerm_; rw [h1]; rfl
theorem Resp.granted__iff {r : Resp} {x : Bool} : r.granted_ = .ok x ↔ (r.need rGranted = .ok () ∧ x = r.granted) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Resp.granted_; rw [h1]; rfl
theorem Resp.success__iff {r : Resp} {x : Bool} : r.success_ = .ok x ↔ (r.need rSuccess = .ok () ∧ x = r.success) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Resp.success_; rw [h1]; rfl
theorem Resp.term__iff {r : Resp} {x : Int} : r.term_ = .ok x ↔ (r.need rTerm = .ok () ∧ x = r.term) := by
  constructor
  · intro h; obtain ⟨u, hu, h⟩ := bind_ok h; cases u; cases h; exact ⟨hu, rfl⟩
  · rintro ⟨h1, rfl⟩; unfold Resp.term_; rw [h1]; rfl


theorem pure_ok_eq {α : Type} {x y : α} (h : (Pure.pure x : EvalM α) = .ok y) : y = x := by
  cases h; rfl

open Lean Elab Tactic Meta in
/-- The accessor laws `ev_subst` uses. -/
meta def evSubstLemmas : List Name := [``pure_ok_eq, ``preGrantFact_eq, ``ackFact_eq, ``appendFact_eq, ``Event.e__eq, ``Event.node__eq, ``Event.term__eq, ``Event.voteTerm__eq, ``Event.voteFor__eq, ``Event.lastIndex__eq, ``Event.lastTerm__eq, ``Event.snapIndex__eq, ``Event.snapTerm__eq, ``Event.firstIndex__eq, ``Event.key__eq, ``Event.value__eq, ``Event.first__eq, ``Event.entries__eq, ``Event.to__eq, ``Event.role__eq, ``Event.kind__eq, ``Event.peer__eq, ``Event.src__eq, ``Event.req__eq, ``Event.resp__eq, ``Event.commit__eq, ``Event.index__eq, ``Event.entry__eq, ``Event.from__eq, ``Req.term__eq, ``Req.lastLogIndex__eq, ``Req.lastLogTerm__eq, ``Req.prevLogIndex__eq, ``Req.prevLogTerm__eq, ``Req.entries__eq, ``Req.commit__eq, ``Req.index__eq, ``Req.lastTerm__eq, ``Resp.granted__eq, ``Resp.success__eq, ``Resp.term__eq, ``Scalar.int__eq]

open Lean Elab Tactic Meta in
/-- One accessor hypothesis `h : ev.f_ = .ok x` (`x` a local) replaced: `x := ev.f`, `h` cleared. -/
meta def evSubstOne (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    for L in evSubstLemmas do
      let r ← observing? do
        let pf ← mkAppM L #[d.toExpr]
        let ty ← inferType pf
        let some (_, lhs, _) := ty.eq? | throwError "not an equation"
        unless lhs.isFVar do throwError "not a local"
        let g1 ← g.assert `h_ev ty pf
        let g1 ← g1.tryClear d.fvarId
        let (fv, g2) ← g1.intro1P
        let g3 ← Lean.Meta.subst g2 fv
        return g3
      if let some g' := r then return some g'
  return none

open Lean Elab Tactic Meta in
/-- `ev_subst`: every evaluated accessor of the context (`h : ev.req_ = .ok r`, `h : r.term_ = .ok
t`) turned into the field it reads (`r := ev.req`, `t := ev.req.term`). -/
elab "ev_subst" : tactic => do
  let mut g ← getMainGoal
  let mut n := 0
  repeat
    match ← evSubstOne g with
    | some g' => g := g'; n := n + 1
    | none => break
  replaceMainGoal [g]

open Lean Elab Tactic Meta in
/-- The head `let`/`have` of an `OkP` goal's block: its name, type, value and body. -/
meta def okpHeadLet? (g : MVarId) : MetaM (Option (Prod Lean.Expr (Prod Lean.Expr (Prod Lean.Name (Prod Lean.Expr (Prod Lean.Expr Lean.Expr)))))) := do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``OkP 3 do return none
  let α := tgt.getArg! 0
  let m := (tgt.getArg! 1).consumeMData.headBeta
  let P := tgt.getArg! 2
  match m with
  | .letE n t v b _ => return some (α, P, n, t, v, b)
  | _ =>
    if m.isAppOfArity ``letFun 4 then
      match (m.getArg! 3).consumeMData with
      | .lam n t b _ => return some (α, P, n, t, m.getArg! 2, b)
      | _ => return none
    else return none

open Lean Elab Tactic Meta in
/-- `okp_zeta`: the head `let x := v` of an `OkP` goal's block, `v` not a function, substituted. -/
elab "okp_zeta" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let some (α, P, _, t, v, b) ← okpHeadLet? g | throwError "okp_zeta: no head let"
    if (← whnfR t).isForall then throwError "okp_zeta: a join point"
    let g' ← g.replaceTargetDefEq (mkApp3 (mkConst ``OkP) α (b.instantiate1 v) P)
    replaceMainGoal [g']

open Lean Elab Tactic Meta in
/-- The join-point split of `okp_jp` with invariant `Q` (a term, `fun x … => …`, or `none` for
`True`). -/
meta def okpJp (Q? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let some (α, P, n, t, v, b) ← okpHeadLet? g | throwError "okp_jp: no head let"
    unless (← whnfR t).isForall do throwError "okp_jp: not a join point"
    let Q ← match Q? with
      | some q => Term.elabTermAndSynthesize q none
      | none => forallTelescopeReducing t fun xs _ => mkLambdaFVars xs (mkConst ``True)
    let hyp (f : Lean.Expr) : MetaM Lean.Expr := forallTelescopeReducing t fun xs _ => do
      mkForallFVars xs (← mkArrow (← whnfR (mkAppN Q xs)).headBeta (← mkAppM ``OkP #[(mkAppN f xs).headBeta, P]))
    let gK ← mkFreshExprSyntheticOpaqueMVar (← hyp v)
    let mainTy ← withLocalDeclD n t fun jp => do
      mkForallFVars #[jp] (← mkArrow (← hyp jp) (mkApp3 (mkConst ``OkP) α (b.instantiate1 jp) P))
    let gM ← mkFreshExprSyntheticOpaqueMVar mainTy
    g.assign (mkApp2 gM v gK)
    replaceMainGoal [gK.mvarId!, gM.mvarId!]

/-- `okp_jp`: on a goal `OkP (have jp := k; e) P` (a `do` block's join point), splits it into
`∀ x, True → OkP (k x) P` (the join point's body, proved once) and `∀ jp, (∀ x, True → OkP (jp x)
P) → OkP e P` (the block with the join point abstract), so that the join point is not copied into
every branch that jumps to it (a long block's case split is exponential otherwise). -/
elab "okp_jp" : tactic => okpJp none

/-- `okp_jp_with Q`: `okp_jp` with the invariant `Q` of the join point's arguments, which each jump
to it must prove and its body may assume. -/
elab "okp_jp_with " q:term : tactic => okpJp (some q)

open Lean Elab Tactic Meta in
/-- `okp_jump`: a jump `OkP (jp xs) P` to an abstract join point `jp` (a local): applies the join
point's hypothesis, its invariants left as goals (`True` closed). -/
elab "okp_jump" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    unless tgt.isAppOfArity ``OkP 3 do throwError "okp_jump: not an OkP goal"
    let f := (tgt.getArg! 1).consumeMData.headBeta.getAppFn
    unless f.isFVar do throwError "okp_jump: not a jump"
    for d in ← getLCtx do
      if d.isImplementationDetail || d.fvarId == f.fvarId! then continue
      unless d.type.containsFVar f.fvarId! do continue
      if let some gs ← observing? (g.apply d.toExpr) then
        let mut rest := #[]
        for g' in gs do
          if ← g'.isAssigned then continue
          let ty ← instantiateMVars (← g'.getType)
          if ty.isConstOf ``True then g'.assign (mkConst ``True.intro) else rest := rest.push g'
        replaceMainGoal rest.toList
        return
    throwError "okp_jump: no join point hypothesis"

open Lean Elab Tactic Meta in
/-- `okp_head`: on a goal `OkP m P`, `m` a beta-redex: reduced; `m` a `match`: split (only the head
`match`, never one deeper in the block). -/
elab "okp_head" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    unless tgt.isAppOfArity ``OkP 3 do throwError "okp_head: not an OkP goal"
    let m := (tgt.getArg! 1).consumeMData
    if m.isHeadBetaTarget then
      let g' ← g.replaceTargetDefEq
        (mkApp3 (mkConst ``OkP) (tgt.getArg! 0) m.headBeta (tgt.getArg! 2))
      replaceMainGoal [g']
    else if ← isMatcherApp m then
      evalTactic (← `(tactic| split))
    else throwError "okp_head: nothing to do"

/-- One step of taking a `do` block apart from the goal `OkP m P`. -/
macro "okp_step" : tactic => `(tactic| first
  | (with_reducible_and_instances apply OkP.pure)
  | (with_reducible_and_instances apply OkP.ok)
  | (with_reducible_and_instances exact OkP.evalError)
  | (with_reducible_and_instances exact OkP.nondet)
  | (with_reducible_and_instances exact OkP.error)
  | (with_reducible_and_instances apply OkP.bind; intro _ _)
  | (with_reducible_and_instances apply OkP.ite <;> intro _)
  | (with_reducible_and_instances apply OkP.map; intro _ _)
  | split
  | (dsimp only))

/-- `okp_step` with the join points of the block abstract (`okp_jp`): for long blocks. -/
macro "okpj_step" : tactic => `(tactic| first
  | (with_reducible_and_instances apply OkP.pure)
  | (with_reducible_and_instances apply OkP.ok)
  | (with_reducible_and_instances exact OkP.evalError)
  | (with_reducible_and_instances exact OkP.nondet)
  | (with_reducible_and_instances exact OkP.error)
  | (with_reducible_and_instances apply OkP.bind; intro _ _)
  | (with_reducible_and_instances apply OkP.ite <;> intro _)
  | (with_reducible_and_instances apply OkP.map; intro _ _)
  | okp_zeta
  | (okp_jp <;> intros)
  | okp_jump
  | okp_head)

/-- Takes a `do` block apart as far as it goes: the goals left are the `P x` of its results. -/
macro "okp" : tactic => `(tactic| repeat' okp_step)

/-- `okp` with the join points abstract (`okpj_step`). -/
macro "okpj" : tactic => `(tactic| repeat' okpj_step)

end WOps
end HraftCheck
end EtcdGrove
end Perennial
