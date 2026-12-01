/-
Lean-first (no Rocq counterpart).

# H2's refinement (#68): the binding's steps are monotone (helper sf, 2026-11-30)

What `tok_stable.law` rests on: every step of the binding but a `boot` (`State.step` of a report whose
event is not `boot`) only adds facts, votes, leaders and ready nodes, only raises the terms and the commit
indexes, a new leader of a node at least at the node's term, and only grows `chain` and `termLen`
(`StepMono`). `BMono` is the part `State.bind` gives (`bind_mono`), `step_mono` the whole step. Defs tier.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Step

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftSim

open HraftCheck
open github_com.hashicorp.raft.proto

variable {nd : Str}

theorem node_eq {ev : Event} {k : Str} (h : ev.node_ = .ok k) : k = ev.node := by
  unfold Event.node_ at h
  obtain ⟨_, _, h⟩ := ebind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  exact h.symm

/-! ## Lists set at a position -/

theorem setAt_len {α : Type} (a : List α) (k : Int) (v : α) : (setAt a k v).length = a.length := by
  unfold setAt; split <;> simp

theorem getBang_setAt_le (a : List Int) (k : Nat) (v : Int) (hv : a[k]! ≤ v) (j : Nat) :
    a[j]! ≤ (setAt a (k : Int) v)[j]! := by
  unfold setAt
  rw [if_neg (by omega)]
  simp only [Int.toNat_natCast]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases hj : k = j
  · subst hj
    by_cases hl : k < a.length
    · simp only [hl, if_true, Option.getD_some]
      simpa [List.getElem!_eq_getElem?_getD] using hv
    · simp [hl, List.getElem?_eq_none (by omega : a.length ≤ k)]
  · simp [hj]

/-- `l[j]!` of a member index. -/
theorem mem_of_getBang {α : Type} [Inhabited α] (l : List α) (j : Nat) (h : j < l.length) :
    l[j]! ∈ l := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem mem_setAdd_of (s : SSet) (x y : Str) (h : x ∈ s) : x ∈ setAdd s y := by
  unfold setAdd
  dsimp only
  split
  · exact h
  · rw [← List.take_append_drop ((s.takeWhile (fun z => strLess z y)).length) s] at h
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

theorem mem_votesAdd_of (s : List VoteRec) (v w : VoteRec) (h : w ∈ s) : w ∈ votesAdd s v := by
  unfold votesAdd; split
  · exact h
  · exact List.mem_append_left _ h

theorem mono_mem_leadersAdd (s : List LeaderRec) (l x : LeaderRec) (h : x ∈ leadersAdd s l) :
    x ∈ s ∨ x = l := by
  unfold leadersAdd at h; split at h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.mp h)

theorem mem_leadersAdd_of (s : List LeaderRec) (l x : LeaderRec) (h : x ∈ s) : x ∈ leadersAdd s l := by
  unfold leadersAdd; split
  · exact h
  · exact List.mem_append_left _ h

theorem idx_name {s : State} {n : Str} {k : Nat} (h : s.idx n = .ok k) : s.name k = n := by
  unfold State.idx State.pos at h
  unfold State.name
  split at h
  · rename_i k' hk'
    simp only at h
    rw [if_neg (by omega)] at h
    cases h
    obtain ⟨hlt, hkn, -⟩ := List.idxOf?_eq_some_iff.mp hk'
    simp only [Int.toNat_natCast]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact hkn
  · cases h

/-! ## The relation -/

/-- **What a binding step keeps** (`State.bind` of a report but `boot`): the configuration; the facts,
votes, leaders and ready nodes grow; the terms (same length) and the commit indexes rise; a new leader
record of a node is at least at its term. -/
structure BMonoW (s ns : State) : Prop where
  cfg : ns.cfg = s.cfg
  msgs : ∀ m ∈ s.msgs, m ∈ ns.msgs
  ctLen : ns.currentTerm.length = s.currentTerm.length
  ct : ∀ j : Nat, s.currentTerm[j]! ≤ ns.currentTerm[j]!
  ci : ∀ j : Nat, s.commitIndex[j]! ≤ ns.commitIndex[j]!
  ledSub : ∀ l ∈ s.leaders, l ∈ ns.leaders
  ledNew : ∀ l ∈ ns.leaders, l ∈ s.leaders ∨ s.currentTerm[posN s l.server]! ≤ l.term
  votes : ∀ v ∈ s.votes, v ∈ ns.votes
  ready : ∀ n ∈ s.ready, n ∈ ns.ready

/-- **What a binding step keeps** (`State.bind` of a report but `boot`): `BMonoW`, and the copies in
flight (`done`), which only `Replied` and `GC` write (helper cp, 2026-11-30); (helper bt) the ready nodes grow
at most by the reporting node `nd` (a not-ready node's first `log.store` or `boot`). -/
structure BMono (nd : Str) (s ns : State) : Prop extends BMonoW s ns where
  done : ns.done = s.done
  /-- (helper bt) only the reporting node `nd` may become ready -/
  rnew : ∀ x ∈ ns.ready, x ∈ s.ready ∨ x = nd

theorem BMonoW.trans {s s1 s2 : State} (h1 : BMonoW s s1) (h2 : BMonoW s1 s2) : BMonoW s s2 where
  cfg := h2.cfg.trans h1.cfg
  msgs := fun m h => h2.msgs m (h1.msgs m h)
  ctLen := h2.ctLen.trans h1.ctLen
  ct := fun j => Int.le_trans (h1.ct j) (h2.ct j)
  ci := fun j => Int.le_trans (h1.ci j) (h2.ci j)
  ledSub := fun l h => h2.ledSub l (h1.ledSub l h)
  ledNew := by
    intro l hl
    rcases h2.ledNew l hl with h | h
    · exact h1.ledNew l h
    · right
      have hp : posN s1 l.server = posN s l.server := by unfold posN State.pos; rw [h1.cfg]
      rw [hp] at h
      exact Int.le_trans (h1.ct _) h
  votes := fun v h => h2.votes v (h1.votes v h)
  ready := fun n h => h2.ready n (h1.ready n h)

/-- `BMonoW` of a step that leaves the configuration, terms, commit indexes, leaders, votes and ready
nodes and only adds facts. -/
theorem BMonoW.frame {s ns : State} (hcfg : ns.cfg = s.cfg) (hm : ∀ m ∈ s.msgs, m ∈ ns.msgs)
    (hct : ns.currentTerm = s.currentTerm) (hci : ns.commitIndex = s.commitIndex)
    (hl : ns.leaders = s.leaders) (hv : ns.votes = s.votes) (hr : ns.ready = s.ready) : BMonoW s ns where
  cfg := hcfg
  msgs := hm
  ctLen := by rw [hct]
  ct := fun j => by rw [hct]; exact Int.le_refl _
  ci := fun j => by rw [hci]; exact Int.le_refl _
  ledSub := fun l h => by rw [hl]; exact h
  ledNew := fun l h => by rw [hl] at h; exact Or.inl h
  votes := fun v h => by rw [hv]; exact h
  ready := fun n h => by rw [hr]; exact h

theorem BMono.refl (s : State) : BMono nd s s :=
  ⟨⟨rfl, fun _ h => h, rfl, fun _ => Int.le_refl _, fun _ => Int.le_refl _, fun _ h => h,
    fun _ h => Or.inl h, fun _ h => h, fun _ h => h⟩, rfl, fun _ h => Or.inl h⟩

theorem BMono.trans {s s1 s2 : State} (h1 : BMono nd s s1) (h2 : BMono nd s1 s2) : BMono nd s s2 :=
  ⟨h1.toBMonoW.trans h2.toBMonoW, h2.done.trans h1.done, fun x hx => by
    rcases h2.rnew x hx with h | h
    · exact h1.rnew x h
    · exact Or.inr h⟩

/-- A step that leaves the configuration, terms, commit indexes, leaders, votes and ready nodes and
only adds facts. -/
theorem BMono.frame {s ns : State} (hcfg : ns.cfg = s.cfg) (hm : ∀ m ∈ s.msgs, m ∈ ns.msgs)
    (hct : ns.currentTerm = s.currentTerm) (hci : ns.commitIndex = s.commitIndex)
    (hl : ns.leaders = s.leaders) (hv : ns.votes = s.votes) (hr : ns.ready = s.ready)
    (hd : ns.done = s.done) : BMono nd s ns :=
  ⟨BMonoW.frame hcfg hm hct hci hl hv hr, hd, fun _ h => Or.inl (by rw [hr] at h; exact h)⟩

theorem BMono.add (s : State) (f : Fact) : BMono nd s { s with msgs := factsAdd s.msgs f } :=
  BMono.frame rfl (fun m h => (mem_factsAdd _ _ _).2 (Or.inl h)) rfl rfl rfl rfl rfl rfl

/-- A commit index set at `k` to a value not below it. -/
theorem BMono.setCi {s ns : State} (h : BMono nd s ns) (k : Nat) (c : Int) (hc : ns.commitIndex[k]! ≤ c) :
    BMono nd s { ns with commitIndex := setInt ns.commitIndex k c } :=
  h.trans { cfg := rfl,
            msgs := fun _ h => h,
            ctLen := by simp [setInt, setAt_len],
            ct := fun _ => Int.le_refl _,
            ci := fun j => getBang_setAt_le _ k c hc j,
            ledSub := fun _ h => h,
            ledNew := fun _ h => Or.inl h,
            votes := fun _ h => h,
            ready := fun _ h => h, done := rfl, rnew := fun _ h => Or.inl h }

/-- `remember` sets only `undo`. -/
theorem BMono.remember {s ns : State} (h : BMono nd s ns) (k : Nat) (u : Undo) : BMono nd s (s.remember ns k u) :=
  h.trans (BMono.frame rfl (fun _ h => h) rfl rfl rfl rfl rfl rfl)

/-! ## The model's actions -/

theorem startElection_mono {s ns : State} {k : Nat} (h : s.startElection k = some ns) : BMono nd s ns := by
  unfold State.startElection at h
  split at h; · cases h
  split at h; · cases h
  cases h
  exact { cfg := rfl,
            msgs := fun m h => (mem_factsAdd _ _ _).2 (Or.inl h),
            ctLen := by simp [setInt, setAt_len],
          ct := fun j => getBang_setAt_le _ k _ (by omega) j,
            ci := fun _ => Int.le_refl _,
          ledSub := fun _ h => h,
            ledNew := fun _ h => Or.inl h,
            votes := fun _ h => h,
          ready := fun _ h => h, done := rfl, rnew := fun _ h => Or.inl h }

theorem adoptTerm_mono {s ns : State} {k : Nat} {t : Int} (h : s.adoptTerm k t = some ns) : BMono nd s ns := by
  unfold State.adoptTerm at h
  split at h; · cases h
  rename_i ht
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at ht
  dsimp only at h
  split at h; · cases h
  cases h
  exact { cfg := rfl,
            msgs := fun _ h => h,
            ctLen := by simp [setInt, setAt_len],
          ct := fun j => getBang_setAt_le _ k _ (by omega) j,
            ci := fun _ => Int.le_refl _,
          ledSub := fun _ h => h,
            ledNew := fun _ h => Or.inl h,
            votes := fun _ h => h,
          ready := fun _ h => h, done := rfl, rnew := fun _ h => Or.inl h }

theorem setVoteFor_mono {s ns : State} {k : Nat} {c : Str} (h : s.setVoteFor k c = some ns) :
    BMono nd s ns := by
  unfold State.setVoteFor at h
  split at h; · cases h
  split at h; · cases h
  cases h; exact BMono.frame rfl (fun _ h => h) rfl rfl rfl rfl rfl rfl

theorem setVoteTerm_mono {s ns : State} {k : Nat} (h : s.setVoteTerm k = some ns) : BMono nd s ns := by
  unfold State.setVoteTerm at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h
  exact { cfg := rfl,
            msgs := fun _ h => h,
            ctLen := rfl,
            ct := fun _ => Int.le_refl _,
            ci := fun _ => Int.le_refl _,
            ledSub := fun _ h => h,
            ledNew := fun _ h => Or.inl h,
            votes := fun v h => mem_votesAdd_of _ _ _ h,
            ready := fun _ h => h, done := rfl, rnew := fun _ h => Or.inl h }

theorem sendPreVote_mono {s ns : State} {k : Nat} (h : s.sendPreVote k = some ns) : BMono nd s ns := by
  unfold State.sendPreVote at h
  split at h; · cases h
  split at h; · cases h
  cases h; exact BMono.add _ _

theorem sendTimeoutNow_mono {s ns : State} {k : Nat} {j : Str} (h : s.sendTimeoutNow k j = some ns) :
    BMono nd s ns := by
  unfold State.sendTimeoutNow at h
  simp only at h
  split at h; · cases h
  split at h; · cases h
  cases h; exact BMono.add _ _

theorem timeoutNow_mono {s ns : State} {k : Nat} (h : s.timeoutNow k = some ns) : BMono nd s ns := by
  unfold State.timeoutNow at h
  simp only at h
  split at h; · cases h
  cases h; exact BMono.frame rfl (fun _ h => h) rfl rfl rfl rfl rfl rfl

theorem becomeLeader_mono {s ns : State} {n : Str} {k : Nat} (hk : s.idx n = .ok k)
    (h : s.becomeLeader k = some ns) : BMono nd s ns := by
  unfold State.becomeLeader at h
  split at h; · cases h
  split at h; · cases h
  cases h
  refine { cfg := rfl,
            msgs := fun _ h => h,
            ctLen := rfl,
            ct := fun _ => Int.le_refl _,
            ci := fun _ => Int.le_refl _,
            ledSub := fun l h => mem_leadersAdd_of _ _ _ h,
            ledNew := ?_,
            votes := fun _ h => h,
            ready := fun _ h => h, done := rfl, rnew := fun _ h => Or.inl h }
  intro l hl
  rcases mono_mem_leadersAdd _ _ _ hl with h | h
  · exact Or.inl h
  · right; subst h
    simp only
    rw [idx_name hk, posN_of_idx hk]
    exact Int.le_refl _

theorem leaderAppend_mono {s ns : State} {k : Nat} {es : List HraftCheck.Entry} (h : s.leaderAppend k es = some ns) :
    BMono nd s ns := by
  unfold State.leaderAppend at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h; exact BMono.frame rfl (fun _ h => h) rfl rfl rfl rfl rfl rfl

theorem compactLog_mono {s ns : State} {k : Nat} {b : Int} (h : s.compactLog k b = some ns) : BMono nd s ns := by
  unfold State.compactLog at h
  split at h; · cases h
  split at h; · cases h
  cases h; exact BMono.frame rfl (fun _ h => h) rfl rfl rfl rfl rfl rfl


/-! ## The binding's operations -/

/-- A commit index set at `k` from `s`'s, to a value not below it, over a successor keeping them. -/
theorem BMono.setCi' {s ns : State} (h : BMono nd s ns) (hci : ns.commitIndex = s.commitIndex) (k : Nat) (c : Int)
    (hc : s.commitIndex[k]! ≤ c) : BMono nd s { ns with commitIndex := setInt s.commitIndex k c } :=
  h.trans { cfg := rfl,
            msgs := fun _ h => h,
            ctLen := rfl,
            ct := fun _ => Int.le_refl _,
            ci := fun j => by rw [hci]; exact getBang_setAt_le _ k c hc j,
            ledSub := fun _ h => h,
            ledNew := fun _ h => Or.inl h,
            votes := fun _ h => h,
            ready := fun _ h => h, done := rfl, rnew := fun _ h => Or.inl h }

theorem imax_ge_left (a b : Int) : a ≤ imax a b := by unfold imax; split <;> omega

theorem setVoteForValue_mono {s ns : State} {k : Nat} {v : Scalar}
    (h : s.setVoteForValue k v = .ok (some ns)) : BMono nd s ns := by
  unfold State.setVoteForValue at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h)
  all_goals (first | (cases h; done) | skip)
  injection h with h
  exact setVoteFor_mono h

theorem mem_setAdd_cases (s : SSet) (x y : Str) (h : x ∈ setAdd s y) : x ∈ s ∨ x = y := by
  unfold setAdd at h
  dsimp only at h
  split at h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl (List.mem_of_mem_take h)
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inr h
      · exact Or.inl (List.mem_of_mem_drop h)

theorem BMono.setReady (s : State) (n : Str) : BMono n s { s with ready := setAdd s.ready n } :=
  { cfg := rfl,
    msgs := fun _ h => h,
    ctLen := rfl,
    ct := fun _ => Int.le_refl _,
    ci := fun _ => Int.le_refl _,
    ledSub := fun _ h => h,
    ledNew := fun _ h => Or.inl h,
    votes := fun _ h => h,
    ready := fun _ h => mem_setAdd_of _ _ _ h,
    done := rfl,
    rnew := fun x h => mem_setAdd_cases _ _ _ h }

syntax "mono_solve" : tactic
macro_rules
  | `(tactic| mono_solve) => `(tactic| first
    | exact BMono.refl _
    | exact BMono.add _ _
    | exact BMono.frame rfl (fun _ h => h) rfl rfl rfl rfl rfl rfl
    | exact BMono.frame rfl (fun m h => (mem_factsAdd _ _ _).2 (Or.inl h)) rfl rfl rfl rfl rfl rfl
    | exact startElection_mono (by assumption)
    | exact adoptTerm_mono (by assumption)
    | exact setVoteFor_mono (by assumption)
    | exact setVoteTerm_mono (by assumption)
    | exact sendPreVote_mono (by assumption)
    | exact sendTimeoutNow_mono (by assumption)
    | exact timeoutNow_mono (by assumption)
    | exact becomeLeader_mono (by assumption) (by assumption)
    | exact leaderAppend_mono (by assumption)
    | exact compactLog_mono (by assumption)
    | exact setVoteForValue_mono (by assumption)
    | exact sendAppendWithCommit_mono (by assumption)
    | exact BMono.setReady _ _
    | (refine witnesses_mono ?_ (by assumption); intro _ _ hw; exact storeEntries_mono hw)
    | (refine witnesses_mono ?_ (by assumption); intro _ _ hw; exact deleteSuffix_mono hw)
    | (refine BMono.remember ?_ _ _; mono_solve))

/-- Split a hypothesis `h : <binding op> = .ok _` into its cases; close the impossible ones. -/
syntax "mono_split" ident : tactic
macro_rules
  | `(tactic| mono_split $h) => `(tactic| (
    simp only [bind, Except.bind, pure, Except.pure] at $h:ident
    repeat' (split at $h:ident)
    all_goals (first | (cases $h:ident; done) | (cases $h:ident; mono_solve) |
      (injection $h:ident with h'; mono_solve) | skip)))

theorem stableSet_mono {s ns : State} {n : Str} {ev : Event} (h : s.stableSet n ev = .ok (some ns)) :
    BMono nd s ns := by
  unfold State.stableSet at h
  mono_split h

theorem role_mono {s ns : State} {n : Str} {ev : Event} (h : s.role_ n ev = .ok (some ns)) : BMono nd s ns := by
  unfold State.role_ State.becomeFollower State.becomeCandidate at h
  mono_split h

theorem return_mono {s ns : State} {ev : Event} (h : s.return_ ev = .ok (some ns)) : BMono nd s ns := by
  unfold State.return_ at h
  mono_split h

theorem storeEntries_mono {s ns : State} {k : Nat} {m : Fact} {q : Int}
    (h : s.storeEntries k m q = .ok (some ns)) : BMono nd s ns := by
  unfold State.storeEntries at h
  mono_split h

theorem deleteSuffix_mono {s ns : State} {k : Nat} {m : Fact} {q : Int}
    (h : s.deleteSuffix k m q = .ok (some ns)) : BMono nd s ns := by
  unfold State.deleteSuffix at h
  mono_split h

theorem sendAppendWithCommit_mono {s ns : State} {n j : Str} {r : Req}
    (h : s.sendAppendWithCommit n j r = .ok ns) : BMono nd s ns := by
  unfold State.sendAppendWithCommit at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h)
  all_goals (first | (cases h; done) | skip)
  · cases h; exact (BMono.add s _).setCi' rfl _ _ (imax_ge_left _ _)
  · cases h; exact BMono.add s _


theorem witnesses_mono {s r : State} {k : Nat} {what : String} {ok : Fact → EvalM Bool}
    {step : Fact → EvalM (Option State)} (hstep : ∀ m w, step m = .ok (some w) → BMono nd s w)
    (h : s.witnesses k what ok step = .ok (some r)) : BMono nd s r := by
  unfold State.witnesses at h
  suffices H : ∀ (l : List Fact) (acc res : Option State), (∀ w, acc = some w → BMono nd s w) →
      l.foldlM (fun (ns : Option State) m => do
        if !(← ok m) then return ns
        match ← step m with
        | none => return ns
        | some w =>
          match ns with
          | some ns =>
            if !(entriesEqual (ns.log[k]!) (w.log[k]!) && ns.confirmed[k]! == w.confirmed[k]!) then
              nondet what
            return some ns
          | none => return some w) acc = .ok res → ∀ w, res = some w → BMono nd s w by
    exact H _ _ _ (fun w hw => by cases hw) h r rfl
  intro l
  induction l with
  | nil => intro acc res hacc hf; simp only [List.foldlM_nil, pure, Except.pure] at hf; cases hf; exact hacc
  | cons x xs ih =>
    intro acc res hacc hf
    simp only [List.foldlM_cons, bind, Except.bind] at hf
    split at hf
    · cases hf
    · rename_i b hb
      refine ih b res ?_ hf
      intro w hw
      subst hw
      simp only [pure, Except.pure] at hb
      repeat' (split at hb)
      all_goals (first | (cases hb; done) | skip)
      all_goals (first | (cases hb; exact hacc _ rfl) | (cases hb; exact hstep _ _ (by assumption)) | skip)

theorem logStore_mono {s ns : State} {n : Str} {ev : Event} (h : s.logStore n ev = .ok (some ns)) :
    BMono n s ns := by
  unfold State.logStore at h
  mono_split h
  all_goals (cases h; refine BMono.remember ?_ _ _; refine witnesses_mono ?_ (by assumption); intro _ _ hw; exact storeEntries_mono hw)

/-! ### Through a computation, without unfolding its continuations -/

/-- Every result of `x` satisfies `P`. -/
def OkP {α : Type} (P : α → Prop) (x : EvalM α) : Prop := ∀ a, x = .ok a → P a

theorem okP_bind {α β : Type} {P : β → Prop} {x : EvalM α} {f : α → EvalM β}
    (h : ∀ a, x = .ok a → OkP P (f a)) : OkP P (x >>= f) := by
  intro b hb
  cases hx : x with
  | error e => rw [hx] at hb; cases hb
  | ok a => rw [hx] at hb; exact h a hx b hb

theorem okP_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : OkP P (pure a) := by
  intro b hb; cases hb; exact h

theorem okP_ite {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : EvalM α}
    (h1 : c → OkP P a) (h2 : ¬c → OkP P b) : OkP P (if c then a else b) := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

theorem okP_throw {α : Type} {P : α → Prop} {e : String} : OkP P (throw e : EvalM α) := by
  intro b hb; cases hb

theorem okP_error {α : Type} {P : α → Prop} {e : String} : OkP P (Except.error e : EvalM α) := by
  intro b hb; cases hb

/-- The successor of a binding operation, if any, is `BMono` from `s`. -/
def MonoR (nd : Str) (s : State) (o : Option State) : Prop := ∀ ns, o = some ns → BMono nd s ns

theorem monoR_none (s : State) : MonoR nd s none := fun _ h => by cases h

theorem monoR_some {s ns : State} (h : BMono nd s ns) : MonoR nd s (some ns) := fun _ e => by cases e; exact h

syntax "okp_step" : tactic
macro_rules
  | `(tactic| okp_step) => `(tactic| first
    | with_reducible exact okP_throw
    | with_reducible exact okP_error
    | (with_reducible apply okP_ite) <;> intro _
    | (with_reducible apply okP_bind); intro _ _
    | (with_reducible apply okP_pure)
    | with_reducible exact monoR_none _
    | ((with_reducible apply monoR_some); mono_solve)
    | (intro _ _; mono_solve)
    | extract_lets
    | split)

theorem okP_let {α β : Type} {P : β → Prop} {v : α} {b : α → EvalM β} (h : ∀ x, x = v → OkP P (b x)) :
    OkP P (let x := v; b x) := h v rfl

theorem okP_nondet {α β : Type} {P : β → Prop} {w : String} {f : α → EvalM β} : OkP P (nondet w >>= f) := by
  intro a ha; cases ha

theorem logDelete_mono {s ns : State} {n : Str} {ev : Event} (h : s.logDelete n ev = .ok (some ns)) :
    BMono nd s ns := by
  suffices H : OkP (MonoR nd s) (s.logDelete n ev) from H _ h ns rfl
  unfold State.logDelete
  apply okP_ite
  · intro _; exact okP_pure (monoR_none s)
  intro _
  apply okP_bind; intro k hk
  apply okP_bind; intro l1 _
  extract_lets j4 src j3 j2 o1 j1 c1
  have H4 : ∀ o c, MonoR nd s o → OkP (MonoR nd s) (j4 () o c) := by
    intro o c ho; simp only [j4]
    apply okP_ite
    · intro _; exact okP_nondet
    · intro _; exact okP_pure ho
  have H3 : ∀ o c, MonoR nd s o → OkP (MonoR nd s) (j3 () o c) := by
    intro o c ho; simp only [j3]
    apply okP_bind; intro l4 _
    apply okP_ite
    · intro _
      apply okP_bind; intro from_ _
      apply okP_bind; intro ds hds
      split
      · apply okP_bind; intro suf _
        refine H4 _ _ ?_
        exact monoR_some ((witnesses_mono (fun _ _ hw => deleteSuffix_mono hw) hds).remember k _)
      · exact H4 _ _ ho
    · intro _; exact H4 _ _ ho
  have H2 : ∀ o c, MonoR nd s o → OkP (MonoR nd s) (j2 () o c) := by
    intro o c ho; simp only [j2]
    apply okP_bind; intro l3 _
    apply okP_ite
    · intro _
      apply okP_bind; intro t _
      split
      · rename_i w hw
        exact H3 _ _ (monoR_some ((compactLog_mono hw).remember k _))
      · exact H3 _ _ ho
    · intro _; exact H3 _ _ ho
  have H1 : ∀ o c, MonoR nd s o → OkP (MonoR nd s) (j1 () o c) := by
    intro o c ho; simp only [j1]
    apply okP_bind; intro l2 _
    apply okP_ite
    · intro _; exact H2 _ _ (monoR_some (BMono.refl s))
    · intro _; exact H2 _ _ ho
  apply okP_ite
  · intro _; exact H1 _ _ (by simp only [o1]; exact monoR_some (BMono.refl s))
  · intro _; exact H1 _ _ (monoR_none s)

theorem commitMove_mono {s ns r : State} {k : Nat} {ev : Event} (hns : BMono nd s ns)
    (hci : ns.commitIndex = s.commitIndex) (h : s.commitMove ns k ev = .ok (some r)) : BMono nd s r := by
  unfold State.commitMove State.moved State.lateCommit at h
  cases hc : ev.commit_ with
  | error e => simp [hc, bind, Except.bind] at h
  | ok c =>
    simp only [hc, bind, Except.bind, pure, Except.pure] at h
    by_cases hgt : c > s.commitIndex[k]!
    · simp only [hgt, decide_true, ↓reduceIte] at h
      cases hl : s.ledCommit k c with
      | error e => simp [hl] at h
      | ok b =>
        cases b
        · simp [hl] at h
        · simp only [hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at h
          subst h
          exact hns.setCi' hci k c (by omega)
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at h
      subst h; exact hns

theorem send_mono {s ns : State} {n : Str} {ev : Event} (h : s.send n ev = .ok (some ns)) : BMono nd s ns := by
  suffices H : OkP (MonoR nd s) (s.send n ev) from H _ h ns rfl
  unfold State.send
  repeat' okp_step
  all_goals (apply monoR_some; exact sendAppendWithCommit_mono (by assumption))

theorem BMono.of_fields {s X : State} (hcfg : X.cfg = s.cfg) (hm : ∀ m ∈ s.msgs, m ∈ X.msgs)
    (hct : X.currentTerm = s.currentTerm) (hci : ∀ j : Nat, s.commitIndex[j]! ≤ X.commitIndex[j]!)
    (hl : X.leaders = s.leaders) (hv : X.votes = s.votes) (hr : X.ready = s.ready)
    (hd : X.done = s.done) : BMono nd s X :=
  (BMono.frame (ns := { X with commitIndex := s.commitIndex }) hcfg hm hct rfl hl hv hr hd).trans
    { cfg := rfl,
      msgs := fun _ h => h,
      ctLen := rfl,
      ct := fun _ => Int.le_refl _,
      ci := hci,
      ledSub := fun _ h => h,
      ledNew := fun _ h => Or.inl h,
      votes := fun _ h => h,
      ready := fun _ h => h, done := rfl, rnew := fun _ h => Or.inl h }

theorem moved_le {s : State} {k : Nat} {ev : Event} {b : Bool} {c : Int} (hm : s.moved k ev = .ok b)
    (hb : ¬ (!b) = true) (hc : ev.commit_ = .ok c) : s.commitIndex[k]! ≤ c := by
  unfold State.moved at hm
  rw [hc] at hm
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hm
  subst hm
  apply Classical.byContradiction; intro hlt
  apply hb
  rw [show decide (c > s.commitIndex[k]!) = false from decide_eq_false (by omega)]
  rfl

theorem okP_commitMove {s ns : State} {k : Nat} {ev : Event} (hns : BMono nd s ns)
    (hci : ns.commitIndex = s.commitIndex) : OkP (MonoR nd s) (s.commitMove ns k ev) :=
  fun _ h r e => by subst e; exact commitMove_mono hns hci h

theorem okP_lateCommit {s ns : State} {k : Nat} {c : Int} (hns : BMono nd s ns)
    (hci : ns.commitIndex = s.commitIndex) (hc : s.commitIndex[k]! ≤ c) :
    OkP (MonoR nd s) (s.lateCommit ns k c) := by
  intro o h r e; subst e
  unfold State.lateCommit at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact hns.setCi' hci k c hc

/-- Close a successor built from `s` field by field. -/
syntax "mono_fields" : tactic
macro_rules
  | `(tactic| mono_fields) => `(tactic| (
    apply BMono.of_fields <;>
      first
      | rfl
      | (intro _ hm; first | exact hm | exact (mem_factsAdd _ _ _).2 (Or.inl hm))
      | (intro j; exact Int.le_refl _)
      | (intro j; exact getBang_setAt_le _ _ _ (by omega) j)
      | (intro j; exact getBang_setAt_le _ _ _ (moved_le (by assumption) (by assumption) (by assumption)) j)))

theorem seeCommit_mono {s r : State} {k : Nat} {c : Int} (h : s.seeCommit s k c = .ok (some r)) : BMono nd s r := by
  suffices H : OkP (MonoR nd s) (s.seeCommit s k c) from H _ h r rfl
  unfold State.seeCommit
  repeat' okp_step
  all_goals (apply monoR_some; mono_fields)

theorem seeCommit_set {s ns : State} {k : Nat} {c : Int} (h : s.seeCommit s k c = .ok (some ns)) {X : State}
    (hX : BMono nd ns X) : BMono nd s X := (seeCommit_mono h).trans hX

theorem fsmApply_mono {s ns : State} {n : Str} {ev : Event} (h : s.fsmApply n ev = .ok (some ns)) :
    BMono nd s ns := by
  suffices H : OkP (MonoR nd s) (s.fsmApply n ev) from H _ h ns rfl
  unfold State.fsmApply
  repeat' okp_step
  all_goals (apply monoR_some; exact seeCommit_set (by assumption) (BMono.frame (by rfl) (by intro _ h; exact h) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)))

theorem reply_mono {s ns : State} {n : Str} {ev : Event} (h : s.reply n ev = .ok (some ns)) : BMono nd s ns := by
  suffices H : OkP (MonoR nd s) (s.reply n ev) from H _ h ns rfl
  unfold State.reply
  repeat' okp_step
  all_goals try dsimp (config := { zeta := false }) only
  all_goals first
    | exact okP_commitMove (BMono.refl s) rfl
    | exact okP_commitMove (BMono.add s _) rfl
    | exact okP_commitMove (by mono_fields) rfl
    | exact okP_lateCommit (by mono_fields) rfl (moved_le (by assumption) (by assumption) (by assumption))
    | (apply monoR_some; refine BMono.setCi' ?_ rfl _ _ ?_
       · mono_fields
       · exact moved_le (by assumption) (by assumption) (by assumption))
    | (apply monoR_some; mono_fields)
    | skip

theorem installSnapshot_mono {s ns : State} {k : Nat} {m : Fact} (h : s.installSnapshot k m = .ok (some ns)) :
    BMono nd s ns := by
  suffices H : OkP (MonoR nd s) (s.installSnapshot k m) from H _ h ns rfl
  unfold State.installSnapshot
  repeat' okp_step
  all_goals (apply monoR_some; mono_fields)

theorem snapStore_mono {s ns : State} {n : Str} {ev : Event} (h : s.snapStore n ev = .ok (some ns)) :
    BMono nd s ns := by
  suffices H : OkP (MonoR nd s) (s.snapStore n ev) from H _ h ns rfl
  unfold State.snapStore
  repeat' okp_step
  all_goals (apply monoR_some; refine BMono.remember ?_ _ _)
  all_goals first
    | mono_fields
    | exact installSnapshot_mono (by assumption)
    | (rename_i hpure; simp only [pure, Except.pure, Except.ok.injEq] at hpure; subst hpure;
       first | mono_fields | exact installSnapshot_mono (by assumption))
    | exact seeCommit_set (by assumption) (BMono.frame (by rfl) (by intro _ h; exact h) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl))
    | skip

theorem okP_of {s : State} {x : EvalM (Option State)} (H : ∀ r, x = .ok (some r) → BMono nd s r) :
    OkP (MonoR nd s) x := fun _ h r e => by subst e; exact H r h

theorem e_eq {ev : Event} {e : Str} (h : ev.e_ = .ok e) : e = ev.e := by
  unfold Event.e_ at h
  obtain ⟨_, _, h⟩ := ebind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  exact h.symm

theorem has_false_of_not_mem {s : SSet} {n : Str} (h : n ∉ s) : s.has n = false := by
  cases hh : s.has n with
  | false => rfl
  | true => exact absurd (by simpa [SSet.has] using hh) h

/-- (helper bt) **A first `boot`** (of a node not ready) is monotone: it only makes the node ready. -/
theorem boot_mono {s ns : State} {n : Str} {ev : Event} (hnr : n ∉ s.ready)
    (h : s.boot n ev = .ok (some ns)) : BMono n s ns := by
  unfold State.boot at h
  rw [has_false_of_not_mem hnr] at h
  simp only [Bool.not_false, ↓reduceIte] at h
  obtain ⟨li, _, h⟩ := ebind_ok h
  obtain ⟨li2, _, h⟩ := ebind_ok h
  have hfin : ∀ X : SSet, X = (if li ≥ 1 then setAdd s.ready n else s.ready) →
      BMono n s { s with ready := X } := by
    intro X hX
    subst hX
    split
    · exact BMono.setReady s n
    · exact BMono.frame rfl (fun _ h => h) rfl rfl rfl rfl rfl rfl
  split at h
  · obtain ⟨k, _, h⟩ := ebind_ok h
    obtain ⟨b, _, h⟩ := ebind_ok h
    split at h
    · simp [pure, Except.pure] at h
    · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, bind, Except.bind] at h
      subst h
      exact hfin _ rfl
  · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
    subst h
    exact hfin _ rfl

/-- **`State.bind` of a report but a ready node's `boot` is monotone**, its new ready nodes the reporting
node's (helper bt: a first `boot` too). -/
theorem bind_mono {s ns : State} {ev : Event} (hne : ev.e ≠ go!"boot" ∨ ev.node ∉ s.ready)
    (h : s.bind ev = .ok (some ns)) : BMono ev.node s ns := by
  suffices H : OkP (MonoR ev.node s) (s.bind ev) from H _ h ns rfl
  unfold State.bind
  apply okP_bind; intro e he
  by_cases hb : (e == go!"boot") = true
  · have hnr : ev.node ∉ s.ready := hne.resolve_left (by rw [← e_eq he]; simpa using hb)
    simp only [hb, ↓reduceIte]
    apply okP_bind; intro a ha
    obtain rfl := node_eq ha
    intro r hr ns' e'
    subst e'
    cases hbt : s.boot ev.node ev with
    | error x => simp [hbt, bind, Except.bind] at hr
    | ok o =>
      simp [hbt, bind, Except.bind, pure, Except.pure] at hr
      subst hr
      exact boot_mono hnr hbt
  have hb' : (e == go!"boot") = false := by simpa using hb
  simp only [hb', Bool.false_eq_true, ↓reduceIte]
  repeat' okp_step
  all_goals first
    | exact okP_of (fun _ h => stableSet_mono h)
    | (obtain rfl := node_eq (by assumption); exact okP_of (fun _ h => logStore_mono h))
    | exact okP_of (fun _ h => logDelete_mono h)
    | exact okP_of (fun _ h => role_mono h)
    | exact okP_of (fun _ h => send_mono h)
    | exact okP_of (fun _ h => reply_mono h)
    | exact okP_of (fun _ h => return_mono h)
    | exact okP_of (fun _ h => fsmApply_mono h)
    | exact okP_of (fun _ h => snapStore_mono h)

/-! ## The whole step -/

/-- **What a step keeps** (`State.step` of a report but `boot`): `BMono`, `chain` and `termLen` grow. -/
structure StepMono (s s' : State) : Prop where
  b : BMonoW s s'
  chain : s.chain.length ≤ s'.chain.length
  termLen : TLGrows s.termLen s'.termLen

theorem trackOut_eq {s ns out : State} {rec_ : CommitRec} {k : Nat} {newC : List HraftCheck.Entry}
    (h : s.trackOut ns rec_ k newC = .ok out) :
    out.cfg = ns.cfg ∧ out.msgs = ns.msgs ∧ out.currentTerm = ns.currentTerm ∧
      out.commitIndex = ns.commitIndex ∧ out.leaders = ns.leaders ∧ out.votes = ns.votes ∧
      out.ready = ns.ready ∧ s.chain.length ≤ out.chain.length ∧ TLGrows s.termLen out.termLen := by
  unfold State.trackOut at h
  simp only at h
  have hch : ∀ X : State, X.chain = (if (decide (rec_.c > 0) && decide (newC.length > s.chain.length)) = true
      then newC else s.chain) → s.chain.length ≤ X.chain.length := by
    intro X hX; rw [hX]; split
    · rename_i hc; simp at hc; omega
    · exact Nat.le_refl _
  split at h
  · obtain ⟨old, hold, h⟩ := ebind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hch _ rfl, termFn_with_grows _ _ _ ?_⟩
    intro q hq
    have hold' : old = q.2 := by
      split at hold
      · unfold TermFn.get at hold; rw [hq] at hold; cases hold; rfl
      · rename_i hh
        exfalso
        have : s.termLen.has rec_.t = true := by
          unfold TermFn.has; rw [List.any_eq_true]
          exact ⟨q, List.mem_of_find?_eq_some hq, by simpa using List.find?_some hq⟩
        rw [this] at hh; exact hh rfl
    subst hold'; unfold imax; split <;> omega
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hch _ rfl, TLGrows.refl _⟩

theorem track_eq {s ns out : State} {n : Str} {ev : Event} (h : s.track ns n ev = .ok out) :
    out.cfg = ns.cfg ∧ out.msgs = ns.msgs ∧ out.currentTerm = ns.currentTerm ∧
      out.commitIndex = ns.commitIndex ∧ out.leaders = ns.leaders ∧ out.votes = ns.votes ∧
      out.ready = ns.ready ∧ s.chain.length ≤ out.chain.length ∧ TLGrows s.termLen out.termLen := by
  unfold State.track at h
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨o, ho, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := trackOut_eq ho
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩

theorem replied_eq {s ns out : State} {ev : Event} (h : s.replied ns ev = .ok out) :
    BMonoW ns out ∧ out.chain = ns.chain ∧ out.termLen = ns.termLen ∧ out.ready = ns.ready := by
  unfold State.replied at h
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨BMonoW.frame rfl (fun _ h => h) rfl rfl rfl rfl rfl, rfl, rfl, rfl⟩

/-- **A step but a ready node's `boot` is monotone**, its new ready nodes the reporting node's (helper bt). -/
theorem step_mono' {s s' : State} {ev : Event} {notes : SSet} (hne : ev.e ≠ go!"boot" ∨ ev.node ∉ s.ready)
    (h : s.step ev = .ok (some (s', notes))) :
    StepMono s s' ∧ ∀ x ∈ s'.ready, x ∈ s.ready ∨ x = ev.node := by
  unfold State.step at h
  obtain ⟨e0, _, h⟩ := ebind_ok h
  split at h
  · cases h
  obtain ⟨ob, hb, h⟩ := ebind_ok h
  split at h
  · cases h
  rename_i ns
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨ns1, hr, h⟩ := ebind_ok h
  obtain ⟨ns2, ht, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  obtain ⟨_, _, h⟩ := ebind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  have hB := bind_mono hne hb
  obtain ⟨hR, hRch, hRtl, hRr⟩ := replied_eq hr
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := track_eq ht
  have hT : BMonoW ns1 ns2 := BMonoW.frame t1 (fun m h => by rw [t2]; exact h) t3 t4 t5 t6 t7
  refine ⟨⟨(hB.toBMonoW.trans hR).trans (hT.trans (BMonoW.frame rfl (fun _ h => h) rfl rfl rfl rfl rfl)), t8, t9⟩, ?_⟩
  intro x hx
  rw [t7, hRr] at hx
  exact hB.rnew x hx

/-- **A step but `boot` is monotone.** -/
theorem step_mono {s s' : State} {ev : Event} {notes : SSet} (hne : ev.e ≠ go!"boot" ∨ ev.node ∉ s.ready)
    (h : s.step ev = .ok (some (s', notes))) : StepMono s s' := (step_mono' hne h).1

/-! ## The tokens are stable -/

theorem over_mono {s s' : State} (h : BMonoW s s') {t : Int} (ho : s.over t = true) : s'.over t = true := by
  unfold State.over at *
  rw [List.all_eq_true] at *
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hk' : k < s.currentTerm.length := by rw [← h.ctLen]; exact hk
  have h1 := ho _ (List.getElem_mem hk')
  have h2 := h.ct k
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk', List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem hk] at h2
  simp only [Option.getD_some] at h2
  simp only [decide_eq_true_eq] at h1 ⊢
  omega

theorem RecI.step {s s' : State} (h : StepMono s s') {t c : Int} (hr : RecI s t c) : RecI s' t c :=
  hr.grow h.chain h.termLen

theorem posN_mono {s s' : State} (h : BMonoW s s') (n : Str) : posN s' n = posN s n := by
  unfold posN State.pos; rw [h.cfg]

/-- **A token's meaning survives a step but `boot`.** -/
theorem tokOk_step {s s' : State} (h : StepMono s s') (t : Tok) (ht : TokOk s t) : TokOk s' t := by
  have hb := h.b
  cases t with
  | term n x =>
    show s'.currentTerm[posN s' n]! ≥ x
    have : s.currentTerm[posN s n]! ≥ x := ht
    rw [posN_mono hb]; have := hb.ct (posN s n); omega
  | leader n T => exact hb.ledSub _ ht
  | vote j T c => exact hb.votes _ ht
  | ready n => exact hb.ready _ ht
  | cidx n c =>
    show s'.commitIndex[posN s' n]! ≥ c
    have : s.commitIndex[posN s n]! ≥ c := ht
    rw [posN_mono hb]; have := hb.ci (posN s n); omega
  | recd T c =>
    rcases ht with ho | hr
    · exact Or.inl (over_mono hb ho)
    · exact Or.inr (hr.step h)
  | reci T c => exact RecI.step h ht
  | fact m =>
    unfold TokOk at ht ⊢
    by_cases h1 : m.type = go!"vote"
    · simp only [h1, ↓reduceIte] at ht ⊢
      rcases ht with hm | ho
      · exact Or.inl (hb.msgs _ hm)
      · exact Or.inr (over_mono hb ho)
    by_cases h2 : m.type = go!"timeoutnow"
    · simp +decide only [h2, ↓reduceIte] at ht ⊢
      exact hb.msgs _ ht
    by_cases h3 : m.type = go!"grant"
    · simp +decide only [h3, ↓reduceIte] at ht ⊢
      rw [posN_mono hb]
      rcases ht with hm | ho
      · exact Or.inl (hb.msgs _ hm)
      · right; have := hb.ct (posN s m.dst); omega
    by_cases h4 : m.type = go!"pregrant"
    · simp +decide only [h4, ↓reduceIte] at ht ⊢
      rw [posN_mono hb]
      rcases ht with hm | ho
      · exact Or.inl (hb.msgs _ hm)
      · right; have := hb.ct (posN s m.dst); omega
    by_cases h5 : m.type = go!"ack"
    · simp +decide only [h5, ↓reduceIte] at ht ⊢
      rw [posN_mono hb]
      obtain ⟨hL, ht⟩ := ht
      refine ⟨hb.ledSub _ hL, ?_⟩
      rcases ht with ⟨a, ha, h6⟩ | ⟨d1, d2, d3, d4⟩
      · exact Or.inl ⟨a, hb.msgs _ ha, h6⟩
      · right
        have e1 := hb.ct (posN s m.dst)
        have e2 := hb.ci (posN s m.dst)
        refine ⟨by omega, by omega, (d3.mono_t e1).step h, ?_⟩
        intro l hl hs hge
        rcases hb.ledNew l hl with hl' | hl'
        · rcases d4 l hl' hs hge with ho | hr
          · exact Or.inl (over_mono hb ho)
          · exact Or.inr (hr.step h)
        · right
          rw [hs] at hl'
          exact (d3.mono_t hl').step h
    by_cases h6 : m.type = go!"prevote"
    · simp +decide only [h6, ↓reduceIte] at ht ⊢
      rw [posN_mono hb]
      rcases ht with hm | ho
      · exact Or.inl (hb.msgs _ hm)
      · right; have := hb.ct (posN s m.src); omega
    · simp +decide only [h1, h2, h3, h4, h5, h6, ↓reduceIte] at ht

/-- **`tok_stable.law` holds** (`Proto/Defs.lean`'s statement): `GC` keeps every token (`tokOk_gc`) and so
does every step but `boot` (`step_mono`, `tokOk_step`). -/
theorem tok_stable_holds (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (ev : Event) (S' : State)
    (t : Tok) (hS : Sim cfg S σ V) (hP : PInv σ) (hne : ev.e ≠ go!"boot" ∨ ev.node ∉ S.ready)
    (hT : Takes S ev S') (ht : TokOk S t) : TokOk S' t := by
  obtain ⟨c, hn, hd, hc⟩ := hT
  obtain ⟨S₁, hg, hstar, -⟩ := gcLoop_ok_of (gcFuel S) S (by unfold gcFuel; omega) (named_of_sim hS hP)
    (violated_nil hS)
  have ht1 := (gcStar_props hstar (named_of_sim hS hP)).2.1 cfg σ V hS hP t ht
  have hr1 : S₁.ready = S.ready := by
    obtain ⟨l, ms, d, he⟩ := (gcStar_props hstar (named_of_sim hS hP)).2.2.1; rw [he]
  have hne1 : ev.e ≠ go!"boot" ∨ ev.node ∉ S₁.ready := by rw [hr1]; exact hne
  unfold Checker.next at hn
  simp only [hg, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte] at hn
  cases hs : S₁.step ev with
  | error e => rw [hs] at hn; cases hn
  | ok r =>
    rw [hs] at hn
    rcases r with _ | ⟨ns, notes⟩
    · simp only [Except.ok.injEq] at hn; subst hn; cases hd
    · simp only at hn
      split at hn
      · simp only [Except.ok.injEq] at hn; subst hn; cases hd
      · simp only [Except.ok.injEq] at hn; subst hn
        subst hc
        exact tokOk_step (step_mono hne1 hs) t ht1

/-- (helper bt) **A take but a ready node's `boot` makes only the reporting node ready** (`ready_step.law`,
`Proto/Defs.lean`): `GC` keeps `ready`, the step adds at most `ev.node` (`step_mono'`). -/
theorem ready_step_holds (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (ev : Event) (S' : State)
    (hS : Sim cfg S σ V) (hP : PInv σ) (hne : ev.e ≠ go!"boot" ∨ ev.node ∉ S.ready)
    (hT : Takes S ev S') : ∀ x ∈ S'.ready, x ∈ S.ready ∨ x = ev.node := by
  obtain ⟨c, hn, hd, hc⟩ := hT
  obtain ⟨S₁, hg, hstar, -⟩ := gcLoop_ok_of (gcFuel S) S (by unfold gcFuel; omega) (named_of_sim hS hP)
    (violated_nil hS)
  have hr1 : S₁.ready = S.ready := by
    obtain ⟨l, ms, d, he⟩ := (gcStar_props hstar (named_of_sim hS hP)).2.2.1; rw [he]
  have hne1 : ev.e ≠ go!"boot" ∨ ev.node ∉ S₁.ready := by rw [hr1]; exact hne
  unfold Checker.next at hn
  simp only [hg, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte] at hn
  cases hs : S₁.step ev with
  | error e => rw [hs] at hn; cases hn
  | ok r =>
    rw [hs] at hn
    rcases r with _ | ⟨ns, notes⟩
    · simp only [Except.ok.injEq] at hn; subst hn; cases hd
    · simp only at hn
      split at hn
      · simp only [Except.ok.injEq] at hn; subst hn; cases hd
      · simp only [Except.ok.injEq] at hn; subst hn
        subst hc
        rw [← hr1]
        exact (step_mono' hne1 hs).2

end HraftSim
end EtcdGrove
end Perennial
