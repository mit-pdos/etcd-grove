/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): the binding's actions within budget
(`ActionWithin State.<act>`, `ReturnWithin`), each from `OkP`'s decomposition of its `do` block and
the laws of the helpers (`Within/Raft.lean`, `Within/Helpers.lean`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.OkP

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

namespace Perennial
namespace EtcdGrove
namespace HraftCheck
namespace WOps

variable {b : Nat} {s : State}

theorem return_ok (hs : s.Within b) (ev : Event) : OkP (s.return_ ev) (SuccIn b) := by
  unfold State.return_
  okp
  all_goals first
    | with_reducible exact SuccIn.none b
    | with_reducible exact SuccIn.some hs

theorem role_ok (hs : s.Within b) (n : Str) (ev : Event) : OkP (s.role_ n ev) (SuccIn (b + 1)) := by
  unfold State.role_
  okp
  all_goals first
    | with_reducible exact SuccIn.none _
    | with_reducible exact SuccIn.some (hs.mono (by omega))
    | with_reducible exact SuccIn.some ((becomeFollower_within hs _).mono (by omega))
    | with_reducible exact SuccIn.some ((becomeCandidate_within hs _).mono (by omega))
    | with_reducible exact fun s' h => (timeoutNow_within hs h).mono (by omega)
    | with_reducible exact fun s' h => becomeLeader_within hs h

theorem setVoteForValue_ok (hs : s.Within b) (k : Nat) (v : Scalar) :
    OkP (s.setVoteForValue k v) (SuccIn b) := by
  unfold State.setVoteForValue
  okp
  all_goals first
    | with_reducible exact SuccIn.none _
    | with_reducible exact fun s' h => setVoteFor_within hs h

theorem pure_inj {α : Type} {x y : α} (h : (Pure.pure x : EvalM α) = .ok y) : x = y := by
  cases h; rfl

theorem pure_some {α : Type} {x : α} {y : α} (h : (Pure.pure (some x) : EvalM (Option α)) = .ok (some y)) :
    x = y := by cases h; rfl

theorem pure_none {α : Type} {y : α} (h : (Pure.pure none : EvalM (Option α)) = .ok (some y)) : False := by
  cases h

/-- `Remember`'s successor of a successor within budget. -/
theorem remember_succ {B : Nat} {ns : State} {k : Nat} (hs : s.Within b) (hb : b ≤ B)
    (hns : ns.Within B) : SuccIn B (some (s.remember ns k (s.pre k))) :=
  SuccIn.some (remember_within hs hns hb ((pre_ok hs k).mono hb))

theorem stableSet_ok (hs : s.Within b) (n : Str) (ev : Event) :
    OkP (s.stableSet n ev) (SuccIn (b + 1)) := by
  unfold State.stableSet
  split
  · exact OkP.pure (SuccIn.some (hs.mono (by omega)))
  okp
  all_goals (try exact SuccIn.none _)
  all_goals rename_i ns ha
  all_goals first
    | exact (pure_none ha).elim
    | (cases pure_some ha; exact remember_succ (B := b + 1) hs (by omega) (hs.mono (by omega)))
    | exact remember_succ (B := b + 1) hs (by omega) (startElection_within hs (pure_inj ha))
    | exact remember_succ (B := b + 1) hs (by omega) ((adoptTerm_within hs (pure_inj ha)).mono (by omega))
    | exact remember_succ (B := b + 1) hs (by omega) (setVoteTerm_within hs (pure_inj ha))
    | exact remember_succ (B := b + 1) hs (by omega) ((((setVoteForValue_ok hs _ _).of ha) _ rfl).mono (by omega))

/-! ## The report's numbers by field -/

theorem NumsOk.commit {ev : Event} (he : ev.NumsOk) : numOk ev.commit := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem NumsOk.index {ev : Event} (he : ev.NumsOk) : numOk ev.index := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem NumsOk.req {ev : Event} (he : ev.NumsOk) : ev.req.NumsOk := he.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem NumsOk.to {ev : Event} (he : ev.NumsOk) : numOk ev.to := he.2.2.2.2.2.2.2.2.2.2.2.1
theorem NumsOk.frm {ev : Event} (he : ev.NumsOk) : numOk ev.frm := he.2.2.2.2.2.2.2.2.2.2.1
theorem NumsOk.term {ev : Event} (he : ev.NumsOk) : numOk ev.term := he.1
theorem ReqNumsOk.term {r : Req} (h : r.NumsOk) : numOk r.term := h.1
theorem ReqNumsOk.prevLogIndex {r : Req} (h : r.NumsOk) : numOk r.prevLogIndex := h.2.2.2.1
theorem ReqNumsOk.index {r : Req} (h : r.NumsOk) : numOk r.index := h.2.2.2.2.2.2.2.1
theorem ReqNumsOk.commit {r : Req} (h : r.NumsOk) : numOk r.commit := h.2.2.2.2.2.2.1

theorem weight_ge (ev : Event) : 2 ≤ ev.weight := by unfold Event.weight; omega

/-! ## `FsmApply` -/

theorem fsmApply_ok (hs : s.Within b) {ev : Event} (he : ev.NumsOk) (n : Str) :
    OkP (s.fsmApply n ev) (SuccIn (b + ev.weight)) := by
  have hw := weight_ge ev
  unfold State.fsmApply
  okp
  all_goals (try exact SuccIn.none _)
  · exact SuccIn.some (hs.mono (by omega))
  all_goals (
    have hq := Event.index__eq ‹ev.index_ = .ok _›
    have hc := Event.commit__eq ‹ev.commit_ = .ok _›
    subst hq hc
    have hns := (seeCommit_within (B := b + ev.weight) (hs.mono (by omega)) hs (by omega)
      (numOk_in (NumsOk.commit he)) ‹s.seeCommit s _ _ = .ok (some _)›)
    refine SuccIn.some ?_
    within_parts hns
    exact setAt_P (fun y hy => (hs.lastApplied y hy).mono (by omega)) (numOk_in (NumsOk.index he)))

/-! ## `Reply` -/

theorem setInt_P {P : Int → Prop} {l : List Int} {k v : Int} (hl : ∀ y ∈ l, P y) (hv : P v) :
    ∀ y ∈ setInt l k v, P y := setAt_P hl hv

theorem factsHas_nn {l : List Fact} {m : Fact} (h : ¬(!factsHas l m) = true) : factsHas l m = true := by
  revert h; cases factsHas l m <;> simp

theorem commitMove_okp {B : Nat} {ns : State} {k : Nat} {ev : Event} (hs : s.Within b) (hb : b ≤ B)
    (he : ev.NumsOk) (hns : ns.Within B) : OkP (s.commitMove ns k ev) (SuccIn B) :=
  fun _ hx _ h' => commitMove_within hns hs hb he (h' ▸ hx)

theorem lateCommit_okp {B : Nat} {ns : State} {k : Nat} {c : Int} (hs : s.Within b) (hb : b ≤ B)
    (hc : numIn B c) (hns : ns.Within B) : OkP (s.lateCommit ns k c) (SuccIn B) :=
  fun _ hx _ h' => lateCommit_within hns hs hb hc (h' ▸ hx)

set_option maxHeartbeats 2000000 in
theorem reply_ok (hs : s.Within b) {ev : Event} (he : ev.NumsOk) (n : Str) :
    OkP (s.reply n ev) (SuccIn (b + ev.weight)) := by
  have hw := weight_ge ev
  have hs1 := hs.mono (show b ≤ b + ev.weight by omega)
  have hci : ∀ y ∈ s.commitIndex, numIn (b + ev.weight) y :=
    fun y hy => (hs.commitIndex y hy).mono (show b ≤ b + ev.weight by omega)
  unfold State.reply
  okp
  all_goals (try exact SuccIn.none _)
  all_goals ev_subst
  all_goals (try exact SuccIn.some hs1)
  all_goals (try exact fun s' h => (timeoutNow_within hs h).mono (by omega))
  all_goals (try refine commitMove_okp hs (show b ≤ b + ev.weight by omega) he ?_)
  all_goals (try refine lateCommit_okp hs (show b ≤ b + ev.weight by omega) (numOk_in (NumsOk.commit he)) ?_)
  all_goals (try refine SuccIn.some ?_)
  all_goals (try exact hs1)
  all_goals (try within_parts hs1)
  all_goals (try exact msgs_add_len' hs (show b + 1 ≤ b + ev.weight by omega) _)
  all_goals (try exact setInt_P hci (numOk_in (NumsOk.commit he)))
  all_goals (try refine msgs_add_within' hs (show b + 1 ≤ b + ev.weight by omega) ?_)
  all_goals (try refine fact_within ?_ ?_ ?_ rfl rfl rfl rfl ?_)
  all_goals (try refine ack_within ?_ ?_)
  all_goals (try refine confirmAck_in hs (show b ≤ b + ev.weight by omega) ?_ ?_)
  all_goals (try dsimp only)
  all_goals (try exact setInt_P hci (numOk_in (NumsOk.commit he)))
  all_goals first
    | exact numIn_zero _
    | exact numOk_in (ReqNumsOk.term (NumsOk.req he))
    | exact ev_req_last_in he
    | exact ((msgs_fact hs (factsHas_nn ‹_›)).1.1).mono (show b ≤ b + ev.weight by omega)
    | exact (length_in (msgs_fact hs (factsHas_nn ‹_›)).1.2.2.2.2.2.1).mono (show b ≤ b + ev.weight by omega)

end WOps
end HraftCheck
end EtcdGrove
end Perennial
