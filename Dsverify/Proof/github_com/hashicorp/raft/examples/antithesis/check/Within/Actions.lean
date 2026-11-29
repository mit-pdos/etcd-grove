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

end WOps
end HraftCheck
end EtcdGrove
end Perennial
