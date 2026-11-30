/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): no action writes `cfg` (`Bind`'s, `Replied`'s
and `Step`'s successors keep the state's configuration; `Step`'s proof passes it to `Replied`'s and
`Track`'s specs), as etcd's `State.step_cfg`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Bind

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Perennial
namespace EtcdGrove
namespace HraftCheck
namespace WOps

variable {s : State}

/-- The successors an action evaluates to keep configuration `c`. -/
abbrev SuccCfg (c : Config) (o : Option State) : Prop := ∀ s', o = some s' → s'.cfg = c

/-- An `Option`-valued node action keeps the configuration. -/
macro "opt_cfg" h:ident : tactic => `(tactic| (
  repeat' (first | (split at $h:ident) | (dsimp only at $h:ident))
  all_goals first | (cases $h:ident; done) | (cases $h:ident; rfl)))

theorem sendPreVote_cfg {k : Nat} : SuccCfg s.cfg (s.sendPreVote k) := by
  intro s' h; unfold State.sendPreVote at h; opt_cfg h
theorem sendTimeoutNow_cfg {k : Nat} {j : Str} : SuccCfg s.cfg (s.sendTimeoutNow k j) := by
  intro s' h; unfold State.sendTimeoutNow at h; opt_cfg h
theorem timeoutNow_cfg {k : Nat} : SuccCfg s.cfg (s.timeoutNow k) := by
  intro s' h; unfold State.timeoutNow at h; opt_cfg h
theorem startElection_cfg {k : Nat} : SuccCfg s.cfg (s.startElection k) := by
  intro s' h; unfold State.startElection at h; opt_cfg h
theorem adoptTerm_cfg {k : Nat} {t : Int} : SuccCfg s.cfg (s.adoptTerm k t) := by
  intro s' h; unfold State.adoptTerm at h; opt_cfg h
theorem setVoteFor_cfg {k : Nat} {c : Str} : SuccCfg s.cfg (s.setVoteFor k c) := by
  intro s' h; unfold State.setVoteFor at h; opt_cfg h
theorem setVoteTerm_cfg {k : Nat} : SuccCfg s.cfg (s.setVoteTerm k) := by
  intro s' h; unfold State.setVoteTerm at h; opt_cfg h
theorem becomeLeader_cfg {k : Nat} : SuccCfg s.cfg (s.becomeLeader k) := by
  intro s' h; unfold State.becomeLeader at h; opt_cfg h
theorem leaderAppend_cfg {k : Nat} {es : List Entry} : SuccCfg s.cfg (s.leaderAppend k es) := by
  intro s' h; unfold State.leaderAppend at h; opt_cfg h
theorem compactLog_cfg {k : Nat} {b : Int} : SuccCfg s.cfg (s.compactLog k b) := by
  intro s' h; unfold State.compactLog at h; opt_cfg h

/-- Closes an `OkP _ (SuccCfg c)` leaf. -/
macro "cfg_close" : tactic => `(tactic| first
  | exact fun _ h => by cases h
  | exact fun _ h => by cases h; rfl
  | exact sendPreVote_cfg | exact sendTimeoutNow_cfg | exact timeoutNow_cfg | exact startElection_cfg
  | exact adoptTerm_cfg | exact setVoteFor_cfg | exact setVoteTerm_cfg | exact becomeLeader_cfg
  | exact leaderAppend_cfg | exact compactLog_cfg)

theorem storeEntries_cfg {k : Nat} {m : Fact} {q : Int} : OkP (s.storeEntries k m q) (SuccCfg s.cfg) := by
  unfold State.storeEntries; okp; all_goals cfg_close
theorem deleteSuffix_cfg {k : Nat} {m : Fact} {q : Int} : OkP (s.deleteSuffix k m q) (SuccCfg s.cfg) := by
  unfold State.deleteSuffix; okp; all_goals cfg_close
theorem installSnapshot_cfg {k : Nat} {m : Fact} : OkP (s.installSnapshot k m) (SuccCfg s.cfg) := by
  unfold State.installSnapshot; okp; all_goals cfg_close

theorem remember_cfg' {ns : State} {k : Nat} {pre : Undo} : (s.remember ns k pre).cfg = ns.cfg := rfl
theorem restart_cfg' {k : Nat} : (s.restart k).cfg = s.cfg := rfl
theorem becomeFollower_cfg' {k : Nat} : (s.becomeFollower k).cfg = s.cfg := rfl
theorem becomeCandidate_cfg' {k : Nat} : (s.becomeCandidate k).cfg = s.cfg := rfl
theorem restartAs_cfg' {k : Nat} {u : Undo} {l : List Entry} : (s.restartAs k u l).cfg = s.cfg := by
  unfold State.restartAs; split <;> rfl

theorem pure_some_cfg {c : Config} {x : Option State} {ns : State}
    (h : (Pure.pure x : EvalM (Option State)) = .ok (some ns)) (hx : SuccCfg c x) : ns.cfg = c :=
  hx ns (by cases h; rfl)

theorem lateCommit_cfg {ns : State} {k : Nat} {c : Int} :
    OkP (s.lateCommit ns k c) (SuccCfg ns.cfg) := by
  unfold State.lateCommit; okp; all_goals cfg_close

theorem commitMove_cfg {ns : State} {k : Nat} {ev : Event} :
    OkP (s.commitMove ns k ev) (SuccCfg ns.cfg) := by
  unfold State.commitMove; okp
  all_goals first | cfg_close | exact lateCommit_cfg

theorem seeCommit_cfg {ns : State} {k : Nat} {c : Int} :
    OkP (s.seeCommit ns k c) (SuccCfg ns.cfg) := by
  unfold State.seeCommit; okp; all_goals cfg_close

end WOps
end HraftCheck
end EtcdGrove
end Perennial
