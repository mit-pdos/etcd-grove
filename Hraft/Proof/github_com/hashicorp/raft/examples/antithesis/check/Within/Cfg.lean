/-
Lean-first (no Rocq counterpart). #68 H1 P4 (2026-11-29): the step keeps the configuration. Every
successor `Bind` builds has its state's `cfg` (no action writes it), and so do `Replied`'s and
`Track`'s (`Step`'s premises of `State.Replied.spec`, `State.Track.spec`), and `Step`'s (`Run`'s
invariant).
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Track
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsP2Laws

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8000
set_option linter.unreachableTactic false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck
namespace WOps

/-- A result that is `none` or a state of configuration `c`. -/
def CfgOf (c : Config) (o : Option State) : Prop := ∀ ns, o = some ns → ns.cfg = c

theorem CfgOf.none' {c : Config} : CfgOf c none := fun _ h => by cases h

theorem CfgOf.some' {c : Config} {x : State} (h : x.cfg = c) : CfgOf c (some x) :=
  fun _ h' => by cases h'; exact h

theorem State.sendPreVote_cfg {s ns : State} {k : Nat} (h : s.sendPreVote k = some ns) : ns.cfg = s.cfg := by
  unfold State.sendPreVote at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h | (injection h with h; subst h; rfl)
theorem State.sendTimeoutNow_cfg {s ns : State} {k : Nat} {j : Str} (h : s.sendTimeoutNow k j = some ns) : ns.cfg = s.cfg := by
  unfold State.sendTimeoutNow at h
  simp only at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h | (injection h with h; subst h; rfl)
theorem State.timeoutNow_cfg {s ns : State} {k : Nat} (h : s.timeoutNow k = some ns) : ns.cfg = s.cfg := by
  unfold State.timeoutNow at h
  simp only at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h | (injection h with h; subst h; rfl)
theorem State.becomeLeader_cfg {s ns : State} {k : Nat} (h : s.becomeLeader k = some ns) : ns.cfg = s.cfg := by
  unfold State.becomeLeader at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h | (injection h with h; subst h; rfl)

/-- Closes a goal `CfgOf c X` left by `okp`/`okp2`: `X` is `none`, or a successor built from the
state (record updates, `remember`, `restart`, `restartAs`), or a node action's or helper's result
(their laws, from the context's hypothesis on it). -/
macro "cfg_base" : tactic => `(tactic| first
  | exact CfgOf.none'
  | exact fun _ h => State.sendPreVote_cfg h
  | exact fun _ h => State.sendTimeoutNow_cfg h
  | exact fun _ h => State.timeoutNow_cfg h
  | exact fun _ h => State.becomeLeader_cfg h
  | (apply CfgOf.some'
     (try simp only [State.remember_cfg, State.restartAs_cfg, State.restart_cfg, State.becomeFollower,
       State.becomeCandidate, pure_ok, Except.ok.injEq, Option.some.injEq, reduceCtorEq] at *)
     (try subst_vars)
     first
       | done
       | rfl
       | assumption
       | exact State.startElection_cfg ‹_›
       | exact State.adoptTerm_cfg ‹_›
       | exact State.setVoteTerm_cfg ‹_›
       | exact State.setVoteFor_cfg ‹_›
       | exact State.leaderAppend_cfg ‹_›
       | exact State.compactLog_cfg ‹_›
       | exact State.setVoteForValue_cfg ‹_›
       | exact State.sendPreVote_cfg ‹_›
       | exact State.sendTimeoutNow_cfg ‹_›
       | exact State.timeoutNow_cfg ‹_›
       | exact State.becomeLeader_cfg ‹_›))

variable {s : State}

theorem deleteSuffix_cfg {k : Nat} {m : Fact} {q : Int} : OkP (s.deleteSuffix k m q) (CfgOf s.cfg) := by
  unfold State.deleteSuffix
  okp
  all_goals cfg_base

theorem storeEntries_cfg {k : Nat} {m : Fact} {q : Int} : OkP (s.storeEntries k m q) (CfgOf s.cfg) := by
  unfold State.storeEntries
  okp
  all_goals cfg_base

theorem installSnapshot_cfg {k : Nat} {m : Fact} : OkP (s.installSnapshot k m) (CfgOf s.cfg) := by
  unfold State.installSnapshot
  okp
  all_goals cfg_base

theorem sendAppendWithCommit_cfg {n j : Str} {r : Req} :
    OkP (s.sendAppendWithCommit n j r) (fun ns => ns.cfg = s.cfg) := by
  unfold State.sendAppendWithCommit
  okp
  all_goals rfl

theorem lateCommit_cfg {ns : State} {k : Nat} {c : Int} : OkP (s.lateCommit ns k c) (CfgOf ns.cfg) := by
  unfold State.lateCommit
  okp
  all_goals cfg_base

theorem commitMove_cfg {ns : State} {k : Nat} {ev : Event} : OkP (s.commitMove ns k ev) (CfgOf ns.cfg) := by
  unfold State.commitMove
  okp
  all_goals first | cfg_base | exact lateCommit_cfg

theorem seeCommit_cfg {ns : State} {k : Nat} {c : Int} : OkP (s.seeCommit ns k c) (CfgOf ns.cfg) := by
  unfold State.seeCommit
  okp
  all_goals cfg_base

theorem witnesses_cfg {c : Config} {k : Nat} {what : String} {ok : Fact → EvalM Bool}
    {step : Fact → EvalM (Option State)} (hstep : ∀ m, OkP (step m) (CfgOf c)) :
    OkP (s.witnesses k what ok step) (CfgOf c) := by
  intro o h w hw
  subst hw
  exact witnesses_P (P := fun w => w.cfg = c) h (fun m _ w hw => hstep m _ hw w rfl)

/-- `cfg_base`, and the helpers' laws: a helper's successor in the context, or a tail call. -/
macro "cfg_close" : tactic => `(tactic| first
  | cfg_base
  | exact seeCommit_cfg
  | exact lateCommit_cfg
  | exact commitMove_cfg
  | exact installSnapshot_cfg
  | (apply CfgOf.some'
     (try simp only [State.remember_cfg, State.restartAs_cfg, State.restart_cfg, pure_ok,
       Except.ok.injEq, Option.some.injEq, reduceCtorEq] at *)
     (try subst_vars)
     first
       | done
       | rfl
       | exact seeCommit_cfg _ ‹_› _ rfl
       | exact installSnapshot_cfg _ ‹_› _ rfl
       | exact lateCommit_cfg _ ‹_› _ rfl
       | exact commitMove_cfg _ ‹_› _ rfl
       | exact sendAppendWithCommit_cfg _ ‹_›
       | exact witnesses_cfg (fun _ => storeEntries_cfg) _ ‹_› _ rfl
       | exact witnesses_cfg (fun _ => deleteSuffix_cfg) _ ‹_› _ rfl))

/-! ## `Bind`'s actions -/

theorem boot_cfg {n : Str} {ev : Event} : OkP (s.boot n ev) (CfgOf s.cfg) := by
  unfold State.boot
  okp
  all_goals cfg_close

theorem stableSet_cfg {n : Str} {ev : Event} : OkP (s.stableSet n ev) (CfgOf s.cfg) := by
  unfold State.stableSet
  okp
  all_goals cfg_close

theorem logStore_cfg {n : Str} {ev : Event} : OkP (s.logStore n ev) (CfgOf s.cfg) := by
  unfold State.logStore
  okp
  all_goals cfg_close

set_option maxHeartbeats 8000000 in
theorem logDelete_cfg {n : Str} {ev : Event} : OkP (s.logDelete n ev) (CfgOf s.cfg) := by
  unfold State.logDelete
  okp
  -- `deleteSuffix`'s successors first: `cfg_close` tries `storeEntries`' before, and its `‹_›`
  -- fails here only after ~4s a goal (24 goals, profiled 2026-12-02)
  all_goals first
    | cfg_base
    | (apply CfgOf.some'
       (try simp only [State.remember_cfg, State.restartAs_cfg, State.restart_cfg, pure_ok,
         Except.ok.injEq, Option.some.injEq, reduceCtorEq] at *)
       (try subst_vars)
       exact witnesses_cfg (fun _ => deleteSuffix_cfg) _ ‹_› _ rfl)
    | cfg_close

theorem role_cfg {n : Str} {ev : Event} : OkP (s.role_ n ev) (CfgOf s.cfg) := by
  unfold State.role_
  okp
  all_goals cfg_close

theorem send_cfg {n : Str} {ev : Event} : OkP (s.send n ev) (CfgOf s.cfg) := by
  unfold State.send
  okp
  all_goals cfg_close

theorem reply_cfg {n : Str} {ev : Event} : OkP (s.reply n ev) (CfgOf s.cfg) := by
  unfold State.reply
  okp
  all_goals cfg_close

theorem return_cfg {ev : Event} : OkP (s.return_ ev) (CfgOf s.cfg) := by
  unfold State.return_
  okp
  all_goals cfg_close

theorem fsmApply_cfg {n : Str} {ev : Event} : OkP (s.fsmApply n ev) (CfgOf s.cfg) := by
  unfold State.fsmApply
  okp
  all_goals cfg_close

theorem snapStore_cfg {n : Str} {ev : Event} : OkP (s.snapStore n ev) (CfgOf s.cfg) := by
  unfold State.snapStore
  okp
  all_goals cfg_close

theorem bind_cfg {ev : Event} : OkP (s.bind ev) (CfgOf s.cfg) := by
  unfold State.bind
  okp
  all_goals first
    | cfg_close
    | exact boot_cfg _ ‹_›
    | exact stableSet_cfg _ ‹_›
    | exact logStore_cfg _ ‹_›
    | exact logDelete_cfg _ ‹_›
    | exact role_cfg _ ‹_›
    | exact send_cfg _ ‹_›
    | exact reply_cfg _ ‹_›
    | exact return_cfg _ ‹_›
    | exact fsmApply_cfg _ ‹_›
    | exact snapStore_cfg _ ‹_›
    | exact boot_cfg
    | exact stableSet_cfg
    | exact logStore_cfg
    | exact logDelete_cfg
    | exact role_cfg
    | exact send_cfg
    | exact reply_cfg
    | exact return_cfg
    | exact fsmApply_cfg
    | exact snapStore_cfg

/-! ## `Replied`, `Track`, `Step` -/

theorem replied_cfg {ns : State} {ev : Event} : OkP (s.replied ns ev) (fun out => out.cfg = ns.cfg) := by
  unfold State.replied
  okp
  all_goals rfl

theorem track_cfg {ns : State} {n : Str} {ev : Event} :
    OkP (s.track ns n ev) (fun out => out.cfg = ns.cfg) := by
  intro out h
  unfold State.track at h
  obtain ⟨rec_, -, h⟩ := bind_ok h
  obtain ⟨k, -, h⟩ := bind_ok h
  obtain ⟨newC, -, h⟩ := bind_ok h
  obtain ⟨ee, -, h⟩ := bind_ok h
  obtain ⟨o, ho, h⟩ := bind_ok h
  obtain ⟨v, -, h⟩ := bind_ok h
  rw [pure_ok_eq h]
  show o.cfg = ns.cfg
  unfold State.trackOut at ho
  simp only at ho
  split at ho
  · obtain ⟨old, -, ho⟩ := bind_ok ho
    rw [pure_ok_eq ho]
  · rw [pure_ok_eq ho]

theorem step_cfg {ev : Event} :
    OkP (s.step ev) (fun o => ∀ s' notes, o = some (s', notes) → s'.cfg = s.cfg) := by
  unfold State.step
  okp
  all_goals (intro s' notes ho; cases ho)
  rename_i ns0 hbind n hn ns1 h1 ns2 h2 _ _ _ _ _ _ _ _ _ _
  show ns2.cfg = s.cfg
  rw [track_cfg _ h2, replied_cfg _ h1]
  exact bind_cfg _ hbind ns0 rfl

end WOps

open WOps

/-- **`Bind`'s successor has the state's configuration.** -/
theorem State.bind_cfg {s ns : State} {ev : Event} (h : s.bind ev = .ok (some ns)) : ns.cfg = s.cfg :=
  WOps.bind_cfg _ h ns rfl

/-- **`Replied`'s successor has `ns`'s configuration.** -/
theorem State.replied_cfg {s ns out : State} {ev : Event} (h : s.replied ns ev = .ok out) :
    out.cfg = ns.cfg :=
  WOps.replied_cfg _ h

/-- **`Track`'s successor has `ns`'s configuration.** -/
theorem State.track_cfg {s ns out : State} {n : Str} {ev : Event} (h : s.track ns n ev = .ok out) :
    out.cfg = ns.cfg :=
  WOps.track_cfg _ h

/-- **`Step`'s successor has the state's configuration** (`Run`'s invariant). -/
theorem State.step_cfg {s s' : State} {ev : Event} {notes : SSet}
    (h : s.step ev = .ok (some (s', notes))) : s'.cfg = s.cfg :=
  WOps.step_cfg _ h s' notes rfl

end HraftCheck
end EtcdGrove
end Perennial
