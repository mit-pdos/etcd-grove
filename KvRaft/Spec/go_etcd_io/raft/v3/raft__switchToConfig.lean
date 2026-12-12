-- The copy for the part `KvRaft/` of `RaftNoAx/Spec/go_etcd_io/raft/v3/raft__switchToConfig.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of election_proof/spec_raft__switchToConfig.v (feb5c73d4); generalized to a leader
on 2026-10-13 (reconfiguration stage D, `ApplyConfChange`).

Lean notes:
* Rocq's `s <| nstate.progress := prs |> <| nstate.prvals := pvs |>` is
  `{ s with progress := prs, prvals := pvs }` (the same value), and the type of the
  untyped binder `pvs` is written out.
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.InvRaftPhys
public import KvRaft.Proof.go_etcd_io.raft.v3.RaftReadLend
-- `CommitOkC`
public import KvRaft.Spec.go_etcd_io.raft.v3.raft__maybeCommit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section switch
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- What a leader does after installing the new configuration `s1` at the configuration `c`
(`switchToConfig`'s leader branch, when it stays a voter; 2026-10-13, reconfiguration stage A2):
`maybeCommit` moves the commit index to `n` by a joint quorum (`CommitOkC`), or not;
`bcastAppend` or a `Visit` of `maybeSendAppend(id, false)` sends `ms` (`ReplSends`), moving no
`Match`; the leader-transfer target may be cleared (`abortLeaderTransfer`). Includes doing
nothing (`n` the old commit index, no sends, the same values and target): what happens when the
new configuration has no incoming voter (`len(cs.Voters) == 0`). -/
def LeaderSwitchC (c : CfgM) (id : w64) (s1 s' : NState) : Prop :=
  ∃ (n : w64) (ms : List Msg) (pvs2 : GMap w64 Progress) (lt' : w64),
    (n = s1.logst.committed ∨ CommitOkC c (toPState s1) n) ∧
    ReplSends id { s1 with logst := { s1.logst with committed := n } } ms ∧
    prvalsMatch pvs2 = prvalsMatch s1.prvals ∧
    s' = { sendMsgs { s1 with logst := { s1.logst with committed := n } } ms with
             prvals := pvs2, lt := lt' }

/-- `switchToConfig`'s result at the configuration `c` (2026-10-13, reconfiguration stage A2):
a non-leader stops at `s1`; a leader that stays a voter of either half goes on
(`LeaderSwitchC`); a leader that is removed or demoted (no voter of either half) steps down,
`becomeFollower(r.Term, None)`, with `stepDownOnRemoval`, and (2026-10-25, T-M M2c; until then the
spec's premise required the flag) without it stops at `s1`, still leader. -/
def SwitchOkC (c : CfgM) (id : w64) (s1 s' : NState) : Prop :=
  if s1.role = .leader then
    (if id ∈ c.voters then LeaderSwitchC c id s1 s'
     else if s1.sdr = true then ∃ pvs, s' = { becomeFollower s1 s1.term (W64 0) with prvals := pvs }
     else s' = s1)
  else s' = s1

/-- What `switchToConfig` stores in `r.isLearner` at the configuration `c`: whether the node is
a learner of `c` (`ok && pr.IsLearner`; every learner is tracked, `LearnerFlagsC`). -/
def learnerOfC (c : CfgM) (id : w64) : Bool := decide (id ∈ c.learners)

theorem learnerOfC_simple (cfg : GSet w64) (prs : GMap w64 Loc) (id : w64) :
    learnerOfC (CfgM.simple cfg (domSet prs \ cfg)) id = learnerOf cfg prs id := by
  unfold learnerOfC learnerOf CfgM.simple
  simp only [GMap.elem_of_difference]

end switch

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- `r.switchToConfig(cfg, trk)` installs a configuration and progress map in `r.trk`,
sets `r.isLearner`, and returns the tracker's `ConfState`; at a leader that stays a voter it
then commits what the new configuration's quorums allow and sends appends.

**It changes the configuration** `ownRaftPhys` is indexed by to `cfg`, and the progress map
with it. The struct comes in *open at its tracker* -- the field `r.trk` (holding `tv0`) and
the wand that re-seals it at any tracker of `cfg` (`ownRaftPhysCV_reconfig`'s) -- with what of
the old tracker survives, its tally and inflight bound (`ownTracker_votes`), and the new
`Config` and progress map as `ownConfigV` (`pvs` the new `Progress` records). Taking the
struct open lets the caller move the old `Progress` objects' resources to the new ones before
the call: `ApplyConfChange`'s new `Progress` objects are copies that share the old ones'
`Inflights` (`ownNewPr_transfer`). (Until 2026-10-13 it took `ownRaftPhys cfg0` sealed and
`ownConfig`, the non-leader case only: that statement, `spec_nonleader`, had no
caller and is gone, 2026-10-17; its open form was `newRaft`'s `wp_switchToConfig_follower`, until 2026-11-02, stage II (r): `newRaft` steps through the follower's arm on its raw struct, `wp_switchToConfig_w`.)

**The leader case** (2026-10-13): `id ∈ cfg` (the node stays a voter: removing or demoting the
leader, and `stepDownOnRemoval`, are not covered), and each new `Match` is `0` or the old one
(`MatchKept`, what `Step.reMatch` takes); then `maybeCommit`, `bcastAppend` or the `Visit` of
`maybeSendAppend`, and the `leadTransferee` check over `Voters.IDs()` (`LeaderSwitch`).

`r.isLearner` ends up `learnerOf cfg prs id`: it is `ok && pr.IsLearner`, and a tracked
`Progress` is a learner's exactly outside `cfg` (`LearnerFlags`; since 2026-10-13, until
then `false`). The `ConfState` has the learners too (the tracked ids outside `cfg`).

**At any configuration since 2026-10-13** (reconfiguration stage A2): the new configuration
is any `c : CfgM` the `confchange` package produces (`ownConfigC`: joint, learners, staged
learners, `AutoLeave`), the struct is taken open at its tracker with the wand re-sealing it at
`c` with `Hvoter` at `c.voters ∪ {[id]}` (`ownRaftPhysCV_reconfig`; the node itself counted,
for the leader that is being removed), and the `ConfState` returned has all four lists and
`AutoLeave`. A leader either stays a voter of either half (`MatchKept`, then as above, with a
joint-quorum commit, `LeaderSwitchC`) or is removed or demoted: it steps down with `s.sdr = true`
(`Config.StepDownOnRemoval`), and without it stays leader outside the configuration (2026-10-25,
T-M M2c: `ownRaftPhysC`'s `Hvoter` no longer covers a leader; until then `s.sdr = true` was a
premise). A candidate or pre-candidate must
stay a voter, for the same reason (the Go code leaves it campaigning; if it then won,
`becomeLeader` would dereference its missing `Progress`: see
`issues/raft-advance-before-applyconfchange.md`, which is how an application gets there).
The result is `SwitchOkC`, from `{ s with progress, prvals, isLearner := learnerOfC c id }`.
(Until 2026-10-21 also the statement on `ownRaftPhys`, `specS`, derived by `spec_simple`.)

raft v3.7 (2026-10-15, stage R4): the `ConfState` returned is a `*pb.ConfState`, the tracker's
fresh one (`ProgressTracker.ConfState`'s post, R0): owned, its `AutoLeave` set (`csPts cs 1 ⟨xs,
ls, os, lns, c.autoLeave⟩ true`), with the same permutation facts on its lists.

(2026-11-12, trace-check step 4; `notes/trace-check-design.md` §3.4) **One spec for both modes**: the
premise `s.gh.tr = none` is replaced by, at a traced node, a follower whose configuration stays the old
one `c0` (`c = c0`), with the `ApplyConfChange` line's numbers (`trCapB_hookGate_applyCC`'s); the
capability `trCapB s.gh.tr γ r id c0 true (SimIdle · s)` (`emp` untraced) is threaded booted from `s` to
the end state, at `c`. The hook `traceConfChangeEvent` reads raft's state at entry, where the struct is
open at its tracker: so the header's fields and the log (`ownRaftCore`) come outside the wand `Hback`
(which takes them back), and, traced, the old configuration's maps (`ownCfgCC tv0.Config' 1 c0`, which
the `Changer` gives back), so that the hook's read view (`ownRaftReadT c0`) is lent from them. The
logger's contract is the nil logger's untraced only. (2026-11-12, trace-check step 5: `notes/decisions.md`, "Step 5: the traced constructors") The hook in gate form, as `raft.becomeFollower.spec`: the caller hands in the `ApplyConfChange` line's fire (`TraceFire s.gh.tr tl (CCEvOf id s c0 c) Q`, untraced the nil logger and `Q`) and gets `Q` back; the traced premise only a follower (step 4's capability form, a booted follower keeping its configuration, is the instance at `trCapB_hookGate_applyCC`; `Bootstrap`'s at `trCapB_hookGate_ccBoot`); the traced loan holds the old configuration's size (`CfgSizeOk c0`). -/
abbrev raft.switchToConfig.spec : Prop :=
  ∀ (c : CfgM) (r : Loc) (id : w64) (s : NState) (tv0 : tracker.ProgressTracker)
    (cfgv : tracker.Config) (prsm : Loc) (prs : GMap w64 Loc) (pvs : GMap w64 Progress)
    (tl : GoInterface) (c0 : CfgM) (Q : IProp GF),
  (s.role = .leader → id ∈ c.voters → MatchKept s.prvals pvs) →
  (s.role = .leader → s.term ≠ W64 0) →
  -- (2026-12-01, #66 T2 phase 4b: F3) a leader stepping as one (`NStateWf`), for its sends
  -- (`maybeSendAppend`'s, `bcastAppend`'s)
  (s.role = .leader → s.stepfn = stepFuncOf .leader) →
  (s.role = .candidate ∨ s.role = .preCandidate → id ∈ c.voters) →
  (s.role = .leader → ∀ v p, pvs !! v = some p → PrOkN s.gh.ns s.logst p) →
  -- (2026-12-12, snapk) every recently active new `Progress` of a leader stepping as one, but the node's
  -- own, heard from at the term or added fresh (`PrActOk`: `initProgress` sets `RecentActive`)
  PrActOk id { s with progress := prs, prvals := pvs } →
  -- (step 5) in place of step 4's traced premise: at a traced node, a follower
  (s.gh.tr ≠ none → s.role = .follower) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
      "Htrkf" ∷ r.[raft, go!"trk"] ↦ tv0 ∗
      "Hcore" ∷ ownRaftCore r id s ∗
      "Hback" ∷ (∀ tv' prs' pvs', ownRaftCore r id s -∗ r.[raft, go!"trk"] ↦ tv' -∗
           ownTrackerC c tv' ⟨s.votes, prs', pvs'⟩ -∗
           ⌜PrvalsOk { s with progress := prs', prvals := pvs' }⌝ -∗
           -- (2026-12-01, #66 tier 2, T2 (A): F2) and `prAkW` of the new values
           prAkW { s with progress := prs', prvals := pvs' } -∗
           ⌜PrActOk id { s with progress := prs', prvals := pvs' }⌝ -∗
           ownRaftPhysCV c (c.voters ∪ {[id]}) r id { s with progress := prs', prvals := pvs' }) ∗
      -- (2026-12-01, #66 tier 2, T2 (A): F2) at a leader stepping as one, every new `Progress` but the
      -- node's own (`s.lead` there) recorded or within a storage-backed floor (`prAkW`): an unrecorded
      -- peer is sent no entry of an older term
      "#Hf2new" ∷ prAkW { s with progress := prs, prvals := pvs } ∗
      "Hvotes" ∷ tv0.Votes' ↦$ s.votes ∗
      "%Hmi" ∷ ⌜0 ≤ sint.Z tv0.MaxInflight' ∧ sint.Z tv0.MaxInflight' < 2 ^ 62⌝ ∗
      "Hnew" ∷ ownConfigC c cfgv prsm prs pvs ∗
      "#Htl" ∷ r.[raft, go!"traceLogger"] ↦□ tl ∗
      -- traced, the old configuration's maps and size, which the hook reads (`ownRaftReadT c0`)
      "Hold" ∷ trOwn s.gh.tr iprop(ownCfgCC tv0.Config' (DFrac.own 1) c0 ∗ ⌜CfgSizeOk c0⌝) ∗
      -- (step 5) the `ApplyConfChange` line's fire, the caller's (untraced: the nil logger and `Q`)
      "Hfire" ∷ TraceFire s.gh.tr tl (CCEvOf id s c0 c) Q }}
    (App (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"switchToConfig"))
      (Val #cfgv)) (Val #prsm))
  {{ (cs : Loc) (xs os ls lns : List w64) (s' : NState), RET #cs;
      ownRaftPhysCV c c.voters r id s' ∗
      csPts cs (DFrac.own 1) (ConfStateM.mk xs ls os lns c.autoLeave) true ∗
      ⌜xs ≡ₚ elements c.incoming ∧ os ≡ₚ elements c.outgoing ∧ ls ≡ₚ elements c.learners ∧
        lns ≡ₚ elements c.learnersNext⌝ ∗
      ⌜SwitchOkC c id { s with progress := prs, prvals := pvs, isLearner := learnerOfC c id }
        s'⌝ ∗
      Q }}

end spec

end EtcdGrove
end Perennial
