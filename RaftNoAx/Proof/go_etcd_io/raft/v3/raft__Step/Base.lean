-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/raft__Step/Base.lean` (etc/copy-part.py; rerun it, do not edit).
/- Port of the part of election_proof/proof_raft__Step.v (and of
postulates_raft__Step.v) that the branch modules of `Proof/raft__Step/` share.

Rocq's `STEP_POSTULATES` (`postulates_raft__Step.v`) is the module type every branch
file of `proof_raft__Step_helpers/` is a functor over; here it is the structure
`raft.Step.Postulates`, which each branch lemma takes as its first argument.

Lean notes:
* Rocq's `step_post`, `ghost_step_recv`, `finish_branch` and `finish_branch0` are in
  `proof_raft__Step.v` itself, before the dispatch; here they are in this module so
  that the dispatch and the branch modules can share them: `stepPost` (as before, in
  `Perennial.EtcdGrove`), and `StepProof.ghost_step_recv`, `StepProof.finish_branch`,
  `StepProof.finish_branch0`.
* Rocq's `w32_ne` (`defs.v`) is the tactic macro `w32_ne` below.
* Everything below works at `HeapGS HasLC.hasLC GF` with `[AllG GF]`, as
  `raft.Step.spec` does.
* The branch modules put their lemmas in `namespace StepProof` (Rocq: one functor
  module per file, `StepMsgVoteGt` etc.); the names are unique across the modules, as
  they are in Rocq (all the functors are instantiated in one file).
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.Facts
public import GooseLang.NotCrashed
public import RaftNoAx.Proof.go_etcd_io.raft.v3.StepLemmasR
public import RaftNoAx.Proof.go_etcd_io.raft.v3.StepGhostMode
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__Step
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__hup
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__becomeFollower
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedUntraced
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedUntracedStep
-- (2026-11-10, Q8 stage 1 slice 11) `Step`'s gates and the gated receive hook
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedStepGates
public import RaftNoAx.Spec.go_etcd_io.raft.v3.voteRespMsgType
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__send
public import RaftNoAx.Spec.go_etcd_io.raft.v3.stepCandidate
public import RaftNoAx.Spec.go_etcd_io.raft.v3.stepFollower
public import RaftNoAx.Spec.go_etcd_io.raft.v3.stepLeader
public import RaftNoAx.Spec.go_etcd_io.raft.v3.traceReceiveMessage
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__lastEntryID
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__isUpToDate
-- the storage acknowledgements (2026-10-05)
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__stableTo
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__appliedTo
-- (D22 S-d2) a snapshot's acknowledgement
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__appliedSnap
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__reduceUncommittedSize
public import RaftNoAx.Spec.go_etcd_io.raft.v3.entsSize
public import RaftNoAx.Spec.go_etcd_io.raft.v3.payloadsSize

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

/-- Rocq `w32_ne`: two distinct message-type constants differ. The goal left is literals only, so
`decide` settles it (`of_decide_eq_true rfl`: the goal names the `GooseExts` instance, which
`decide` refuses); `word` simplifies every hypothesis too (2026-10-22). -/
macro "w32_ne" : tactic =>
  `(tactic| (simp only [Perennial.EtcdGrove.MsgBeat, Perennial.EtcdGrove.MsgHup,
      Perennial.EtcdGrove.MsgProp, Perennial.EtcdGrove.MsgApp, Perennial.EtcdGrove.MsgAppResp,
      Perennial.EtcdGrove.MsgVote, Perennial.EtcdGrove.MsgVoteResp, Perennial.EtcdGrove.MsgSnap,
      Perennial.EtcdGrove.MsgHeartbeat, Perennial.EtcdGrove.MsgHeartbeatResp,
      Perennial.EtcdGrove.MsgPreVote, Perennial.EtcdGrove.MsgPreVoteResp,
      Perennial.EtcdGrove.MsgStorageAppendResp, Perennial.EtcdGrove.MsgStorageApplyResp,
      Perennial.EtcdGrove.MsgReadIndex, Perennial.EtcdGrove.MsgReadIndexResp,
      Perennial.EtcdGrove.MsgForgetLeader, Perennial.EtcdGrove.MsgUnreachable,
      Perennial.EtcdGrove.MsgSnapStatus, Perennial.EtcdGrove.MsgTransferLeader,
      Perennial.EtcdGrove.MsgTimeoutNow, Perennial.EtcdGrove.MsgCheckQuorum,
      ne_eq]; first | exact of_decide_eq_true rfl | word))

/-- `m.Type' ≠ MsgSnap` from a hypothesis `h` naming `m.Type'` (one type, or a disjunction of
them), for the configuration conjunct of the `stepX` results (2026-10-14, stage B7). The goal
left is literals only, so `decide` settles it, as in `w32_ne`; `word` would simplify every
hypothesis (`word_unfold_lit` is `simp ... at *`), the step result's too: 11s a call (2026-10-22). -/
syntax "nonsnap " ident : tactic
macro_rules
  | `(tactic| nonsnap $h:ident) =>
    `(tactic| (intro hsnap; (rw [hsnap] at $h:ident); revert $h:ident; simp only [Perennial.EtcdGrove.MsgBeat,
        Perennial.EtcdGrove.MsgHup, Perennial.EtcdGrove.MsgProp, Perennial.EtcdGrove.MsgApp,
        Perennial.EtcdGrove.MsgAppResp, Perennial.EtcdGrove.MsgVote,
        Perennial.EtcdGrove.MsgVoteResp, Perennial.EtcdGrove.MsgSnap,
        Perennial.EtcdGrove.MsgHeartbeat, Perennial.EtcdGrove.MsgHeartbeatResp,
        Perennial.EtcdGrove.MsgPreVote, Perennial.EtcdGrove.MsgPreVoteResp,
        Perennial.EtcdGrove.MsgStorageAppendResp, Perennial.EtcdGrove.MsgStorageApplyResp,
        Perennial.EtcdGrove.MsgReadIndex, Perennial.EtcdGrove.MsgReadIndexResp,
        Perennial.EtcdGrove.MsgForgetLeader, Perennial.EtcdGrove.MsgUnreachable,
        Perennial.EtcdGrove.MsgSnapStatus, Perennial.EtcdGrove.MsgTransferLeader,
        Perennial.EtcdGrove.MsgTimeoutNow, Perennial.EtcdGrove.MsgCheckQuorum, _root_.or_false, _root_.false_or,
        _root_.or_self]; first | exact of_decide_eq_true rfl | word))

set_option hygiene false in
/-- (D22 S-b′3, 2026-10-20) `m.Type' ≠ MsgSnap` at a branch that steps another type, from the
branch's type hypothesis (`Hty`, `Hty'`, `Hty3`, ...): what `stepFollower`/`stepCandidate`'s
certificate premise (`tsSrc_ne`) asks. -/
macro "notsnap_tac" : tactic =>
  `(tactic| first
    | nonsnap Hty | nonsnap Hty' | nonsnap Hty3 | nonsnap Hty2 | nonsnap Hty1
    | (intro hsnap; simp_all [Perennial.EtcdGrove.MsgSnap]))

set_option hygiene false in
/-- (2026-11-10, Q8 stage 1 slice 11) `Step`'s receive hook through the caller's gate: `Hgates`
(`stepGates`) opened into its named gates, the receive gate `Hgrecv` run on `HG` (the caller's
resource, `R.G0` after the hook), the struct `Hphys` and the message `Hm` lent; `h` the proof that a
traced node's message is no snapshot. -/
macro "wp_recv_gate " h:term:max : tactic => `(tactic| (
  iunfold Perennial.EtcdGrove.stepGates at Hgates
  icases Hgates with ⟨Hgrecv, Hgpre, Hglow, Hgvresp, Hghup, Hgstep, %Hgok⟩
  obtain ⟨Hgok, Hncal⟩ := Perennial.EtcdGrove.StepGOkN.split Hgok
  wp_apply _P.traceReceiveMessage c r id s ml _ _ _ ⟨m, _, _, _, _⟩ _ $h $$ [Hphys Hm Hgrecv HG] as ⟨Hphys, Hm, HG⟩
  · iframe Hphys Hm
    iapply Hgrecv; iexact HG))

set_option hygiene false in
/-- `wp_recv_gate`, without the pure steps after the hook (`wp_apply +noauto`: `MsgVoteResp`'s receipt
is raised at the next resolution). -/
macro "wp_recv_gate_noauto " h:term:max : tactic => `(tactic| (
  iunfold Perennial.EtcdGrove.stepGates at Hgates
  icases Hgates with ⟨Hgrecv, Hgpre, Hglow, Hgvresp, Hghup, Hgstep, %Hgok⟩
  obtain ⟨Hgok, Hncal⟩ := Perennial.EtcdGrove.StepGOkN.split Hgok
  wp_apply +noauto _P.traceReceiveMessage c r id s ml _ _ _ ⟨m, _, _, _, _⟩ _ $h $$ [Hphys Hm Hgrecv HG]
    as ⟨Hphys, Hm, HG⟩
  · iframe Hphys Hm
    iapply Hgrecv; iexact HG))

set_option hygiene false in
/-- `wp_recv_gate` at a type other than `MsgSnap` (`Hty`, `Hty'`, ...: `notsnap_tac`). -/
macro "wp_recv_gate_ns" : tactic => `(tactic| (
  have Hrns : s.gh.tr ≠ none → Perennial.EtcdGrove.mtypeOf m.Type' ≠ some .snap :=
    fun _ h => (by notsnap_tac : m.Type' ≠ Perennial.EtcdGrove.MsgSnap) (Perennial.EtcdGrove.mtypeOf_Snap _ h)
  wp_recv_gate Hrns))

set_option hygiene false in
/-- (2026-11-10, Q8 stage 1 slice 11) The step function's gates out of `Step`'s (`Hgstep`), unfolded,
at the state after the preamble: `s` when it did not step down (`hnbf`, the role `Hrole`), the
step-down's (`hbf`, `hlead`, its `Progress` map `pvs`) when it did. -/
macro "gates_fol" : tactic => `(tactic| (
  first
  | ihave Hfg := Perennial.EtcdGrove.stepFnGates_follower c r id s m _ _ R ∅ s
      (Perennial.EtcdGrove.preState_nobf hnbf ∅) Hrole $$ Hgstep
  | ihave Hfg := Perennial.EtcdGrove.stepFnGates_follower c r id s m _ _ R pvs _
      (Perennial.EtcdGrove.preState_bf' hbf hlead pvs) rfl $$ Hgstep
  iunfold Perennial.EtcdGrove.followerGates at Hfg))

set_option hygiene false in
@[inherit_doc «tacticGates_fol»]
macro "gates_cand" : tactic => `(tactic| (
  ihave Hcg := Perennial.EtcdGrove.stepFnGates_candidate c r id s m _ _ R ∅ s
    (Perennial.EtcdGrove.preState_nobf hnbf ∅) (by rw [Hrole]; simp) $$ Hgstep
  -- (2026-11-11, slice 25b) off a win: `stepCandidate`'s receipt (`⧖ 0`) for `Step`'s loan
  ihave Hcg := Perennial.EtcdGrove.candidateGates_tw_ne c r id s m _ _ _ _ _ _ _ _ 0
    (fun h => by first
      | (refine absurd h.1 ?_; rw [Hty]; w32_ne)
      | (refine absurd h.2.1 ?_; rw [Hrole]; decide)
      | (rcases Hty3 with Hty | Hty | Hty <;> (refine absurd h.1 ?_; rw [Hty]; w32_ne))) $$ Hcg
  imod (preceipt_zero (GF := GF)) with #Hrc00
  iunfold Perennial.EtcdGrove.candidateGates at Hcg))

set_option hygiene false in
@[inherit_doc «tacticGates_fol»]
macro "gates_lead" : tactic => `(tactic| (
  ihave Hlg := Perennial.EtcdGrove.stepFnGates_leader c r id s m _ _ R ∅ s
    (Perennial.EtcdGrove.preState_nobf hnbf ∅) Hrole $$ Hgstep
  -- (2026-11-11, slice 23a) no proposal: `stepLeader`'s loan (its receipt) for `Step`'s
  ihave Hlg := Perennial.EtcdGrove.leaderGates_tp_rc c r id s m _ 0 _ _ _ _ _ _
    (by rw [Hty]; w32_ne) $$ Hlg
  iunfold Perennial.EtcdGrove.leaderGates at Hlg))

set_option hygiene false in
/-- `gates_lead` with the refutation of a proposal given (`hne : m.Type' ≠ MsgProp`). -/
macro "gates_lead_ne" hne:term : tactic => `(tactic| (
  ihave Hlg := Perennial.EtcdGrove.stepFnGates_leader c r id s m _ _ R ∅ s
    (Perennial.EtcdGrove.preState_nobf hnbf ∅) Hrole $$ Hgstep
  ihave Hlg := Perennial.EtcdGrove.leaderGates_tp_rc c r id s m _ 0 _ _ _ _ _ _ $hne $$ Hlg
  iunfold Perennial.EtcdGrove.leaderGates at Hlg))

set_option hygiene false in
/-- (2026-11-10, Q8 stage 1 slice 11) The preamble's step-down (`Hgt`, the type `Hty`): `hbf`, its
leader `hlead`, and the `BecomeFollower` line's gate `Hgb` from `Step`'s (`Hgpre`) and `HG`. -/
macro "bf_gate" : tactic => `(tactic| (
  have hbf : Perennial.EtcdGrove.PreBF m s := Perennial.EtcdGrove.PreBF.of_gt Hgt (by rw [Hty]; w32_ne)
    (fun h => absurd (Hty.symm.trans h) (by w32_ne))
  first
  | have hlead : Perennial.EtcdGrove.preLead m = m.From' := Perennial.EtcdGrove.preLead_from (.inl Hty)
  | have hlead : Perennial.EtcdGrove.preLead m = m.From' := Perennial.EtcdGrove.preLead_from (.inr (.inl Hty))
  | have hlead : Perennial.EtcdGrove.preLead m = m.From' := Perennial.EtcdGrove.preLead_from (.inr (.inr Hty))
  | have hlead : Perennial.EtcdGrove.preLead m = W64 0 :=
      Perennial.EtcdGrove.preLead_none (by rw [Hty]; w32_ne) (by rw [Hty]; w32_ne) (by rw [Hty]; w32_ne)
  ihave Hgb := Perennial.EtcdGrove.preGate_bf c r id s m R.G0 R.G1 _ hbf hlead $$ Hgpre HG))

set_option hygiene false in
/-- (Q8 stage 1 slice 13) `StepEndG` of a step function's arm at the node's term, no step-down
(`hnbf`, `Hteq`, `Hty`, the role `Hrole` and the step function's result `Hres` in context). -/
macro "end_nobf" : tactic => `(tactic| exact Perennial.EtcdGrove.StepEndG.fn_nobf hnbf
  (by first
    | exact Perennial.EtcdGrove.notStale_of_le (by rw [Hteq]; exact Int.le_refl _)
    | exact Perennial.EtcdGrove.notStale_of_zero Hterm)
  (by rw [Hty]; w32_ne) (by rw [Hty]; w32_ne)
  (by first
    | exact Perennial.EtcdGrove.StepFnEnd.follower Hrole Hres
    | exact Perennial.EtcdGrove.StepFnEnd.candidate (.inl Hrole) Hres
    | exact Perennial.EtcdGrove.StepFnEnd.candidate (.inr Hrole) Hres
    | exact Perennial.EtcdGrove.StepFnEnd.leader Hrole Hres
    | (subst Hs1
       first
       | exact Perennial.EtcdGrove.StepFnEnd.follower Hrole Hres
       | exact Perennial.EtcdGrove.StepFnEnd.candidate (.inl Hrole) Hres
       | exact Perennial.EtcdGrove.StepFnEnd.candidate (.inr Hrole) Hres)))

set_option hygiene false in
/-- (Q8 stage 1 slice 13) `StepEndG` of a step function's arm after the preamble's step-down (`hbf`,
`hlead` of `bf_gate`, `Hty`, the step-down's `pvs` and the follower's result `Hres` in context). -/
macro "end_bf" : tactic => `(tactic| exact Perennial.EtcdGrove.StepEndG.fn_bf hbf hlead
  (by rw [Hty]; w32_ne) (by rw [Hty]; w32_ne) pvs (Perennial.EtcdGrove.StepFnEnd.follower rfl Hres))

set_option hygiene false in
/-- (2026-11-10, Q8 stage 1 slice 11) `stepLeader`'s premise that a traced node proposes no
configuration change (P3), at a branch of another type (`Hty`). -/
macro "p3_tac" : tactic => `(tactic| (intro Hc; exfalso; first
  | (rw [Hty] at Hc; exact absurd Hc (by w32_ne))
  | (rcases Hty3 with h | h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
  | (rcases Hty with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
  | (rcases Hty with h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))))

set_option hygiene false in
/-- (2026-11-12, trace-check implementation step 3, the design's §3.6 physical half) `stepLeader`'s and
`stepFollower`'s premise that a traced node steps no transfer request: `raft.Step.spec`'s (`Hxtr`), or
vacuous at a branch of another type (`Hty`, as `p3_tac`). -/
macro "xtr_tac" : tactic => `(tactic| first
  | exact fun h => Hxtr h
  | (intro Hc; exfalso; first
    | (rw [Hty] at Hc; exact absurd Hc (by w32_ne))
    | (rcases Hty3 with h | h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty3 with h | h | h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty with h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (simp_all [Perennial.EtcdGrove.MsgTransferLeader, Perennial.EtcdGrove.MsgProp,
        Perennial.EtcdGrove.MsgReadIndex, Perennial.EtcdGrove.MsgApp, Perennial.EtcdGrove.MsgHeartbeat])))

set_option hygiene false in
/-- (2026-11-24, #33 S4) `stepLeader`'s and `stepFollower`'s premise that a transfer request is
recorded as stepped (`NGhost.xs`): the transfer arm's (`Hxs`, set before the step), or vacuous at a
branch of another type (`Hty`, as `xtr_tac`). -/
macro "xs_tac" : tactic => `(tactic| first
  | exact fun _ => Hxs
  | exact fun _ _ => Hxs
  | exact fun _ => Hxs (.inr Hrole)
  | exact fun _ _ => Hxs (.inl Hrole)
  | exact fun _ h => absurd rfl h
  | (intro Hc; exfalso; first
    | (rw [Hty] at Hc; exact absurd Hc (by w32_ne))
    | (rcases Hty3 with h | h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty3 with h | h | h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty with h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (simp_all [Perennial.EtcdGrove.MsgTransferLeader, Perennial.EtcdGrove.MsgProp,
        Perennial.EtcdGrove.MsgReadIndex, Perennial.EtcdGrove.MsgApp, Perennial.EtcdGrove.MsgHeartbeat])))

set_option hygiene false in
/-- (2026-11-12, implementation step 3) `stepLeader`'s premise that a traced node stepping an append
response has no transferee: `raft.Step.spec`'s (`Hltr`), or vacuous at a branch of another type. -/
macro "ltr_tac" : tactic => `(tactic| first
  | exact fun h hx => Hltr h hx
  | (intro Hc _; exfalso; first
    | (rw [Hty] at Hc; exact absurd Hc (by w32_ne))
    | (rcases Hty3 with h | h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty3 with h | h | h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty with h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (simp_all [Perennial.EtcdGrove.MsgAppResp, Perennial.EtcdGrove.MsgProp,
        Perennial.EtcdGrove.MsgReadIndex, Perennial.EtcdGrove.MsgApp, Perennial.EtcdGrove.MsgHeartbeat])))

set_option hygiene false in
/-- (antithesis parity B1, option (b)) `stepLeader`'s premise that a caught-up transferee of a transfer
request is recorded (`NGhost.xt`): the transfer arm's (`Hxtx`, recorded before the step), or vacuous at
a branch of another type (`Hty`, as `xs_tac`). -/
macro "xtx_tac" : tactic => `(tactic| first
  | exact Hxtx Hrole
  | exact fun h => Hxtx h
  | (intro Hc; exfalso; first
    | (rw [Hty] at Hc; exact absurd Hc (by w32_ne))
    | (rcases Hty3 with h | h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty3 with h | h | h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty with h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty with h | h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (simp_all [Perennial.EtcdGrove.MsgTransferLeader, Perennial.EtcdGrove.MsgProp,
        Perennial.EtcdGrove.MsgReadIndex, Perennial.EtcdGrove.MsgApp, Perennial.EtcdGrove.MsgHeartbeat,
        Perennial.EtcdGrove.MsgAppResp])))

set_option hygiene false in
/-- (antithesis parity B1, option (b)) `stepLeader`'s premise that a transferee acknowledging the last
index is recorded (`NGhost.xt`): the append response's (`Hxta`, recorded before the step), or vacuous
at a branch of another type (`Hty`, as `xs_tac`). -/
macro "xta_tac" : tactic => `(tactic| first
  | exact fun _ => Hxta Hrole Hteq
  | exact fun h => Hxta h
  | (intro Hc; exfalso; first
    | (rw [Hty] at Hc; exact absurd Hc (by w32_ne))
    | (rcases Hty3 with h | h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty3 with h | h | h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty with h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty with h | h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (simp_all [Perennial.EtcdGrove.MsgTransferLeader, Perennial.EtcdGrove.MsgProp,
        Perennial.EtcdGrove.MsgReadIndex, Perennial.EtcdGrove.MsgApp, Perennial.EtcdGrove.MsgHeartbeat,
        Perennial.EtcdGrove.MsgAppResp])))

set_option hygiene false in
/-- (2026-11-30, #66 tier 2, T2 stage 2) `stepLeader.spec`'s append-response record premise, as `xta_tac`. -/
macro "aka_tac" : tactic => `(tactic| first
  | exact fun _ => Hak Hrole Hteq
  | exact fun h => Hak h
  | (intro Hc; exfalso; first
    | (rw [Hty] at Hc; exact absurd Hc (by w32_ne))
    | (rcases Hty3 with h | h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty3 with h | h | h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty with h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty with h | h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (simp_all [Perennial.EtcdGrove.MsgTransferLeader, Perennial.EtcdGrove.MsgProp,
        Perennial.EtcdGrove.MsgReadIndex, Perennial.EtcdGrove.MsgApp, Perennial.EtcdGrove.MsgHeartbeat,
        Perennial.EtcdGrove.MsgAppResp])))

set_option hygiene false in
/-- (2026-12-13, W02 `hBF` stage 3) `stepLeader.spec`'s sender-record premise (`PeRec`), as `aka_tac`: the
arm's `Hpe`, or vacuous by the message type. -/
macro "pe_tac" : tactic => `(tactic| first
  | exact Hpe
  | (intro Hc _; exfalso; rcases Hc with Hc | Hc <;> first
    | (rw [Hty] at Hc; exact absurd Hc (by w32_ne))
    | (rcases Hty3 with h | h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty3 with h | h | h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty with h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hty with h | h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne))
    | (simp_all [Perennial.EtcdGrove.MsgTransferLeader, Perennial.EtcdGrove.MsgProp,
        Perennial.EtcdGrove.MsgReadIndex, Perennial.EtcdGrove.MsgApp, Perennial.EtcdGrove.MsgHeartbeat,
        Perennial.EtcdGrove.MsgAppResp, Perennial.EtcdGrove.MsgHeartbeatResp])))

set_option hygiene false in
/-- (2026-10-22, D38a) `stepFollower`'s premise that a forwarded message (`MsgProp`, `MsgReadIndex`,
`MsgTransferLeader`) has no responses, at a branch that steps another type: vacuous, by the branch's
type hypothesis (as `notsnap_tac`). -/
macro "notfwd_tac" : tactic =>
  `(tactic| (intro hf; exfalso; rcases hf with hf | hf | hf <;> revert hf <;> first
    | nonsnap Hty | nonsnap Hty' | nonsnap Hty3 | nonsnap Hty2 | nonsnap Hty1
    | (intro hf; simp_all [Perennial.EtcdGrove.MsgProp, Perennial.EtcdGrove.MsgReadIndex,
        Perennial.EtcdGrove.MsgTransferLeader])))

/-- `RFrame s s'` (`StepLemmasR.lean`) for a branch's end state `s'` built from `s` by record
updates and the code's transition functions (2026-10-14, stage B7). -/
macro "rframe" : tactic =>
  `(tactic| first
    | exact Perennial.EtcdGrove.RFrame.refl _
    | (refine ⟨?_, ?_, ?_⟩ <;>
        first
        | rfl
        | (intro hrf; exact ⟨by assumption, rfl⟩)
        | (intro hrf
           simp_all [Perennial.EtcdGrove.becomeFollower, Perennial.EtcdGrove.becomeCandidate,
             Perennial.EtcdGrove.becomePrecandidate, Perennial.EtcdGrove.sendMsgs,
             Perennial.EtcdGrove.resetTo, Perennial.EtcdGrove.resetTo0,
             Perennial.EtcdGrove.heartbeatResult, Perennial.EtcdGrove.addReadState,
             Perennial.EtcdGrove.arriveState, Perennial.EtcdGrove.releasedState]
           done)
        | (simp [Perennial.EtcdGrove.becomeFollower, Perennial.EtcdGrove.becomeCandidate,
             Perennial.EtcdGrove.becomePrecandidate, Perennial.EtcdGrove.sendMsgs,
             Perennial.EtcdGrove.resetTo, Perennial.EtcdGrove.resetTo0,
             Perennial.EtcdGrove.heartbeatResult, Perennial.EtcdGrove.addReadState,
             Perennial.EtcdGrove.arriveState, Perennial.EtcdGrove.releasedState]; done)))

section stepEnd
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- (Q8 stage 1 slice 13) A message no older than the node's term is not stale (`StepEndG`). -/
theorem notStale_of_le {s : NState} {m : MessageM} (h : uint.Z s.term ≤ uint.Z m.Term') :
    ¬ StaleMsg s m := fun h' => by unfold StaleMsg at h'; omega

/-- An unstamped message is not stale. -/
theorem notStale_of_zero {s : NState} {m : MessageM} (h : m.Term' = W64 0) : ¬ StaleMsg s m :=
  fun h' => h'.1 h

/-- A `MsgVote`'s answer as the vote branches build it. -/
theorem vrespMsgOf_vote {id : w64} {s1 : NState} {m : MessageM} {rej : Bool} (h : m.Type' = MsgVote) :
    vrespMsgOf id s1 m rej = Msg.plain .voteResp id m.From' (if rej then s1.term else m.Term') rej := by
  simp [vrespMsgOf, h]

/-- A granted `MsgVote`'s end state. -/
theorem VoteEnd.grant' {id : w64} {s1 : NState} {m : MessageM} (hty : m.Type' = MsgVote)
    (h : VoteGrant s1 m) :
    VoteEnd id s1 m { sendMsgs s1 [Msg.plain .voteResp id m.From' m.Term' false] with vote := m.From' } :=
  .inl ⟨h, by rw [vrespMsgOf_vote hty]; rfl⟩

/-- A declined `MsgVote`'s end state. -/
theorem VoteEnd.reject' {id : w64} {s1 : NState} {m : MessageM} (hty : m.Type' = MsgVote)
    (h : ¬ VoteGrant s1 m) :
    VoteEnd id s1 m (sendMsgs s1 [Msg.plain .voteResp id m.From' s1.term true]) :=
  .inr ⟨h, by rw [vrespMsgOf_vote hty]; rfl⟩

/-- (#33 parity B1 (ii)) A `MsgPreVote`'s answer, as `vrespMsgOf` builds it. -/
theorem vrespMsgOf_prevote {id : w64} {s1 : NState} {m : MessageM} {rej : Bool} (h : m.Type' = MsgPreVote) :
    vrespMsgOf id s1 m rej = Msg.plain .preVoteResp id m.From' (if rej then s1.term else m.Term') rej := by
  have hv : m.Type' ≠ MsgVote := by rw [h]; w32_ne
  simp [vrespMsgOf, hv]

/-- (#33 parity B1 (ii)) A granted `MsgPreVote`'s end state: nothing recorded. -/
theorem PreVoteEnd.grant' {id : w64} {s : NState} {m : MessageM} (hty : m.Type' = MsgPreVote)
    (h : VoteGrant s m) :
    PreVoteEnd id s m (sendMsgs s [Msg.plain .preVoteResp id m.From' m.Term' false]) :=
  .inl ⟨h, by rw [vrespMsgOf_prevote hty]; rfl⟩

/-- (#33 parity B1 (ii)) A declined `MsgPreVote`'s end state. -/
theorem PreVoteEnd.reject' {id : w64} {s : NState} {m : MessageM} (hty : m.Type' = MsgPreVote)
    (h : ¬ VoteGrant s m) :
    PreVoteEnd id s m (sendMsgs s [Msg.plain .preVoteResp id m.From' s.term true]) :=
  .inr ⟨h, by rw [vrespMsgOf_prevote hty]; rfl⟩

/-- The step function's end state, without a step-down (`preState` is `s`). -/
theorem StepEndG.fn_nobf {c : CfgM} {id : w64} {m : MessageM} {ents : List EntryM} {ctx : List w8}
    {s s' : NState} (hnbf : ¬ PreBF m s) (hns : ¬ StaleMsg s m) (hh : m.Type' ≠ MsgHup)
    (hv : m.Type' ≠ MsgVote) (h : StepFnEnd c id s m ents ctx s') : StepEndG c id m ents ctx s s' :=
  StepEndG.fn hns hh hv ∅ (by rw [preState_nobf hnbf]; exact h)

/-- The step function's end state, after the preamble's step-down. -/
theorem StepEndG.fn_bf {c : CfgM} {id : w64} {m : MessageM} {ents : List EntryM} {ctx : List w8}
    {s s' : NState} {lead : w64} (hbf : PreBF m s) (hl : preLead m = lead) (hh : m.Type' ≠ MsgHup)
    (hv : m.Type' ≠ MsgVote) (pvs : GMap w64 Progress)
    (h : StepFnEnd c id { becomeFollower s m.Term' lead with prvals := pvs } m ents ctx s') :
    StepEndG c id m ents ctx s s' :=
  StepEndG.fn (notStale_of_le (Int.le_of_lt hbf.1)) hh hv pvs (by rw [preState_bf' hbf hl]; exact h)

end stepEnd

section cfg_eq
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- `stepFollower` leaves the configuration (since 2026-10-28, stage U0, a `MsgSnap` too). -/
theorem FollowerStepResultC.cfg {c : CfgM} {scfg : CSLists} {id : w64} {s : NState}
    {m : MessageM} {ents : List EntryM} {sv : SnapshotM} {dropped : Bool}
    {s' : NState} {c' : CfgM} {cl : List w8} (h : m.Type' ≠ MsgSnap)
    (H : FollowerStepResultC c scfg id s m ents sv dropped s' c' cl) : c' = c := by
  exact H.1

/-- `stepCandidate` leaves the configuration (since stage U0, a `MsgSnap` too). -/
theorem CandidateStepResultC.cfg {c : CfgM} {scfg : CSLists} {id : w64} {s : NState}
    {m : MessageM} {ents : List EntryM} {sv : SnapshotM} {dropped : Bool}
    {s' : NState} {c' : CfgM} {cl : List w8} (h : m.Type' ≠ MsgSnap)
    (H : CandidateStepResultC c scfg id s m ents sv dropped s' c' cl) : c' = c := by
  exact H.1

end cfg_eq

example [GooseExts] (m : MessageM)
    (Hty : m.Type' = MsgBeat ∨ m.Type' = MsgAppResp ∨ m.Type' = MsgHeartbeatResp ∨
    m.Type' = MsgCheckQuorum) :
    m.Type' ≠ MsgSnap := by nonsnap Hty
example [GooseExts] (m : MessageM) (Hty : m.Type' = MsgHeartbeat) :
    m.Type' ≠ MsgSnap := by nonsnap Hty

section base
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- Rocq `STEP_POSTULATES`: the callee specs the branches are proved from. (2026-11-10, Q8 stage 1
slice 11; until then the untraced instances of the hook paths' specs) the gated specs, one for both
modes, and the receive hook's gated form (`traceReceiveMessage.gated`). -/
structure raft.Step.Postulates : Prop where
  hup : raft.hup.spec (GF := GF) (hG := hG)
  becomeFollower : raft.becomeFollower.spec (GF := GF) (hG := hG)
  voteRespMsgType : voteRespMsgType.spec (GF := GF) (hG := hG)
  send : raft.send.spec (GF := GF) (hG := hG)
  stepCandidate : stepCandidate.spec (GF := GF) (hG := hG)
  /-- A `MsgVoteResp` falls through `Step`'s type switch to `r.step(m)`, which is any
  of the three depending on the role -- on `m.Term > r.Term` the term preamble has
  already run `becomeFollower`. -/
  stepFollower : stepFollower.spec (GF := GF) (hG := hG)
  stepLeader : stepLeader.spec (GF := GF) (hG := hG)
  traceReceiveMessage : traceReceiveMessage.gatedTriple (GF := GF) (hG := hG)
  lastEntryID : raftLog.lastEntryID.spec (GF := GF) (hG := hG)
  isUpToDate : raftLog.isUpToDate.spec (GF := GF) (hG := hG)
  -- the storage acknowledgements (2026-10-05)
  stableTo : raftLog.stableTo.spec (GF := GF) (hG := hG)
  appliedTo : raft.appliedTo.spec (GF := GF) (hG := hG)
  -- (D22 S-d2, 2026-10-21) a snapshot's acknowledgement
  appliedSnap : raft.appliedSnap.spec (GF := GF) (hG := hG)
  reduceUncommittedSize : raft.reduceUncommittedSize.spec (GF := GF) (hG := hG)
  entsSize : entsSize.spec (GF := GF) (hG := hG)
  payloadsSize : payloadsSize.spec (GF := GF) (hG := hG)

/-- What `raft.Step.spec`'s postcondition hands to `Φ`: the continuation every dispatch
lemma below ends in. `s` is the state the step starts from, `c` its configuration
(2026-10-14, reconfiguration stage B7: the struct at `c`, the configuration afterwards `c'`
`c` but after a `MsgSnap`; the ghost state in the mode `md`, afterwards in `md'`, the step in
the mode's model, `GMode.StepOut`). -/
def stepPost (γ : RaftNames) (md : GMode) (c : CfgM) (r : Loc) (id : w64) (s : NState)
    (m : MessageM) (Gq : NState → IProp GF) (Φ : val → IProp GF) : IProp GF :=
  -- (2026-10-14, stage R) the later credit of `raft.Step`'s precondition, for the branch's
  -- ghost step (`ghost_step_md`: the commit invariant's registry half opened around it)
  iprop(£ 1 ∗ ∀ (err : GoInterface) (s' : NState) (c' : CfgM) (md' : GMode),
    ("Hphys" ∷ ownRaftPhysCV c' c'.voters r id s' ∗
     "Hghost" ∷ ownStepGhost γ md' c' id s' ∗
     "%Hwf'" ∷ ⌜NStateWf s'⌝ ∗
     "%Hrefines" ∷ ⌜md.StepOut c id m s s' md'⌝ ∗
     "%Hcfg'" ∷ ⌜m.Type' ≠ MsgSnap → c' = c⌝ ∗
     "%Hframe" ∷ ⌜m.Type' ≠ MsgSnap → NetFrame s s'⌝ ∗
     "%Hterm" ∷ ⌜m.Type' ≠ MsgSnap → TermStep m s s'⌝ ∗
     "%Hresp" ∷ ⌜RespStep m s s'⌝ ∗
     -- (2026-12-01, #66 T3, helper s) the log grown only by entries of the node's term (no
     -- `MsgApp` reaches `stepPost`: `stepPostT`)
     "%Hlogg" ∷ ⌜LogG s s'⌝ ∗
     "Herr" ∷ (⌜err = interface.nil⌝ ∨
               (⌜m.Type' = MsgProp⌝ ∗ globalAddr ErrProposalDropped ↦□ err)) ∗
     -- (Q8 stage 1 slice 11) the caller's resource
     "HG" ∷ Gq s') -∗ Φ #err)

/-- (D22 S-d3b, 2026-10-21) `stepPost` with one more pure fact `P` of the state afterwards: a
`MsgApp`'s `AppTrunc` (`dispatch_App`'s continuation, `finish_branchT`). -/
def stepPostT (γ : RaftNames) (md : GMode) (c : CfgM) (r : Loc) (id : w64) (s : NState)
    (m : MessageM) (P : NState → Prop) (Gq : NState → IProp GF) (Φ : val → IProp GF) : IProp GF :=
  iprop(£ 1 ∗ ∀ (err : GoInterface) (s' : NState) (c' : CfgM) (md' : GMode),
    ("Hphys" ∷ ownRaftPhysCV c' c'.voters r id s' ∗
     "Hghost" ∷ ownStepGhost γ md' c' id s' ∗
     "%Hwf'" ∷ ⌜NStateWf s'⌝ ∗
     "%Hrefines" ∷ ⌜md.StepOut c id m s s' md'⌝ ∗
     "%Hcfg'" ∷ ⌜m.Type' ≠ MsgSnap → c' = c⌝ ∗
     "%Hframe" ∷ ⌜m.Type' ≠ MsgSnap → NetFrame s s'⌝ ∗
     "%Hterm" ∷ ⌜m.Type' ≠ MsgSnap → TermStep m s s'⌝ ∗
     "%Hresp" ∷ ⌜RespStep m s s'⌝ ∗
     "%HP" ∷ ⌜P s'⌝ ∗
     "Herr" ∷ (⌜err = interface.nil⌝ ∨
               (⌜m.Type' = MsgProp⌝ ∗ globalAddr ErrProposalDropped ↦□ err)) ∗
     -- (Q8 stage 1 slice 11) the caller's resource
     "HG" ∷ Gq s') -∗ Φ #err)

/-- (2026-10-20, D22 S-c) `stepPost` for a `MsgSnap` holding the snapshot `sn`: what the spec says of
a snapshot's step (`SnapStep`, `raft.Step.spec`), which `stepPost` does not carry, and the
configuration kept (since 2026-10-28, stage U0; until then the snapshot's after a restore,
`SnapCfgOut`); `dispatch_Snap`'s continuation. -/
def snapPost (γ : RaftNames) (md : GMode) (c : CfgM) (r : Loc) (id : w64) (s : NState)
    (m : MessageM) (sn : Option SnapshotM) (Gq : NState → IProp GF) (Φ : val → IProp GF) : IProp GF :=
  iprop(£ 1 ∗ ∀ (err : GoInterface) (s' : NState) (c' : CfgM) (md' : GMode),
    ("Hphys" ∷ ownRaftPhysCV c' c'.voters r id s' ∗
     "Hghost" ∷ ownStepGhost γ md' c' id s' ∗
     "%Hwf'" ∷ ⌜NStateWf s'⌝ ∗
     "%Hrefines" ∷ ⌜md.StepOut c id m s s' md'⌝ ∗
     "%Hresp" ∷ ⌜RespStep m s s'⌝ ∗
     "%Hsnapfr" ∷ ⌜SnapStep m s s' ∧ c' = c ∧
                   -- (D22 S-d3b) what it did to the log
                   ∀ sv, sn = some sv → SnapLogStep sv m s s'⌝ ∗
     "%Herr" ∷ ⌜err = interface.nil⌝ ∗
     -- (Q8 stage 1 slice 11) the caller's resource
     "HG" ∷ Gq s') -∗ Φ #err)

/-- What the dynamic mode's update needs of a step from `s` to `s'` (`DynHyp`), given the
invariant: from `raft.Step`'s premises (`GMode.Pre.dynHyp`). (2026-12-04, raft boot-pending route
(A)) With the configuration tie at the struct's configuration `c` (`GMode.Tie`; until then
`ghostRestM`'s). -/
def DynHypFor (md : GMode) (c : CfgM) (m : MessageM) (s s' : NState) : Prop :=
  ∀ (dec : CCDec) (c0 : CCState) (h0 : CfgOk c0) (g : RGh), md = .dyn dec c0 h0 g →
    ∀ d' : CCDec, RInv d' c0 (rOf s g) →
      (g.cfg.cfg = c ∨ BootFol s) ∧ DynHyp (effDec dec g.decs) m s s' g

section u0
variable [GooseExts]

/-- `PreCandStep` from its pre-candidate clause, the snapshot/role one by `srb_tac` (2026-10-28,
stage U0). -/
theorem PreCandStep.mk' {m : MessageM} {s s' : NState}
    (h1 : s'.role = .preCandidate → s'.term = s.term ∧
      ((s.role = .preCandidate ∧ PreKeep s s') ∨ (m.Type' = MsgHup ∧ HupFact s s')))
    (h2 : SnapRoleBack s s' := by srb_tac) (h3 : RoleUp m s s' := by ru_tac) :
    PreCandStep m s s' := ⟨h1, h2, h3⟩

/-- (2026-10-28, stage U0) What `hup` leaves (`HupGuard`), its log kept: a campaign checked that no
snapshot is pending. -/
theorem HupGuard.snapRoleBack [GoGlobalContext] [GoSemanticsFunctions] {c : CfgM}
    {id : w64} {t : CampaignType} {s s' : NState} (h : HupGuard c id t s s') (hl : s'.logst = s.logst) :
    SnapRoleBack s s' := fun h1 h2 => by
  rcases h with ⟨-, rfl⟩ | ⟨⟨-, -, Hsn, -⟩, -⟩
  · exact ⟨h1, h2⟩
  · exact absurd (by rw [hl]; exact Hsn) h2

/-- (2026-11-12, trace-check implementation step 3) `RoleUp` of a campaign by `hup` at `sb` (the start
state `s`, or a step-down of it: its log, and a follower or `s`'s role), with the log facts of `s`. -/
theorem HupGuard.roleUp [GoGlobalContext] [GoSemanticsFunctions] {c : CfgM} {id : w64} {m : MessageM}
    {t : CampaignType} {s sb s' : NState} (h : HupGuard c id t sb s') (hl : s'.logst = sb.logst) (hb : sb.logst = s.logst)
    (hr : sb.role = s.role ∨ sb.role = .follower) (hty : m.Type' = MsgHup ∨ m.Type' = MsgTimeoutNow)
    (hlogf : (s.logst.snap = none → uint.Z s.logst.prev.index' ≤ uint.Z s.logst.applied) ∧
      uint.Z s.logst.applied ≤ uint.Z s.logst.committed ∧ uint.Z s.logst.committed + 1 < 2 ^ 64) :
    RoleUp m s s' := fun h1 h2 => by
  rcases h with ⟨-, rfl⟩ | ⟨⟨-, -, Hsn, Hno⟩, -⟩
  · rcases hr with hr | hr
    · exact absurd (hr.trans h2) h1
    · exact absurd hr h1
  · rw [hb] at Hsn Hno
    exact ⟨hty, hl.trans hb, Hsn, Hno, hlogf.1 Hsn, hlogf.2.1, hlogf.2.2⟩

end u0

/-- (2026-11-10, Q8 stage 1 slice 14) A resource indexed by the outbox (the caller's, `stepOut R`), at
the outbox of the struct's state (`iframe` matches it syntactically: an outbox written as
`s.outbox ++ l` and the state's, `(sendMsgs s l).outbox`, differ). -/
theorem phys_idx {c : CfgM} {r : Loc} {id : w64} (G : List Msg → IProp GF) {s1 : NState}
    {o : List Msg} :
    ⊢ ownRaftPhysCV (GF := GF) c c.voters r id s1 -∗ G o -∗ ⌜o = s1.outbox⌝ -∗
      ownRaftPhysCV c c.voters r id s1 ∗ G s1.outbox := by
  iintro Hp HG %h
  subst h
  iframe

set_option hygiene false in
/-- (slice 14) `phys_idx` on `Hphys` and `h` (`HG` by default): `h` at the outbox of `Hphys`'s state. -/
syntax "phys_idx " ident : tactic
set_option hygiene false in
macro_rules
  | `(tactic| phys_idx $h:ident) => `(tactic| (
    icases Perennial.EtcdGrove.phys_idx _ $$ Hphys $h:ident [] with ⟨Hphys, $h:ident⟩
    · ipureintro
      first
      | rfl
      | simp only [Perennial.EtcdGrove.sendMsgs, List.append_assoc, List.append_nil]
      | simp [Perennial.EtcdGrove.sendMsgs]))

set_option hygiene false in
@[inherit_doc «tacticPhys_idx_»]
macro "phys_out" : tactic => `(tactic| phys_idx HG)

namespace StepProof

/-- The frame and the term step of a branch that keeps the term and the log's fields
`NetFrame` and `TermStep` are about (each `rfl` for a state built by record updates
that do not touch them). -/
theorem keep_frame {m : MessageM} {s s' : NState} (ht : s'.term = s.term)
    (ha : s'.logst.applying = s.logst.applying) (hs : s'.logst.snap = s.logst.snap)
    (hu : s'.logst.unpersisted = s.logst.unpersisted)
    (hi : s'.logst.inprogress = s.logst.inprogress)
    (hp : s'.logst.prev = s.logst.prev := by rfl)
    (hst : logStoreRec s'.logst = logStoreRec s.logst := by rfl)
    (hsg : s'.logst.storage = s.logst.storage := by rfl)
    (hpv : s'.prevote = s.prevote := by rfl) (hg : s'.gh = s.gh := by rfl)
    (hpc : PreCandStep m s s' := by pc_tac)
    (hfl : s'.logst.fl = s.logst.fl := by rfl) (hap : s'.logst.applied = s.logst.applied := by rfl) :
    NetFrame s s' ∧ TermStep m s s' :=
  ⟨⟨ha, hs, hu, hp, hst, hsg, hpv, hg, hfl, by rw [hap]; exact Int.le_refl _⟩, TermStep.of_term ht (fun _ => by rw [hi]; exact Int.le_refl _) hpc⟩

/-- The same, for a branch that keeps the whole log. -/
theorem keep_frame_logst {m : MessageM} {s s' : NState} (ht : s'.term = s.term)
    (hl : s'.logst = s.logst) (hpv : s'.prevote = s.prevote := by rfl)
    (hg : s'.gh = s.gh := by rfl) (hpc : PreCandStep m s s' := by pc_tac) :
    NetFrame s s' ∧ TermStep m s s' := by
  exact keep_frame ht (by rw [hl]) (by rw [hl]) (by rw [hl]) (by rw [hl]) (by rw [hl])
    (by rw [hl]) (by rw [hl]) hpv hg hpc (by rw [hl]) (by rw [hl])

/-- The same, for a branch that steps down to the message's term (`becomeFollower`) and
keeps the rest. -/
theorem stepdown_frame {m : MessageM} {s s' : NState} (hup : m.Type' ≠ MsgHup)
    (Hle : uint.Z s.term ≤ uint.Z s'.term) (ht : s'.term = m.Term')
    (ha : s'.logst.applying = s.logst.applying) (hs : s'.logst.snap = s.logst.snap)
    (hu : s'.logst.unpersisted = s.logst.unpersisted)
    (hi : s'.logst.inprogress = s.logst.inprogress)
    (hp : s'.logst.prev = s.logst.prev := by rfl)
    (hst : logStoreRec s'.logst = logStoreRec s.logst := by rfl)
    (hsg : s'.logst.storage = s.logst.storage := by rfl)
    (hpv : s'.prevote = s.prevote := by rfl) (hg : s'.gh = s.gh := by rfl)
    (hpc : PreCandStep m s s' := by pc_tac)
    (hfl : s'.logst.fl = s.logst.fl := by rfl) (hap : s'.logst.applied = s.logst.applied := by rfl) :
    NetFrame s s' ∧ TermStep m s s' :=
  ⟨⟨ha, hs, hu, hp, hst, hsg, hpv, hg, hfl, by rw [hap]; exact Int.le_refl _⟩, TermStep.of_le hup Hle (by rw [ht]; exact Int.le_refl _)
    (fun _ => by rw [hi]; exact Int.le_refl _) hpc⟩

/-- The same, with the stepped-down state named (`s1`) and the branch's end state built
from it without touching its term or log. -/
theorem stepdown_frame' {m : MessageM} {s s1 s' : NState} {l : w64}
    {pvs : GMap w64 Progress} (hup : m.Type' ≠ MsgHup) (Hgt : uint.Z s.term < uint.Z m.Term')
    (Hs1 : s1 = { becomeFollower s m.Term' l with prvals := pvs })
    (ht : s'.term = s1.term) (hl : s'.logst = s1.logst)
    (hpv : s'.prevote = s1.prevote := by rfl) (hg : s'.gh = s1.gh := by rfl)
    (hpc : PreCandStep m s s' := by pc_tac) :
    NetFrame s s' ∧ TermStep m s s' := by
  subst Hs1
  exact stepdown_frame hup (by rw [ht]; exact Int.le_of_lt Hgt) (ht.trans rfl)
    (by rw [hl]; rfl) (by rw [hl]; rfl) (by rw [hl]; rfl) (by rw [hl]; rfl) (by rw [hl]; rfl)
    (by rw [hl]; rfl) (by rw [hl]; rfl) hpv hg hpc (by rw [hl]; rfl) (by rw [hl]; rfl)

/-- A leader's read-only state is as the read-index code needs it (`RdOk`, 2026-10-13),
and its term is nonzero. -/
theorem ghost_rdOk (γ : RaftNames) (id : w64) (s : NState) (Hr : s.role = .leader)
    {md : Bool} (V : GSet w64) :
    ⊢ ownRaftGhost (GF := GF) γ id (toPState s) md -∗ ⌜RdOk V s.rd ∧ s.term ≠ W64 0⌝ := by
  iintro Hown
  have Hpr : (toPState s).role = .leader := by simp [toPState, Hr, proleRole]
  have Hrd : (toPState s).rd = s.rd := by simp [toPState, Hr]
  ihave %Hnz := ownRaftGhost_term_nz γ id (toPState s) (by rw [Hpr]; decide) $$ Hown
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  ihave %Hf := rdOwn_rdFacts γ id (toPState s) Hpr $$ Hrd
  rw [Hrd] at Hf
  ipureintro
  obtain ⟨H1, H2, H3⟩ := Hf
  refine ⟨⟨fun v _ => ?_, H2, H3⟩, Hnz⟩
  cases h : s.rd.ro.acks !! v with
  | none =>
    have := uint_Z_nonneg s.rd.ro.confirmed
    have h0 : uint.Z (W64 0 : w64) = 0 := by decide
    simp only [Option.getD_none]; omega
  | some a =>
    simp only [Option.getD_some]
    have := H1 v a h
    have := uint_nat_eq a
    have := uint_nat_eq s.rd.ro.confirmed
    omega

/-- A heartbeat response's context, at the leader of its term (2026-10-13): empty, or eight
bytes holding a position the queue reaches -- what `recvAck`/`maybeAdvance` need. -/
theorem ghost_hbResp_ctx (γ : RaftNames) (id : w64) (s : NState) (m : MessageM)
    (ents : List EntryM) (ctx : List w8) (Hr : s.role = .leader) (Hto : m.To' = id)
    (Hteq : m.Term' = s.term) {md : Bool} :
    ⊢ ownRaftGhost (GF := GF) γ id (toPState s) md -∗ isMessage γ (absMsg .heartbeatResp m ents ctx) -∗
      ⌜(ctx = [] ∨ 8 ≤ ctx.length) ∧
        (ctx ≠ [] → uint.Z (leToU64 (ctx.take 8))
                      ≤ uint.Z s.rd.ro.confirmed + (s.rd.ro.pending.length : Int))⌝ := by
  iintro Hown #Hm
  have Hpr : (toPState s).role = .leader := by simp [toPState, Hr, proleRole]
  have Hrd : (toPState s).rd = s.rd := by simp [toPState, Hr]
  unfold isMessage
  simp only [absMsg, absMsgFrom]
  icases Hm with (%H0 | ⟨%q, %recs0, %Hq, #Hlb⟩)
  · ipureintro; exact ⟨.inl H0, fun h => absurd H0 h⟩
  · obtain ⟨Hcq, Hack⟩ := Hq
    iunfold ownRaftGhost at Hown
    icases Hown with ⟨%γv, %voted, %kl, H⟩
    iNamed H
    rw [Hto, Hteq]
    ihave %Hpos := rdOwn_hbResp_pos γ id (toPState s) Hpr recs0 q Hack.1 $$ Hrd [Hlb]
    · rw [show (toPState s).term = s.term from rfl]; iexact Hlb
    rw [Hrd] at Hpos
    ipureintro
    have hl : (u64Le q).length = 8 := u64Le_length _
    refine ⟨.inr (by rw [Hcq, hl]; exact Nat.le_refl 8), fun _ => ?_⟩
    rw [Hcq, List.take_of_length_le (Nat.le_of_eq hl), u64Le_to_word]
    have := uint_nat_eq q
    have := uint_nat_eq s.rd.ro.confirmed
    omega

/-- The one ghost update of a branch, in the mode `md`: `recv` the incoming messages, each
`isMessage` with (2026-12-01, T2 phase 4b) its F3 (`recvMsg`); their read credits (`Hcr`). (2026-11-12, G3 (a): split out of `ghost_step_md`, for the
automatic leave, whose message is legitimately sent only at an untraced node.) -/
theorem ghost_step_mdL (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (m : MessageM)
    (s s' : NState) (recv : List Msg) (n : Nat) (B : Int) (HB : B < 2 ^ 64)
    (Hstep : StepCD c id B m s recv s') (Hdh : DynHypFor md c m s s')
    (Hn : rdCount recv ≤ n) (Hng : s'.gh = s.gh ∧ s'.logst.storage = s.logst.storage)
    (Hot : OutTrStep s s' := by outtr_tac) :
    ⊢ notCrashed -∗ ⧖ (B.toNat - γ.reBoot.length) -∗ ([∗list] m ∈ recv, recvMsg (GF := GF) γ m) -∗
      rdCred γ n -∗ msgsTks γ recv -∗
      £ 1 -∗ ownRaftGhost γ id (toPState s) md.isDyn -∗
      ghostRest γ md c id s ={⊤}=∗
      notCrashed ∗ ∃ md', ⌜md.StepOut c id m s s' md'⌝ ∗ ownStepGhost γ md' c id s' := by
  iintro Hnc #Hrc Hall Hcr Htk Hlc Hg Hrest
  ihave Hc := (rdCred_split γ (rdCount recv) (n - rdCount recv)).1 $$ [Hcr]
  · rw [show rdCount recv + (n - rdCount recv) = n by omega]; iexact Hcr
  icases Hc with ⟨Hc, -⟩
  imod ghost_stepCD γ md c id m B HB s recv s' Hstep Hdh Hng Hot $$ Hnc Hrc Hall Hc Htk Hlc Hg Hrest
    with ⟨Hnc, %md', %Hout, Hg, Hrest⟩
  imodintro
  iframe Hnc
  iexists md'
  isplitr
  · ipureintro; exact Hout
  unfold ownStepGhost
  iframe

/-- `ghost_step_mdL` for messages all of one abstraction `a`. -/
theorem ghost_step_md (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (m : MessageM)
    (s s' : NState) (a : Msg) (recv : List Msg) (n : Nat) (B : Int) (HB : B < 2 ^ 64)
    (Hrecv : ∀ m' ∈ recv, m' = a) (Hstep : StepCD c id B m s recv s') (Hdh : DynHypFor md c m s s')
    (Hn : rdCount recv ≤ n) (Hng : s'.gh = s.gh ∧ s'.logst.storage = s.logst.storage)
    -- (Q8 stage 1 slice 10) the new outbox's messages, traced (`NsLink`'s `OutTr`)
    (Hot : OutTrStep s s' := by outtr_tac) :
    ⊢ notCrashed -∗ ⧖ (B.toNat - γ.reBoot.length) -∗ isMessage (GF := GF) γ a -∗ msgF3 γ a -∗
      rdCred γ n -∗ msgsTks γ recv -∗
      £ 1 -∗ ownRaftGhost γ id (toPState s) md.isDyn -∗
      ghostRest γ md c id s ={⊤}=∗
      notCrashed ∗ ∃ md', ⌜md.StepOut c id m s s' md'⌝ ∗ ownStepGhost γ md' c id s' := by
  iintro Hnc #Hrc #Hm0 #Hf Hcr Htk Hlc Hg Hrest
  ihave #Hm : recvMsg (GF := GF) γ a $$ []
  · unfold recvMsg; iframe Hm0 Hf
  ihave #Hall : ([∗list] m ∈ recv, recvMsg (GF := GF) γ m) $$ []
  · iapply (BigSepL.bigSepL_intro (P := iprop(□ recvMsg (GF := GF) γ a))
      (fun k x hx => by
        rw [Hrecv x (List.mem_of_getElem? hx)]
        exact intuitionistically_elim))
    iexact Hm
  iapply ghost_step_mdL γ md c id m s s' recv n B HB Hstep Hdh Hn Hng Hot $$ Hnc Hrc Hall Hcr Htk Hlc Hg
    Hrest

/-- (2026-12-01, T2 phase 4b) F3 reads no context. -/
theorem msgF3_absMsg_ctx (γ : RaftNames) (ty : MsgType) (m : MessageM) (ents : List EntryM)
    (ctx : List w8) : msgF3 (GF := GF) γ (absMsg ty m ents ctx) = msgF3 γ (absMsg ty m ents) := by
  unfold msgF3 absMsg absMsgFrom; rfl

/-- (2026-12-01, T2 phase 4b) `ghost_step_md` for an abstraction neither an append request nor a
snapshot (its F3 `True`). -/
theorem ghost_step_mdN (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (m : MessageM)
    (s s' : NState) (a : Msg) (recv : List Msg) (n : Nat) (B : Int) (HB : B < 2 ^ 64)
    (Hrecv : ∀ m' ∈ recv, m' = a) (Hstep : StepCD c id B m s recv s') (Hdh : DynHypFor md c m s s')
    (Hn : rdCount recv ≤ n) (Hng : s'.gh = s.gh ∧ s'.logst.storage = s.logst.storage)
    (Hot : OutTrStep s s' := by outtr_tac)
    (Hn3 : a.ty ≠ .app ∧ a.ty ≠ .snap := by simp [absMsg, absMsgFrom]) :
    ⊢ notCrashed -∗ ⧖ (B.toNat - γ.reBoot.length) -∗ isMessage (GF := GF) γ a -∗ rdCred γ n -∗ msgsTks γ recv -∗
      £ 1 -∗ ownRaftGhost γ id (toPState s) md.isDyn -∗
      ghostRest γ md c id s ={⊤}=∗
      notCrashed ∗ ∃ md', ⌜md.StepOut c id m s s' md'⌝ ∗ ownStepGhost γ md' c id s' := by
  iintro Hnc #Hrc #Hm Hcr Htk Hlc Hg Hrest
  ihave #Hf := msgF3_of_ne (GF := GF) γ a Hn3
  iapply ghost_step_md γ md c id m s s' a recv n B HB Hrecv Hstep Hdh Hn Hng Hot $$ Hnc Hrc Hm Hf Hcr Htk
    Hlc Hg Hrest

/-- The same, for a branch that receives nothing. -/
theorem ghost_step_md0 (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (m : MessageM)
    (s s' : NState) (Hstep : StepCD c id (plogLastIndexZ (toPState s).base (toPState s).log) m s [] s')
    (Hdh : DynHypFor md c m s s') (Hng : s'.gh = s.gh ∧ s'.logst.storage = s.logst.storage)
    -- (Q8 stage 1 slice 10) the new outbox's messages, traced (`NsLink`'s `OutTr`)
    (Hot : OutTrStep s s' := by outtr_tac) :
    ⊢ notCrashed -∗ £ 1 -∗ ownRaftGhost (GF := GF) γ id (toPState s) md.isDyn -∗ ghostRest γ md c id s ={⊤}=∗
      notCrashed ∗ ∃ md', ⌜md.StepOut c id m s s' md'⌝ ∗ ownStepGhost γ md' c id s' := by
  iintro Hnc Hlc Hg Hrest
  -- (2026-10-18, D19b stage 5) a step that creates no entry, at the node's last index
  ihave ⟨#Hlr, %HB⟩ := ownRaftGhost_lastRec γ id (toPState s) $$ Hg
  imod lastRec_receipt γ _ $$ Hlr with #Hrc
  imod rdCred_zero (GF := GF) γ with Hcr
  imod ghost_stepCD γ md c id m _ HB s [] s' Hstep Hdh Hng Hot $$ Hnc Hrc [] [Hcr] [] Hlc Hg Hrest
    with ⟨Hnc, %md', %Hout, Hg, Hrest⟩
  · iapply (BigSepL.bigSepL_nil (Φ := fun _ m => recvMsg (GF := GF) γ m)).2
    iempintro
  · rw [show rdCount ([] : List Msg) = 0 from rfl]; iexact Hcr
  · iapply msgsTks_nil
  imodintro
  iframe Hnc
  iexists md'
  isplitr
  · ipureintro; exact Hout
  unfold ownStepGhost
  iframe

/-- (D22 S-d2, 2026-10-21) `ghost_step_md0` in the static mode, from the protocol step alone (a
snapshot's acknowledgement, which moves `applied` and drops the pending snapshot, so that no frame
step of the dynamic model's `rOf` is one; the dynamic mode takes no snapshot). -/
theorem ghost_step_static0 (γ : RaftNames) (c : CfgM) (id : w64) (m : MessageM) (s s' : NState)
    (Hstep : StepC c id (plogLastIndexZ (toPState s).base (toPState s).log) (toPState s) []
      (toPState s'))
    (Hng : s'.gh = s.gh ∧ s'.logst.storage = s.logst.storage)
    -- (Q8 stage 1 slice 10) the new outbox's messages, traced (`NsLink`'s `OutTr`)
    (Hot : OutTrStep s s' := by outtr_tac) :
    ⊢ notCrashed -∗ £ 1 -∗ ownRaftGhost (GF := GF) γ id (toPState s) GMode.static.isDyn -∗
      ghostRest γ .static c id s ={⊤}=∗
      notCrashed ∗ ⌜GMode.static.StepOut c id m s s' .static⌝ ∗ ownStepGhost γ .static c id s' := by
  iintro Hnc Hlc Hg Hrest
  ihave ⟨#Hlr, %HB⟩ := ownRaftGhost_lastRec γ id (toPState s) $$ Hg
  imod lastRec_receipt γ _ $$ Hlr with #Hrc
  imod rdCred_zero (GF := GF) γ with Hcr
  iunfold ghostRest at Hrest
  icases Hrest with ⟨%Hnl, Hrm, #Hcl, #Hw, #Hx⟩
  ihave %HC : ⌜CfgStatic γ c ∧ TrackedOk γ c id⌝ $$ [Hrm]
  · simp only [ghostRestM]; iexact Hrm
  ihave #Hnil : ([∗list] x ∈ ([] : List Msg), isMessage (GF := GF) γ x) $$ []
  · iapply (BigSepL.bigSepL_nil (Φ := fun _ m => isMessage (GF := GF) γ m)).2
    iempintro
  ihave #Hw' := leadW_stepC γ c id _ (toPState s) [] (toPState s') Hstep $$ Hnil Hw
  ihave #HnilR : ([∗list] x ∈ ([] : List Msg), recvMsg (GF := GF) γ x) $$ []
  · iapply (BigSepL.bigSepL_nil (Φ := fun _ m => recvMsg (GF := GF) γ m)).2
    iempintro
  imod ownRaftGhost_stepC γ c HC.1 id HC.2 _ HB (toPState s) [] (toPState s') Hstep $$ Hnc Hrc HnilR
    [Hcr] [] Hlc Hg with ⟨Hnc, Hg⟩
  · rw [show rdCount ([] : List Msg) = 0 from rfl]; iexact Hcr
  · iapply msgsTks_nil
  imodintro
  iframe Hnc
  isplitr
  · ipureintro; exact ⟨rfl, _, [], Hstep⟩
  unfold ownStepGhost
  iframe Hg
  iunfold ghostRest
  isplitr
  · ipureintro; exact Hnl.step Hng.1 Hot
  isplitr
  · simp only [ghostRestM]; ipureintro; exact HC
  rw [show certLink (GF := GF) γ s'.gh.sn = certLink γ s.gh.sn by rw [Hng.1],
    show xfW (GF := GF) γ s' = xfW γ s by unfold xfW xtW akW peW; rw [Hng.1]]
  iframe Hcl Hw' Hx

/-- (2026-10-28, stage U0) `ghost_step_static0` to another static configuration `c'` (a snapshot's
acknowledgement: `appliedSnap` switches to the snapshot's). -/
theorem ghost_step_static0' (γ : RaftNames) (c c' : CfgM) (id : w64) (m : MessageM) (s s' : NState)
    (Hstep : StepC c id (plogLastIndexZ (toPState s).base (toPState s).log) (toPState s) []
      (toPState s'))
    (Hng : s'.gh = s.gh ∧ s'.logst.storage = s.logst.storage)
    (HC' : CfgStatic γ c' ∧ TrackedOk γ c' id)
    -- (Q8 stage 1 slice 10) the new outbox's messages, traced (`NsLink`'s `OutTr`)
    (Hot : OutTrStep s s' := by outtr_tac) :
    ⊢ notCrashed -∗ £ 1 -∗ ownRaftGhost (GF := GF) γ id (toPState s) GMode.static.isDyn -∗
      ghostRest γ .static c id s ={⊤}=∗
      notCrashed ∗ ⌜GMode.static.StepOut c id m s s' .static⌝ ∗ ownStepGhost γ .static c' id s' := by
  iintro Hnc Hlc Hg Hrest
  imod ghost_step_static0 γ c id m s s' Hstep Hng Hot $$ Hnc Hlc Hg Hrest with ⟨Hnc, %Hout, Hgh⟩
  imodintro
  iframe Hnc
  isplitr
  · ipureintro; exact Hout
  iunfold ownStepGhost at Hgh
  icases Hgh with ⟨Hg, Hrest⟩
  iunfold ghostRest at Hrest
  icases Hrest with ⟨%Hnl, -, #Hcl⟩
  unfold ownStepGhost ghostRest
  iframe Hg Hcl
  isplitr
  · ipureintro; exact Hnl
  simp only [ghostRestM]; ipureintro; exact HC'


/-- (2026-10-28, stage U3) The ghost step of a snapshot's acknowledgement (`appliedSnap`), which
moves nothing the protocol sees, in either mode: statically `ghost_step_static0'` at the snapshot's
configuration `c'` (`CfgStatic`, `TrackedOk`); dynamically `StepR.applySnap` (`SnapAckDyn`'s facts,
here at the end state: `applied` moved up to the snapshot's index `j`, no snapshot pending
afterwards only at `j` the boundary, `c'` the fold's at `j`), the configuration index moved to `j`
and the configuration to the fold's. -/
theorem ghost_step_snapack (γ : RaftNames) (md : GMode) (c c' : CfgM) (id : w64) (m : MessageM)
    (s s' : NState) (j : w64) (Hty : m.Type' = MsgStorageAppendResp)
    (Hps : toPState s' = toPState s) (Hpci : pciR s' = pciR s)
    (Hng : s'.gh = s.gh ∧ s'.logst.storage = s.logst.storage)
    (Hmode : (md.isDyn = false ∧ CfgStatic γ c' ∧ TrackedOk γ c' id) ∨
      (∃ dec c0 h0 g, md = .dyn dec c0 h0 g ∧
        s.role = .follower ∧ s'.logst.applied = j ∧ uint.Z s.logst.applied < uint.Z j ∧
        uint.Z j ≤ uint.Z s.logst.prev.index' ∧
        (s'.logst.snap = none → j = s.logst.prev.index') ∧
        ∃ cs', cfgFold (effDec dec g.decs) c0 (g.fp.take (uint.nat j)) = some cs' ∧ cs'.cfg = c')) :
    ⊢ notCrashed -∗ £ 1 -∗ ownRaftGhost (GF := GF) γ id (toPState s) md.isDyn -∗ ghostRest γ md c id s ={⊤}=∗
      notCrashed ∗ ∃ md', ⌜md.StepOut c id m s s' md' ∧
        (∀ dec c0 h0 g, md = .dyn dec c0 h0 g → ∃ cs', md' = .dyn dec c0 h0 ⟨uint.nat j, cs', g.fp, g.decs⟩)⌝ ∗
        ownStepGhost γ md' c' id s' := by
  -- (Q8 stage 1 slice 10) the outbox kept
  have Hot : OutTrStep s s' := OutTrStep.of_sub fun x hx => by
    have h := congrArg PState.outbox Hps; simp only [toPState] at h; rw [h] at hx; exact hx
  cases md with
  | static =>
    have HC' : CfgStatic γ c' ∧ TrackedOk γ c' id := by
      rcases Hmode with ⟨-, h⟩ | ⟨_, _, _, _, h, -⟩
      · exact h
      · cases h
    iintro Hnc Hlc Hg Hrest
    imod ghost_step_static0' γ c c' id m s s' (by rw [Hps]; exact .refl _) Hng HC' Hot
      $$ Hnc Hlc Hg Hrest with ⟨Hnc, %Hout, Hgh⟩
    imodintro
    iframe Hnc
    iexists GMode.static
    iframe Hgh
    ipureintro; exact ⟨Hout, fun _ _ _ _ h => by cases h⟩
  | dyn dec c0 h0 g =>
    have Hd : s.role = .follower ∧ s'.logst.applied = j ∧ uint.Z s.logst.applied < uint.Z j ∧
        uint.Z j ≤ uint.Z s.logst.prev.index' ∧
        (s'.logst.snap = none → j = s.logst.prev.index') ∧
        ∃ cs', cfgFold (effDec dec g.decs) c0 (g.fp.take (uint.nat j)) = some cs' ∧ cs'.cfg = c' := by
      rcases Hmode with ⟨h, -⟩ | ⟨_, _, _, _, h, Hd⟩
      · simp [GMode.isDyn] at h
      · cases h; exact Hd
    obtain ⟨Hrole, Hap, Hlt, Hjb, Hsn, cs', Hfold, Hcs'⟩ := Hd
    simp only [ghostRest, ghostRestM, ownStepGhost, GMode.isDyn]
    iintro Hnc Hlc Hg ⟨%Hnl, ⟨%Hdc, #HM, #Hfr⟩, #Hcl⟩
    obtain ⟨HD, HI⟩ := Hdc
    ihave ⟨#Hlr, %HB⟩ := ownRaftGhost_lastRec γ id (toPState s) $$ Hg
    imod lastRec_receipt γ _ $$ Hlr with #Hrc
    imod rdCred_zero (GF := GF) γ with Hcr
    let g' : RGh := ⟨uint.nat j, cs', g.fp, g.decs⟩
    have Hb : (rOf s g).p.base = s.logst.prev := rfl
    have HR : StepR (AdmS (effDec dec g.decs) c0 (fun l => l = g.fp.take (uint.nat j))) (effDec dec g.decs) id
        (plogLastIndexZ (toPState s).base (toPState s).log) (rOf s g) [] (rOf s' g') := by
      have e : rOf s' g' = { rOf s g with
          applied := j
          snap := s'.logst.snap.isSome
          cidx := uint.nat j
          cfg := cs' } := by
        unfold rOf; rw [Hps, Hap, Hpci]
      rw [e]
      refine StepR.applySnap (rOf s g) j _ cs' ?_ (Int.le_of_lt Hlt) (by rw [Hb]; exact Hjb) ?_
        ⟨Hfold, rfl⟩
      · show (toPState s).role = _
        rw [toPState_role, Hrole]; rfl
      · intro h
        rw [Hb]
        exact Hsn (by cases h' : s'.logst.snap <;> simp_all)
    ihave Hown : ownRaftGhostR γ (effDec dec g.decs) c0 id (rOf s g) $$ [Hg]
    · simp only [ownRaftGhostR, rOf.proj_p, rOf.proj_fp]
      iframe Hg Hfr
      ipureintro; exact HI
    imod ownRaftGhostR_stepR γ dec g.decs c0 h0 HD (fun l => l = g.fp.take (uint.nat j)) id _ HB
      (rOf s g) [] _ HR $$ Hnc Hrc HM [] [] [Hcr] [] Hlc Hown with ⟨Hnc, Hown⟩
    · imodintro
      iintro %fp %h
      subst h
      iapply logRecs_take $$ Hfr
    · iapply (BigSepL.bigSepL_nil (Φ := fun _ m => recvMsg (GF := GF) γ m)).2
      iempintro
    · rw [show rdCount ([] : List Msg) = 0 from rfl]; iexact Hcr
    · iapply msgsTks_nil
    imodintro
    iframe Hnc
    iexists GMode.dyn dec c0 h0 g'
    iunfold ownRaftGhostR at Hown
    icases Hown with ⟨Hg, %HI', #Hfr'⟩
    simp only [rOf.proj_p, rOf.proj_fp]
    isplitr
    · ipureintro
      refine ⟨⟨g', .inr (.inr (.inr ⟨Hty, ?_, rfl, rfl, by rw [Hap]⟩)), rfl, _, [],
        StepR.mono (fun _ _ h => h.1) HR⟩, fun _ _ _ _ h => by cases h; exact ⟨cs', rfl⟩⟩
      rw [Hap]; intro h; rw [h] at Hlt; omega
    iframe Hg
    isplitr
    · ipureintro; exact Hnl.step Hng.1 Hot
    isplitr
    · isplitr
      · ipureintro; exact ⟨HD, HI'⟩
      iframe Hfr' HM
    rw [show xfW (GF := GF) γ s' = xfW γ s by unfold xfW xtW akW peW; rw [Hng.1], Hps, Hng.1]
    iexact Hcl

/-- A branch's postcondition, delivered: the ghost step, then `Φ`. -/
theorem finish_branch (γ : RaftNames) (md : GMode) (c : CfgM) (r : Loc) (id : w64)
    (s s' : NState) (m : MessageM) (a : Msg) (recv : List Msg) (err : GoInterface)
    (Gq : NState → IProp GF) (Φ : val → IProp GF)
    (Hdh : DynHypFor md c m s s') (Hwf' : NStateWf s') (Hrecv : ∀ m' ∈ recv, m' = a)
    (Hstep : StepCD c id (plogLastIndexZ (toPState s).base (toPState s).log) m s recv s')
    (Hfr : m.Type' ≠ MsgSnap → NetFrame s s') (Htm : m.Type' ≠ MsgSnap → TermStep m s s')
    (Hresp : RespStep m s s') (Hng : s'.gh = s.gh ∧ s'.logst.storage = s.logst.storage)
    (Hna : a.ty ≠ .readIndex := by simp [absMsg, absMsgFrom])
    (Hnp : a.ty ≠ .propose := by simp [absMsg, absMsgFrom])
    -- (2026-12-01, T2 phase 4b) neither an append request nor a snapshot: F3 is `True`
    (Hn3 : a.ty ≠ .app ∧ a.ty ≠ .snap := by simp [absMsg, absMsgFrom])
    -- (Q8 stage 1 slice 10) the new outbox's messages, traced (`NsLink`'s `OutTr`)
    (Hot : OutTrStep s s' := by outtr_tac) :
    ⊢ notCrashed -∗ isMessage γ a -∗
      ownRaftGhost γ id (toPState s) md.isDyn -∗ ghostRest γ md c id s -∗
      ownRaftPhysCV c c.voters r id s' -∗
      (⌜err = interface.nil⌝ ∨
        (⌜m.Type' = MsgProp⌝ ∗ globalAddr ErrProposalDropped ↦□ err)) -∗
      Gq s' -∗ stepPost γ md c r id s m Gq Φ -∗
      |={⊤}=> notCrashed ∗ Φ #err := by
  iintro Hnc #Hm Hghost Hrest Hphys Herr HG HΦ
  have Hcnt : rdCount recv = 0 := by
    unfold rdCount; rw [List.countP_eq_zero]
    intro x hx; rw [Hrecv x hx]; simp [Hna]
  imod rdCred_zero (GF := GF) γ with Hz
  unfold stepPost
  icases HΦ with ⟨Hlc, HΦ⟩
  -- (2026-10-18, D19b stage 5) a step that creates no entry, at the node's last index
  ihave ⟨#Hlr, %HB⟩ := ownRaftGhost_lastRec γ id (toPState s) $$ Hghost
  imod lastRec_receipt γ _ $$ Hlr with #Hrc
  ihave #Hf3 := msgF3_of_ne (GF := GF) γ a Hn3
  imod ghost_step_md γ md c id m s s' a recv 0 _ HB Hrecv Hstep Hdh (by omega) Hng Hot $$ Hnc Hrc Hm Hf3 Hz [] Hlc
    Hghost Hrest
    with ⟨Hnc, %md', %Hout, Hghost⟩
  · iapply msgsTks_noprop γ recv (fun x hx => by rw [Hrecv x hx]; exact Hnp)
  imodintro
  iframe Hnc
  iapply HΦ $$ %err %s' %c %md'
  iframe Hphys Hghost Herr HG
  ipureintro
  exact ⟨Hwf', Hout, fun _ => rfl, Hfr, Htm, Hresp,
    LogG.of_stepC Hstep.1 (fun x hx => by rw [Hrecv x hx]; exact Hn3.1)⟩

/-- (D22 S-d3b) `finish_branch` for `stepPostT`, with the extra fact of the state afterwards. -/
theorem finish_branchT (γ : RaftNames) (md : GMode) (c : CfgM) (r : Loc) (id : w64)
    (s s' : NState) (m : MessageM) (a : Msg) (recv : List Msg) (err : GoInterface)
    (Gq : NState → IProp GF) (Φ : val → IProp GF) (P : NState → Prop) (HP : P s')
    (Hdh : DynHypFor md c m s s') (Hwf' : NStateWf s') (Hrecv : ∀ m' ∈ recv, m' = a)
    (Hstep : StepCD c id (plogLastIndexZ (toPState s).base (toPState s).log) m s recv s')
    (Hfr : m.Type' ≠ MsgSnap → NetFrame s s') (Htm : m.Type' ≠ MsgSnap → TermStep m s s')
    (Hresp : RespStep m s s') (Hng : s'.gh = s.gh ∧ s'.logst.storage = s.logst.storage)
    (Hna : a.ty ≠ .readIndex := by simp [absMsg, absMsgFrom])
    (Hnp : a.ty ≠ .propose := by simp [absMsg, absMsgFrom])
    -- (Q8 stage 1 slice 10) the new outbox's messages, traced (`NsLink`'s `OutTr`)
    (Hot : OutTrStep s s' := by outtr_tac) :
    ⊢ notCrashed -∗ isMessage γ a -∗ msgF3 γ a -∗
      ownRaftGhost γ id (toPState s) md.isDyn -∗ ghostRest γ md c id s -∗
      ownRaftPhysCV c c.voters r id s' -∗
      (⌜err = interface.nil⌝ ∨
        (⌜m.Type' = MsgProp⌝ ∗ globalAddr ErrProposalDropped ↦□ err)) -∗
      Gq s' -∗ stepPostT γ md c r id s m P Gq Φ -∗
      |={⊤}=> notCrashed ∗ Φ #err := by
  iintro Hnc #Hm #Hf3 Hghost Hrest Hphys Herr HG HΦ
  have Hcnt : rdCount recv = 0 := by
    unfold rdCount; rw [List.countP_eq_zero]
    intro x hx; rw [Hrecv x hx]; simp [Hna]
  imod rdCred_zero (GF := GF) γ with Hz
  unfold stepPostT
  icases HΦ with ⟨Hlc, HΦ⟩
  ihave ⟨#Hlr, %HB⟩ := ownRaftGhost_lastRec γ id (toPState s) $$ Hghost
  imod lastRec_receipt γ _ $$ Hlr with #Hrc
  imod ghost_step_md γ md c id m s s' a recv 0 _ HB Hrecv Hstep Hdh (by omega) Hng Hot $$ Hnc Hrc Hm Hf3 Hz [] Hlc
    Hghost Hrest
    with ⟨Hnc, %md', %Hout, Hghost⟩
  · iapply msgsTks_noprop γ recv (fun x hx => by rw [Hrecv x hx]; exact Hnp)
  imodintro
  iframe Hnc
  iapply HΦ $$ %err %s' %c %md'
  iframe Hphys Hghost Herr HG
  ipureintro
  exact ⟨Hwf', Hout, fun _ => rfl, Hfr, Htm, Hresp, HP⟩

/-- `finish_branch` at a bound `B` the step may create entries up to, with its time receipt
(2026-10-18, D19b stage 5): `MsgVoteResp`'s win. -/
theorem finish_branchB (γ : RaftNames) (md : GMode) (c : CfgM) (r : Loc) (id : w64)
    (s s' : NState) (m : MessageM) (a : Msg) (recv : List Msg) (err : GoInterface)
    (Gq : NState → IProp GF) (Φ : val → IProp GF) (B : Int) (HB : B < 2 ^ 64)
    (Hdh : DynHypFor md c m s s') (Hwf' : NStateWf s') (Hrecv : ∀ m' ∈ recv, m' = a)
    (Hstep : StepCD c id B m s recv s')
    (Hfr : m.Type' ≠ MsgSnap → NetFrame s s') (Htm : m.Type' ≠ MsgSnap → TermStep m s s')
    (Hresp : RespStep m s s') (Hng : s'.gh = s.gh ∧ s'.logst.storage = s.logst.storage)
    (Hna : a.ty ≠ .readIndex := by simp [absMsg, absMsgFrom])
    (Hnp : a.ty ≠ .propose := by simp [absMsg, absMsgFrom])
    -- (2026-12-01, T2 phase 4b) neither an append request nor a snapshot: F3 is `True`
    (Hn3 : a.ty ≠ .app ∧ a.ty ≠ .snap := by simp [absMsg, absMsgFrom])
    -- (Q8 stage 1 slice 10) the new outbox's messages, traced (`NsLink`'s `OutTr`)
    (Hot : OutTrStep s s' := by outtr_tac) :
    ⊢ notCrashed -∗ ⧖ (B.toNat - γ.reBoot.length) -∗ isMessage γ a -∗
      ownRaftGhost γ id (toPState s) md.isDyn -∗ ghostRest γ md c id s -∗
      ownRaftPhysCV c c.voters r id s' -∗
      (⌜err = interface.nil⌝ ∨
        (⌜m.Type' = MsgProp⌝ ∗ globalAddr ErrProposalDropped ↦□ err)) -∗
      Gq s' -∗ stepPost γ md c r id s m Gq Φ -∗
      |={⊤}=> notCrashed ∗ Φ #err := by
  iintro Hnc #Hrc #Hm Hghost Hrest Hphys Herr HG HΦ
  have Hcnt : rdCount recv = 0 := by
    unfold rdCount; rw [List.countP_eq_zero]
    intro x hx; rw [Hrecv x hx]; simp [Hna]
  imod rdCred_zero (GF := GF) γ with Hz
  unfold stepPost
  icases HΦ with ⟨Hlc, HΦ⟩
  ihave #Hf3 := msgF3_of_ne (GF := GF) γ a Hn3
  imod ghost_step_md γ md c id m s s' a recv 0 B HB Hrecv Hstep Hdh (by omega) Hng Hot $$ Hnc Hrc Hm Hf3 Hz [] Hlc
    Hghost Hrest with ⟨Hnc, %md', %Hout, Hghost⟩
  · iapply msgsTks_noprop γ recv (fun x hx => by rw [Hrecv x hx]; exact Hnp)
  imodintro
  iframe Hnc
  iapply HΦ $$ %err %s' %c %md'
  iframe Hphys Hghost Herr HG
  ipureintro
  exact ⟨Hwf', Hout, fun _ => rfl, Hfr, Htm, Hresp,
    LogG.of_stepC Hstep.1 (fun x hx => by rw [Hrecv x hx]; exact Hn3.1)⟩

/-- The same, for a branch that consumed nothing. -/
theorem finish_branch0 (γ : RaftNames) (md : GMode) (c : CfgM) (r : Loc) (id : w64)
    (s s' : NState) (m : MessageM) (err : GoInterface) (Gq : NState → IProp GF) (Φ : val → IProp GF)
    (Hdh : DynHypFor md c m s s') (Hwf' : NStateWf s')
    (Hstep : StepCD c id (plogLastIndexZ (toPState s).base (toPState s).log) m s [] s')
    (Hfr : m.Type' ≠ MsgSnap → NetFrame s s') (Htm : m.Type' ≠ MsgSnap → TermStep m s s')
    (Hresp : RespStep m s s') (Hng : s'.gh = s.gh ∧ s'.logst.storage = s.logst.storage)
    -- (Q8 stage 1 slice 10) the new outbox's messages, traced (`NsLink`'s `OutTr`)
    (Hot : OutTrStep s s' := by outtr_tac) :
    ⊢ notCrashed -∗ ownRaftGhost γ id (toPState s) md.isDyn -∗ ghostRest γ md c id s -∗
      ownRaftPhysCV c c.voters r id s' -∗
      (⌜err = interface.nil⌝ ∨
        (⌜m.Type' = MsgProp⌝ ∗ globalAddr ErrProposalDropped ↦□ err)) -∗
      Gq s' -∗ stepPost γ md c r id s m Gq Φ -∗
      |={⊤}=> notCrashed ∗ Φ #err := by
  iintro Hnc Hghost Hrest Hphys Herr HG HΦ
  unfold stepPost
  icases HΦ with ⟨Hlc, HΦ⟩
  imod ghost_step_md0 γ md c id m s s' Hstep Hdh Hng Hot $$ Hnc Hlc Hghost Hrest with ⟨Hnc, %md', %Hout, Hghost⟩
  imodintro
  iframe Hnc
  iapply HΦ $$ %err %s' %c %md'
  iframe Hphys Hghost Herr HG
  ipureintro
  exact ⟨Hwf', Hout, fun _ => rfl, Hfr, Htm, Hresp,
    LogG.of_stepC Hstep.1 (fun _ h => absurd h List.not_mem_nil)⟩

end StepProof

end base

end EtcdGrove
end Perennial
