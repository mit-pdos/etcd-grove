-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/raft__Step/MsgRest.lean` (etc/copy-part.py; rerun it, do not edit).
/- `Step`'s branches for the types it was extended to last (2026-10-13, no Rocq
counterpart): the local reports `MsgUnreachable` and `MsgSnapStatus` and `MsgForgetLeader`
(`Term = 0`), and leader transfer, `MsgTransferLeader` and `MsgTimeoutNow`. None of them is
in the model (`mtypeOf` is `none`): they carry no protocol fact.

- the local three run `r.step(r, m)`: a follower forgets its leader (`StepC.abandon`); the
  reports change a leader's `Progress` states only (`StepC.sendApps` of nothing);
- `MsgTransferLeader`: a stamped one of a later term makes the node step down
  (`StepC.higherTerm`, justified by a free message, `stepdownMsg`) and, now leaderless,
  drop it; one of an earlier term is dropped; otherwise `r.step(r, m)`: a follower forwards
  it to its leader (nothing the model sees), a leader records the transferee and appends to
  it (`StepC.sendApps`);
- `MsgTimeoutNow`: likewise, but a follower campaigns (`hup(campaignTransfer)`, an
  ordinary `StepC.campaign`).

Proof structure, not specification: only `Proof/raft__Step.lean` may import this module.

raft v3.7 (2026-10-15, stage R4 phase 3): the message is a pointer `ml` with `msgIn ml □ ⟨m, ents,
sn, ctx, rs⟩`, read by its getters (`wp_gets`, `ElectionLemmas.lean`) and handed whole to the
`stepX` callee (`msgIn`, with its real `ents`/`ctx`); `MsgTransferLeader`'s "`Entries`/`Context`
`nil`" premises are `ents = []`/`ctx = []` (`RestMsgOk`); the `stepX` snapshot premise is pure.
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.raft__Step.ElectionLemmas
public import KvRaft.Proof.go_etcd_io.raft.v3.raft__Step.resp_lemmas

@[expose] public section

-- Build speed: the unused-variables linter cost 1.2s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section results
variable [GooseExts]

/-- The free message that justifies a step-down to the term of a message outside the model
(`StepC.higherTerm`): a pre-vote of that term, which carries nothing (`MsgFree`) and is not a
leader's (so no leader is adopted, as `becomeFollower(m.Term, None)` adopts none). -/
def stepdownMsg (id : w64) (m : MessageM) : Msg :=
  Msg.plain .preVote m.From' id m.Term' false

end results

section branches
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

namespace StepProof

theorem followerStepResult_forget (c : CfgM) {scfg : CSLists} {c' : CfgM} (id : w64) (s : NState) (m : MessageM)
    (ents : List EntryM) (sv : SnapshotM) (dropped : Bool) (s' : NState)
    (cl : List w8) (Hty : m.Type' = MsgForgetLeader)
    (H : FollowerStepResultC c scfg id s m ents sv dropped s' c' cl) :
    c = c' ∧ dropped = false ∧ s' = { s with lead := W64 0 } := by
  unfold FollowerStepResultC at H
  refine ⟨(FollowerStepResultC.cfg (by nonsnap Hty) H).symm, ?_⟩
  replace H := H.2
  simp only [Hty, MsgVoteResp, MsgProp, MsgApp, MsgHeartbeat, MsgBeat, MsgAppResp,
    MsgHeartbeatResp,MsgCheckQuorum, MsgSnap, MsgPreVoteResp, MsgReadIndex, MsgReadIndexResp,
    MsgForgetLeader, W32] at H
  simpa using H

theorem followerStepResult_rnoop (c : CfgM) {scfg : CSLists} {c' : CfgM} (id : w64) (s : NState) (m : MessageM)
    (ents : List EntryM) (sv : SnapshotM) (dropped : Bool) (s' : NState)
    (cl : List w8)
    (Hty : m.Type' = MsgTransferLeader ∨ m.Type' = MsgUnreachable ∨ m.Type' = MsgSnapStatus)
    (H : FollowerStepResultC c scfg id s m ents sv dropped s' c' cl) : c = c' ∧ dropped = false ∧ s' = s := by
  unfold FollowerStepResultC at H
  refine ⟨(FollowerStepResultC.cfg (by nonsnap Hty) H).symm, ?_⟩
  replace H := H.2
  rcases Hty with h | h | h <;>
  simp only [h, MsgVoteResp, MsgProp, MsgApp, MsgHeartbeat, MsgBeat, MsgAppResp,
    MsgHeartbeatResp,MsgCheckQuorum, MsgSnap, MsgPreVoteResp, MsgReadIndex, MsgReadIndexResp,
    MsgForgetLeader, MsgTransferLeader, MsgUnreachable, MsgSnapStatus, W32] at H <;>
  simpa using H

theorem followerStepResult_timeout (c : CfgM) {scfg : CSLists} {c' : CfgM} (id : w64) (s : NState) (m : MessageM)
    (ents : List EntryM) (sv : SnapshotM) (dropped : Bool) (s' : NState)
    (cl : List w8) (Hty : m.Type' = MsgTimeoutNow)
    (H : FollowerStepResultC c scfg id s m ents sv dropped s' c' cl) :
    c = c' ∧ dropped = false ∧ HupOkC c id campaignTransfer s s' ∧ (s'.role = .preCandidate → s'.role = s.role) := by
  unfold FollowerStepResultC at H
  refine ⟨(FollowerStepResultC.cfg (by nonsnap Hty) H).symm, ?_⟩
  replace H := H.2
  simp only [Hty, MsgVoteResp, MsgProp, MsgApp, MsgHeartbeat, MsgBeat, MsgAppResp,
    MsgHeartbeatResp,MsgCheckQuorum, MsgSnap, MsgPreVoteResp, MsgReadIndex, MsgReadIndexResp,
    MsgForgetLeader, MsgTransferLeader, MsgUnreachable, MsgSnapStatus, MsgTimeoutNow, W32] at H
  simpa using H

theorem candidateStepResult_rest (c : CfgM) {scfg : CSLists} {c' : CfgM} (id : w64) (s : NState)
    (m : MessageM) (ents : List EntryM) (sv : SnapshotM) (dropped : Bool)
    (s' : NState) (cl : List w8)
    (Hty : m.Type' = MsgForgetLeader ∨ m.Type' = MsgTimeoutNow ∨ m.Type' = MsgUnreachable ∨
      m.Type' = MsgSnapStatus ∨ m.Type' = MsgTransferLeader)
    (H : CandidateStepResultC c scfg id s m ents sv dropped s' c' cl) : c = c' ∧ dropped = false ∧ s' = s := by
  unfold CandidateStepResultC at H
  refine ⟨(CandidateStepResultC.cfg (by nonsnap Hty) H).symm, ?_⟩
  replace H := H.2
  rcases Hty with h | h | h | h | h <;>
  simp only [h, MsgVoteResp, MsgProp, MsgApp, MsgHeartbeat, MsgBeat, MsgAppResp,
    MsgHeartbeatResp,MsgCheckQuorum, MsgSnap, MsgPreVoteResp, MsgReadIndex, MsgReadIndexResp,
    MsgForgetLeader, MsgTransferLeader, MsgUnreachable, MsgSnapStatus, MsgTimeoutNow, W32] at H <;>
  simpa using H

/-- A leader's step for these types: some sends `ReplOk` allows, `Match` kept, `lt` and the
`Progress` states free. -/
theorem leaderStepResult_rest (c : CfgM) (id : w64) (s : NState) (m : MessageM)
    (ents : List EntryM) (dropped : Bool) (s' : NState) (ctx : List w8)
    (Hty : m.Type' = MsgForgetLeader ∨ m.Type' = MsgTimeoutNow ∨ m.Type' = MsgUnreachable ∨
      m.Type' = MsgSnapStatus ∨ m.Type' = MsgTransferLeader)
    (Hr : s.role = .leader) (Hwf : NStateWf s)
    (Hpc : domSet s.progress ⊆ c.voters ∪ c.learners)
    (H : LeaderStepResultC c id s m ents dropped s' ctx) :
    dropped = false ∧ NStateWf s' ∧ StepCD c id B m s [] s' ∧
      s'.logst = s.logst ∧ s'.term = s.term ∧ s'.prevote = s.prevote ∧ s'.gh = s.gh := by
  have Hnp : m.Type' ≠ MsgProp := by rcases Hty with h | h | h | h | h <;> rw [h] <;> w32_ne
  unfold LeaderStepResultC at H
  rw [ite_eq_right Hnp] at H
  obtain ⟨rfl, Hres⟩ := H
  unfold LeaderNonpropResultC at Hres
  rcases Hres with ⟨Hc, -⟩ | ⟨Hc, -⟩ | ⟨Hc, -⟩ | ⟨Hc, -⟩ | ⟨Hc, -⟩ |
    ⟨-, lt', ms, pvs, rfl, ⟨Hms, -⟩, Hpm, -⟩ | ⟨Hc, -⟩
  rotate_right 2
  · refine ⟨rfl, Hwf, StepCD.frame ?_ ⟨rfl, rfl, fun _ => ⟨Hr, rfl⟩⟩, rfl, rfl, rfl, rfl⟩
    have Hpr : (toPState s).role = .leader := by rw [toPState_role, Hr]; rfl
    rw [toPState_prvals (sendMsgs { s with lt := lt' } ms) pvs (fun _ => Hpm), toPState_sendMsgs]
    exact StepCF.sendApps _ ms Hpr Hms.replOk Hms.commitEq (Hms.snapTo Hpc)
  all_goals exfalso
  all_goals rcases Hty with h | h | h | h | h <;> rw [h] at Hc
  all_goals first
    | exact absurd Hc (by w32_ne)
    | (rcases Hc with Hc | Hc | Hc | Hc | Hc <;> exact absurd Hc (by w32_ne))
    | (rcases Hc with Hc | Hc | Hc <;> exact absurd Hc (by w32_ne))

/-- `MsgForgetLeader` at a follower is `StepC.abandon`: the follower's tally is empty. -/
theorem toPState_forget (s : NState) (Hr : s.role = .follower) (Hv : s.votes = ∅) :
    toPState { s with lead := W64 0 } = pbecomeFollower (toPState s) (toPState s).term (W64 0) := by
  simp [toPState, pbecomeFollower, Hr, Hv, proleRole]

theorem isMessage_stepdown (γ : RaftNames) (id : w64) (m : MessageM) :
    ⊢ isMessage (GF := GF) γ (stepdownMsg id m) :=
  isMessage_free γ _ rfl

set_option hygiene false in
/-- Run `t`, which reads the type from `Hty : m.Type' = _`; in `raft.Step.wp_proofMsgLocal`, where the type
is one of three (`Hty3`, no `Hty`), once per type. -/
local macro "ty_cases " t:tacticSeq : tactic => `(tactic| first
  | ($t)
  | (rcases Hty3 with Hty | Hty | Hty <;> ($t)))

set_option hygiene false in
/-- The type-switch premises of `stepFollower`/`stepCandidate`/`stepLeader` that are about
other types: refuted by `Hty`. -/
local macro "ty_other" : tactic => `(tactic| (intro Hc; exfalso; ty_cases (rw [Hty] at Hc; first
  | exact absurd Hc (by w32_ne)
  | (rcases Hc with Hc | Hc <;> exact absurd Hc (by w32_ne))
  | (rcases Hc with Hc | Hc | Hc <;> exact absurd Hc (by w32_ne))
  | (rcases Hc with Hc | Hc | Hc | Hc <;> exact absurd Hc (by w32_ne))
  | (rcases Hc with Hc | ⟨Hc, -⟩ <;> exact absurd Hc (by w32_ne)))))

set_option hygiene false in
/-- The same, inside the precondition (a wand from the type). -/
local macro "ity_other" : tactic => `(tactic| (iintro %Hc; exfalso; ty_cases (rw [Hty] at Hc; first
  | exact absurd Hc (by w32_ne)
  | (rcases Hc with Hc | Hc <;> exact absurd Hc (by w32_ne))
  | (rcases Hc with Hc | Hc | Hc <;> exact absurd Hc (by w32_ne)))))

set_option hygiene false in
/-- `decide (m.Type' = W32 k) = false` in the type switch, by `Hty` (or `Hty3`). -/
local macro "ty_ne' " k:num : tactic =>
  `(tactic| rw [decide_eq_false (show m.Type' ≠ W32 $k by ty_cases (rw [Hty]; w32_ne))])

set_option hygiene false in
/-- (out_size C3) The message handed to a `stepX` callee: today's form at the flag `false` (the
local types, `MsgTimeoutNow`), or `Step`'s content form (`MsgTransferLeader`, forwarded). -/
local macro "msg_pass" : tactic => `(tactic| first
  | (iapply msgIn_nonprop (by ty_cases (rw [Hty]; w32_ne)) (by ty_cases (rw [Hty]; decide)) $$ Hm)
  | (iapply msgInC_nonprop (by rw [Hty]; w32_ne) (by rw [Hty]; decide) $$ Hm)
  | (iapply msgInC_nonprop (by rw [Hty]; w32_ne) (by rw [Hty]; decide)
     iapply msgInC_flag _ _ (fun h => by simpa [becomeFollower, resetTo, resetTo0] using h) $$ Hm))

set_option hygiene false in
/-- `raft.Step.wp_proofMsgLocal` at a follower. -/
local macro "local_follower" : tactic => `(tactic| (
  wp_gets
  ihave #Hsrc0 : rcvSrc (GF := GF) s.gh.sn m.Type' sn $$ []
  · iapply rcvSrc_ne; notsnap_tac
  try (ihave Hm := Hmb $$ Hm)
  gates_fol
  wp_apply _P.stepFollower c ∅ r id s ml m ents sn rs (zero_val _) ctx R.G1 R.GE (by ty_cases simp [Hty])
      (by ty_other) (by ty_other) (by ty_other) (by ty_other) (by ty_other) (by ty_other)
      (by ty_other)
    (by notfwd_tac) Hgok.1 Hgok.2.1 (by xtr_tac) (by xs_tac) (by first | (intro h; simp [becomeFollower, resetTo, resetTo0] at h; done) | (intro h; rw [Hrole] at h; cases h) | (intro h; simp_all)) $$ [Hphys Hm Hsrc0 HG Hfg] as %err %s1 %dropped %c1 ⟨Hphys, %Hres, Herrn, HGo⟩
  · iframe Hphys Hsrc0 HG Hfg
    msg_pass
  ihave HG := stepOut_or R _ _ $$ HGo
  -- the step's result, per type: `MsgForgetLeader` forgets the leader, the reports change nothing
  rcases Hty3 with Hty | Hty | Hty
  · obtain ⟨rfl, rfl, rfl⟩ := followerStepResult_forget _ _ _ _ _ _ _ _ _ Hty Hres
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Herrn with %Herrn
    subst Herrn
    wp_auto
    try phys_out
    iapply HΦ $$ %interface.nil %{ s with lead := W64 0 }
    iframe Hphys HG
    ipureintro
    refine ⟨Hwf, ⟨[], fun _ h => absurd h List.not_mem_nil, StepCD.frame ?_ (by rframe)⟩, rfl,
      NetFrame.of_logst rfl, TermStep.of_term rfl (fun _ => Int.le_refl _),
      StepEndG.localRep (.inl Hty) Hterm hnbf (fun h => absurd (Hty.symm.trans h) (by w32_ne))⟩
    rw [toPState_forget s Hrole (Hfv Hrole)]
    exact StepCF.abandon _ (by rw [toPState_role, Hrole]; decide)
  all_goals
    obtain ⟨rfl, rfl, Hs1⟩ := followerStepResult_rnoop _ _ _ _ _ _ _ _ _ (by simp [Hty]) Hres
    subst s1
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Herrn with %Herrn
    subst Herrn
    wp_auto
    try phys_out
    iapply HΦ $$ %interface.nil %s
    iframe Hphys HG
    ipureintro
    exact ⟨Hwf, ⟨[], fun _ h => absurd h List.not_mem_nil,
      StepCD.frame (.refl _) (RFrame.refl _)⟩, rfl, NetFrame.refl _,
      TermStep.refl _ _, StepEndG.localRep (by simp [Hty]) Hterm hnbf
        (fun _ => StepFnEnd.follower Hrole Hres)⟩))

set_option hygiene false in
/-- `raft.Step.wp_proofMsgLocal` at a candidate or pre-candidate: nothing. -/
local macro "local_candidate" : tactic => `(tactic| (
  wp_gets
  ihave #Hsrc0 : rcvSrc (GF := GF) s.gh.sn m.Type' sn $$ []
  · iapply rcvSrc_ne; notsnap_tac
  try (ihave Hm := Hmb $$ Hm)
  gates_cand
  wp_apply _P.stepCandidate c ∅ r id s ml m ents sn rs (zero_val _) ctx R.G1 R.GE R.Gf R.Gb1 R.Gb2 0 (by ty_cases simp [Hty])
      (by ty_other) (by simp [Hrole]) (by ty_other) (by ty_other)
      (fun _ Hc => by ty_cases (rw [Hty] at Hc; exact absurd Hc (by w32_ne)))
      (by ty_other)
    Hgok.1 Hgok.2.2.1 Hgok.2.1 $$ [Hphys Hm Hsrc0 HG Hcg] as %err %s1 %dropped %c1 ⟨Hphys, %Hres, Herrn, HGo⟩
  · iframe Hphys Hrc00 Hsrc0 HG Hcg
    msg_pass
  ihave HG := stepOut_or R _ _ $$ HGo
  obtain ⟨rfl, rfl, Hs1⟩ := candidateStepResult_rest _ _ _ _ _ _ _ _ _ Hty5 Hres
  subst s1
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases Herrn with %Herrn
  subst Herrn
  wp_auto
  try phys_out
  iapply HΦ $$ %interface.nil %s
  iframe Hphys HG
  ipureintro
  -- (slice 27n) `raft.Step.wp_proofMsgLocal`'s end state; the other callers' postconditions have none
  first
  | exact ⟨Hwf, ⟨[], fun _ h => absurd h List.not_mem_nil,
      StepCD.frame (.refl _) (RFrame.refl _)⟩, rfl, NetFrame.refl _,
      TermStep.refl _ _, StepEndG.localRep Hty3 Hterm hnbf
        (fun _ => StepFnEnd.candidate (by simp [Hrole]) Hres)⟩
  | exact ⟨StepEndG.fn_nobf hnbf (by first | exact fun h => h.1 Hz | exact notStale_of_le (by rw [Hteq]; exact Int.le_refl _)) hnh hnv
        (StepFnEnd.candidate (by simp [Hrole]) Hres), Hwf, ⟨[], fun _ h => absurd h List.not_mem_nil,
      StepCD.frame (.refl _) (RFrame.refl _)⟩, rfl, NetFrame.refl _,
      TermStep.refl _ _⟩))

set_option hygiene false in
/-- `raft.Step.wp_proofMsgLocal` at a leader: `leaderStepResult_rest`. -/
local macro "local_leader" : tactic => `(tactic| (
  wp_gets
  imod (preceipt_zero (GF := GF)) with #Hrc00
  icases ownRaftPhysC_dom c r id s $$ Hphys with ⟨%Hpc, Hphys⟩
  try (ihave Hm := Hmb $$ Hm)
  gates_lead_ne (by ty_cases (rw [Hty]; w32_ne))
  wp_apply _P.stepLeader c r id s ml m ents sn ctx rs 0 R.G1 R.GE R.Gp1 R.Gp2 R.Gc (by ty_cases simp [Hty]) Hrole (by rw [Hwf.1, Hrole]) (by first | (intro _; exact HLT Hrole) | ty_other)
      (by ty_other) (by ty_other) (by ty_other) (by ty_other) (by ty_other) (by ty_other)
      (by ty_other)
    (by p3_tac) Hgok.2.1 Hgok.2.2.2.1 Hgok.2.2.2.2 (by xtr_tac) (by ltr_tac) (by xs_tac) (by xtx_tac) (by xta_tac) (by aka_tac) (by pe_tac) $$ [Hphys Hm HG Hlg] as %err %s' %dropped ⟨Hphys, -, %Hres, Herrn, HGo⟩
  · iframe Hphys Hrc00 HG Hlg
    isplitl [Hm]
    · msg_pass
    ity_other
  ihave HG := stepOut_leader R _ _ _ _ $$ HGo
  obtain ⟨rfl, Hwf', Hst, Hl, Ht, Hpv, Hg⟩ :=
    leaderStepResult_rest (B := B) _ _ _ _ _ _ _ _ Hty5 Hrole Hwf Hpc Hres
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases Herrn with %Herrn
  subst Herrn
  wp_auto
  try phys_out
  iapply HΦ $$ %interface.nil %s'
  iframe Hphys HG
  ipureintro
  -- (slice 27n) `raft.Step.wp_proofMsgLocal`'s end state; the other callers' postconditions have none
  first
  | exact ⟨Hwf', ⟨[], fun _ h => absurd h List.not_mem_nil, Hst⟩, rfl, NetFrame.of_logst Hl Hpv Hg,
      TermStep.of_term Ht (fun _ => by rw [Hl]; exact Int.le_refl _)
        (.mk' fun h => absurd h (LeaderStepResultC.not_precand Hrole Hres)),
      StepEndG.localRep Hty3 Hterm hnbf (fun _ => StepFnEnd.leader Hrole Hres)⟩
  | exact ⟨StepEndG.fn_nobf hnbf (by first | exact fun h => h.1 Hz | exact notStale_of_le (by rw [Hteq]; exact Int.le_refl _)) hnh hnv
        (StepFnEnd.leader Hrole Hres), Hwf', ⟨[], fun _ h => absurd h List.not_mem_nil, Hst⟩, rfl,
      NetFrame.of_logst Hl Hpv Hg,
      TermStep.of_term Ht (fun _ => by rw [Hl]; exact Int.le_refl _)
        (.mk' fun h => absurd h (LeaderStepResultC.not_precand Hrole Hres))⟩))

set_option hygiene false in
/-- A leader-transfer request at a follower (at the state `s`): forwarded, or dropped. -/
local macro "transfer_follower " h:term : tactic => `(tactic| (
  wp_gets
  ihave #Hsrc0 : rcvSrc (GF := GF) s.gh.sn m.Type' sn $$ []
  · iapply rcvSrc_ne; notsnap_tac
  try (ihave Hm := Hmb $$ Hm)
  gates_fol
  wp_apply _P.stepFollower c ∅ r id s ml m ents sn rs (zero_val _) ctx R.G1 R.GE (by simp [Hty])
      (by ty_other) (by ty_other) (by ty_other) (by ty_other) (by ty_other)
      (fun _ => ⟨fun _ => ⟨$h, Hent, Hctx0, Hzf, Hxo Hrole, Hxso Hrole⟩, fun h' => absurd h' (by rw [Hty]; w32_ne)⟩)
      (by ty_other)
    (fun _ => Hnors) Hgok.1 Hgok.2.1 (by xtr_tac) (by xs_tac) (by first | (intro h; simp [becomeFollower, resetTo, resetTo0] at h; done) | (intro h; rw [Hrole] at h; cases h) | (intro h; simp_all)) $$ [Hphys Hm Hsrc0 HG Hfg] as %err %s1 %dropped %c1 ⟨Hphys, %Hres, Herrn, HGo⟩
  · iframe Hphys Hsrc0 HG Hfg
    msg_pass
  ihave HG := stepOut_or R _ _ $$ HGo
  obtain ⟨rfl, rfl, Hs1⟩ := followerStepResult_rnoop _ _ _ _ _ _ _ _ _ (by simp [Hty]) Hres
  subst s1
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases Herrn with %Herrn
  subst Herrn
  wp_auto
  try phys_out
  iapply HΦ $$ %interface.nil %s
  iframe Hphys HG
  ipureintro
  exact ⟨StepEndG.fn_nobf hnbf (by first | exact fun h => h.1 Hz | exact notStale_of_le (by rw [Hteq]; exact Int.le_refl _)) hnh hnv
      (StepFnEnd.follower Hrole Hres), Hwf, ⟨[], fun _ h => absurd h List.not_mem_nil,
    StepCD.frame (.refl _) (RFrame.refl _)⟩, rfl, NetFrame.refl _,
    TermStep.refl _ _⟩))

set_option hygiene false in
/-- `MsgTimeoutNow` at a follower (at the state `s`): `hup(campaignTransfer)`. -/
local macro "timeout_follower" : tactic => `(tactic| (
  wp_gets
  ihave #Hsrc0 : rcvSrc (GF := GF) s.gh.sn m.Type' sn $$ []
  · iapply rcvSrc_ne; notsnap_tac
  try (ihave Hm := Hmb $$ Hm)
  gates_fol
  wp_apply _P.stepFollower c ∅ r id s ml m ents sn rs (zero_val _) ctx R.G1 R.GE (by simp [Hty])
      (by ty_other) (by ty_other) (by ty_other) (by ty_other) (by ty_other)
      (fun _ => ⟨fun h' => absurd h' (by rw [Hty]; w32_ne), fun _ => ⟨Hnw, Hwf, Hfla⟩⟩)
      (by ty_other)
    (by notfwd_tac) Hgok.1 Hgok.2.1 (by xtr_tac) (by xs_tac) (by first | (intro h; simp [becomeFollower, resetTo, resetTo0] at h; done) | (intro h; rw [Hrole] at h; cases h) | (intro h; simp_all)) $$ [Hphys Hm Hsrc0 HG Hfg] as %err %s1 %dropped %c1 ⟨Hphys, %Hres, Herrn, HGo⟩
  · iframe Hphys Hsrc0 HG Hfg
    msg_pass
  ihave HG := stepOut_or R _ _ $$ HGo
  obtain ⟨rfl, rfl, Hok, Hrl⟩ := followerStepResult_timeout _ _ _ _ _ _ _ _ _ Hty Hres
  have HCD := stepCD_hup (B := B) (m := m) Hok Hnw Hlogf
  obtain ⟨Hwf1, -, ⟨Hl1, Ht1, Ht2, Hpv1, Hg1⟩, -, Hhg⟩ := Hok
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases Herrn with %Herrn
  subst Herrn
  wp_auto
  try phys_out
  iapply HΦ $$ %interface.nil %s1
  iframe Hphys HG
  ipureintro
  exact ⟨StepEndG.fn_nobf hnbf (by first | exact fun h => h.1 Hz | exact notStale_of_le (by rw [Hteq]; exact Int.le_refl _)) hnh hnv
      (StepFnEnd.follower Hrole Hres), Hwf1, ⟨[], fun _ h => absurd h List.not_mem_nil, HCD⟩, rfl,
    NetFrame.of_logst Hl1 Hpv1 Hg1,
    ⟨Ht1, fun h => absurd h (by rw [Hty]; w32_ne), fun _ _ h => absurd Hty h,
     fun _ => by rw [Hl1]; exact Int.le_refl _,
     fun _ => by have := Int.le_max_left (uint.Z s.term) (uint.Z m.Term'); omega,
     ⟨fun h => absurd ((Hrl h).symm.trans h) (by rw [Hrole]; decide), Hhg.snapRoleBack Hl1,
       Hhg.roleUp Hl1 rfl (.inl rfl) (.inr Hty) Hlogf⟩⟩⟩))

set_option hygiene false in
/-- `Step`'s stale-term test `(r.checkQuorum || r.preVote) && (m.Type == MsgHeartbeat ||
m.Type == MsgApp)`: false for these types whichever way the flags go, so joined (`wp_join`) at
`#false`, the flags split (`wp_cq_pv`) in the condition only, and the rest of the stale arm verified
once. -/
local macro "stale_cond" : tactic => `(tactic| (
  wp_join (v := #false) at (if: _ then _ else #false) with [Hphys r m Hm HG]
  · wp_cq_pv
    -- `MsgHeartbeat` (8), then `MsgApp` (3), where the flags are not both off
    all_goals try (wp_gets; ty_ne' 8; try wp_auto)
    all_goals try (wp_gets; ty_ne' 3; try wp_auto)
    all_goals wp_join_done))

set_option maxHeartbeats 2000000 in
/-- `MsgForgetLeader`, `MsgUnreachable`, `MsgSnapStatus`: local (`Term = 0`). -/
theorem raft.Step.wp_proofMsgLocal {nc : Bool} (_P : raft.Step.Postulates (GF := GF) (hG := hG))
    (PB : raft.Step.PbPostulates (GF := GF) (hG := hG))
    (c : CfgM) (r : Loc) (id : w64) (s : NState) (ml : Loc) (m : MessageM)
    (ents : List EntryM) (sn : Option SnapshotM) (ctx : List w8) (rs : List Loc) (R : StepG GF) :
    (m.Type' = MsgForgetLeader ∨ m.Type' = MsgUnreachable ∨ m.Type' = MsgSnapStatus) →
    m.Term' = W64 0 →
    NStateWf s →
    (s.role = .follower → s.votes = ∅) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
        "Hphys" ∷ ownRaftPhysCV c c.voters r id s ∗
        -- (stage R4) the message, as `Step` received it
        "Hm" ∷ msgIn ml DFrac.discard ⟨m, ents, sn, ctx, rs⟩ ∗
        -- (2026-11-10, Q8 stage 1 slice 11) the caller's resource and `Step`'s gates
        "HG" ∷ R.G ∗ "Hgates" ∷ stepGates c r id s m ents sn ctx rs R nc }}
      (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
    {{ (err : GoInterface) (s' : NState), RET #err;
        "Hphys" ∷ ownRaftPhysCV c c.voters r id s' ∗
        "%Hwf'" ∷ ⌜NStateWf s'⌝ ∗
        "%Hrefines" ∷ ⌜∃ recv, (∀ m' ∈ recv, m' = stepdownMsg id m) ∧
            StepCD c id B m s recv s'⌝ ∗
        "%Herr" ∷ ⌜err = interface.nil⌝ ∗
        "%Hframe" ∷ ⌜NetFrame s s'⌝ ∗
        "%Hterm" ∷ ⌜TermStep m s s'⌝ ∗
        -- (2026-11-11, slice 27n, Q27 (a)) the end state (`MsgUnreachable`'s)
        "%Hend" ∷ ⌜StepEndG c id m ents ctx s s'⌝ ∗
        "HG" ∷ stepOut R s'.outbox }} := by
  intro Hty3 Hterm Hwf Hfv
  have Hty5 : m.Type' = MsgForgetLeader ∨ m.Type' = MsgTimeoutNow ∨ m.Type' = MsgUnreachable ∨
      m.Type' = MsgSnapStatus ∨ m.Type' = MsgTransferLeader := by
    rcases Hty3 with h | h | h <;> simp [h]
  wp_start as ⟨Hphys, Hm, HG, Hgates⟩
  icases msgPtsC_nn _ _ _ _ _ $$ Hm with ⟨%Hnn, Hm⟩
  wp_auto
  wp_gets
  rw [decide_eq_false Hnn]
  wp_auto
  wp_gets
  wp_recv_gate_ns
  try wp_auto
  wp_gets
  rw [decide_eq_true Hterm]
  wp_auto
  have Hsnap0 : ∀ (P : IProp GF), ⊢ (⌜m.Type' = MsgSnap⌝ -∗ P : IProp GF) := fun P => by
    iintro %Hc; exfalso
    rcases Hty3 with h | h | h <;> rw [h] at Hc <;> exact absurd Hc (by w32_ne)
  -- the type switch, for the three types at once: none of `MsgHup`, `MsgStorageAppendResp`,
  -- `MsgStorageApplyResp`, `MsgPreVote`, `MsgVote`, so `r.step(r, m)`
  wp_gets
  ty_ne' 0
  wp_auto
  ty_ne' 20
  wp_auto
  ty_ne' 22
  wp_auto
  ty_ne' 17
  wp_auto
  ty_ne' 5
  wp_auto
  wp_gets
  -- a local message: the preamble skipped
  have hnbf : ¬ PreBF m s := PreBF.of_zero Hterm
  imod preGate_nobf c r id s m _ _ (.inl Hterm) hnbf $$ Hgpre HG with HG
  wp_apply raft.wp_load_stepC $$ Hphys as Hphys
  wp_gets
  rw [show s.stepfn = stepFuncOf s.role from Hwf.1]
  cases Hrole : s.role <;> simp only [stepFuncOf]
  -- per role: a follower, a candidate, a leader, a pre-candidate (the type split, where the
  -- result differs, after the step)
  · local_follower
  · local_candidate
  · local_leader
  · local_candidate

/-- The preamble's step-down to a later term, for a type outside the model. -/
theorem stepdown_rest (c : CfgM) (id : w64) (s : NState) (m : MessageM)
    (pvs : GMap w64 Progress) (Hgt : uint.Z s.term < uint.Z m.Term') :
    StepCF c id (toPState s) [stepdownMsg id m]
      (toPState { becomeFollower s m.Term' (W64 0) with prvals := pvs }) := by
  wp_gets
  rw [toPState_prvals_nl (becomeFollower s m.Term' (W64 0)) pvs (by simp [becomeFollower]),
    toPState_becomeFollower]
  have H := StepCF.higherTerm (c := c) (id := id) (stepdownMsg id m) (toPState s) Hgt rfl
    (fun h => by simp [stepdownMsg, Msg.plain, fromLeader] at h)
  wp_gets
  rw [show (if fromLeader (stepdownMsg id m).ty then (stepdownMsg id m).src else W64 0) = W64 0 by
    simp [stepdownMsg, Msg.plain, fromLeader]] at H
  exact H

set_option maxHeartbeats 2000000 in
/-- `MsgTransferLeader`. -/
theorem raft.Step.wp_proofMsgTransferLeader {nc : Bool} (_P : raft.Step.Postulates (GF := GF) (hG := hG))
    (PB : raft.Step.PbPostulates (GF := GF) (hG := hG))
    (c : CfgM) (r : Loc) (id : w64) (s : NState) (ml : Loc) (m : MessageM)
    (ents : List EntryM) (sn : Option SnapshotM) (ctx : List w8) (rs : List Loc) (R : StepG GF)
    -- (2026-11-12, trace-check implementation step 3) not at a traced node (`raft.Step.spec`'s premise)
    (Hxtr : m.Type' = MsgTransferLeader → s.gh.tr = none)
    -- (2026-11-24, #33 S4) the request recorded as stepped at a follower or a leader (`NGhost.xs`,
    -- `raft.Step` sets it before this arm; `stepLeader`'s and `stepFollower`'s premise)
    (Hxs : s.role = .follower ∨ s.role = .leader → s.gh.xs = true)
    -- (antithesis parity B1, option (b)) at a leader, a caught-up transferee recorded in `NGhost.xt`
    -- (`raft.Step` records it before this arm; `stepLeader`'s premise)
    (Hxtx : s.role = .leader → m.Type' = MsgTransferLeader → m.From' ≠ id →
      (prvalsMatch s.prvals !! m.From').getD (W64 0) = logLast s.logst →
      (s.gh.xt !! (m.From', s.term)).isSome) :
    m.Type' = MsgTransferLeader →
    ents = [] →
    ctx = [] →
    -- (antithesis parity B1) its other numbers zero, no rejection (`RestMsgOk`'s; `stepFollower`'s)
    (m.Index' = W64 0 ∧ m.LogTerm' = W64 0 ∧ m.Commit' = W64 0 ∧ m.Reject' = false) →
    -- (raft-final, 2026-10-29, U7: the design's §2.3) the node's leader and term recorded for the
    -- forward (`ownRaftPhysC_xw_record`, before this arm; `stepFollower`'s premise); the stamped
    -- request's refutation from its witness (`ownStepGhost_xferRefute`, in `raft.Step`). (Until then
    -- leader transfer on, `s.gh.xf = false`, D21 M2r.)
    -- (raft-final phase 2) at a follower only: a pre-candidate's leader is hidden (`toPState`)
    (s.role = .follower → s.lead ≠ W64 0 → (s.gh.xw !! (s.lead, s.term)).isSome) →
    -- (antithesis parity B1, transfer source) and the request's sender (`ownRaftPhysC_xsrc_record`,
    -- before this arm; `stepFollower`'s premise)
    (s.role = .follower → s.lead ≠ W64 0 → (s.gh.xsrc !! m.From').isSome) →
    (m.Term' ≠ W64 0 → m.Term' = s.term → s.role = .follower → s.lead = W64 0) →
    (s.role = .follower → s.lead ≠ id) →
    NStateWf s →
    -- (2026-10-22, D38a) a forwarded message has no responses (`stepFollower`'s premise)
    rs = [] →
    -- (2026-10-29, stage U7) a leader's term past `0` (`stepLeader`'s, for `send`'s stamp)
    (s.role = .leader → s.term ≠ W64 0) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
        "Hphys" ∷ ownRaftPhysCV c c.voters r id s ∗
        -- (stage R4) the message, as `Step` received it
        "Hm" ∷ msgInC s.gh.sn.sz ml DFrac.discard ⟨m, ents, sn, ctx, rs⟩ ∗
        -- (2026-11-10, Q8 stage 1 slice 11) the caller's resource and `Step`'s gates
        "HG" ∷ R.G ∗ "Hgates" ∷ stepGates c r id s m ents sn ctx rs R nc }}
      (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
    {{ (err : GoInterface) (s' : NState), RET #err;
        "Hphys" ∷ ownRaftPhysCV c c.voters r id s' ∗
        -- (#33 parity B1) the end state on the path (`StepEndG`): the role's step function's result
        "%Hend" ∷ ⌜StepEndG c id m ents ctx s s'⌝ ∗
        "%Hwf'" ∷ ⌜NStateWf s'⌝ ∗
        "%Hrefines" ∷ ⌜∃ recv, (∀ m' ∈ recv, m' = stepdownMsg id m) ∧
            StepCD c id B m s recv s'⌝ ∗
        "%Herr" ∷ ⌜err = interface.nil⌝ ∗
        "%Hframe" ∷ ⌜NetFrame s s'⌝ ∗
        "%Hterm" ∷ ⌜TermStep m s s'⌝ ∗
        "HG" ∷ stepOut R s'.outbox }} := by
  intro Hty Hent Hctx0 Hzf Hxo Hxso Htr Hlok Hwf Hnors HLT
  have hnh : m.Type' ≠ MsgHup := by rw [Hty]; w32_ne
  have hnv : m.Type' ≠ MsgVote := by rw [Hty]; w32_ne
  have hlead : preLead m = W64 0 := by
    unfold preLead
    rw [if_neg]
    rintro (h | h | h) <;> rw [Hty] at h <;> exact absurd h (by w32_ne)
  have Hty5 : m.Type' = MsgForgetLeader ∨ m.Type' = MsgTimeoutNow ∨ m.Type' = MsgUnreachable ∨
      m.Type' = MsgSnapStatus ∨ m.Type' = MsgTransferLeader := by simp [Hty]
  have Hsnap0 : ∀ (P : IProp GF), ⊢ (⌜m.Type' = MsgSnap⌝ -∗ P : IProp GF) := fun P => by
    iintro %Hc; exfalso; rw [Hty] at Hc; exact absurd Hc (by w32_ne)
  wp_start as ⟨Hphys, Hm, HG, Hgates⟩
  icases msgInC_nn _ _ _ _ $$ Hm with ⟨%Hnn, Hm⟩
  icases msgInC_halfD _ _ _ $$ Hm with ⟨Hm, Hmb⟩
  wp_auto
  wp_gets
  rw [decide_eq_false Hnn]
  wp_auto
  wp_gets
  wp_recv_gate_ns
  try wp_auto
  wp_gets
  by_cases Hz : m.Term' = W64 0
  · -- local: `r.step(r, m)`
    wp_gets
    rw [decide_eq_true Hz]
    wp_auto
    wp_gets
    rw [Hty]
    wp_auto
    wp_gets
    have hnbf : ¬ PreBF m s := PreBF.of_zero Hz
    imod preGate_nobf c r id s m _ _ (.inl Hz) hnbf $$ Hgpre HG with HG
    wp_apply raft.wp_load_stepC $$ Hphys as Hphys
    wp_gets
    rw [show s.stepfn = stepFuncOf s.role from Hwf.1]
    cases Hrole : s.role <;> simp only [stepFuncOf]
    · transfer_follower (if h : s.lead = W64 0 then .inl h else .inr ⟨Hz, Hlok Hrole⟩)
    · local_candidate
    · local_leader
    · local_candidate
  wp_gets
  rw [decide_eq_false Hz]
  wp_auto
  wp_gets
  wp_apply raft.wp_load_TermC $$ Hphys as Hphys
  by_cases Hgt : uint.Z s.term < uint.Z m.Term'
  · -- a later term: step down (no leader adopted), then drop it, leaderless
    wp_gets
    rw [decide_eq_true Hgt]
    wp_auto
    iterate 6 (try (wp_gets; rw [Hty]; try wp_auto))
    wp_gets
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_gets
    wp_apply raft.wp_load_TermC $$ Hphys as Hphys
    wp_gets
    wp_raft_logC
    iterate 6 (try (wp_gets; rw [Hty]; try wp_auto))
    wp_gets
    bf_gate
    wp_apply _P.becomeFollower c r id s m.Term' _ (R.G1 s.outbox) (by exact Int.le_of_lt Hgt) (fun _ => rfl) $$ [$Hphys $Hgb]
      as %pvs ⟨Hphys, HG⟩
    phys_idx HG
    iterate 6 (try (wp_gets; rw [Hty]; try wp_auto))
    wp_gets
    wp_apply raft.wp_load_stepC $$ Hphys as Hphys
    wp_gets
    rw [show ({ becomeFollower s m.Term' (W64 0) with prvals := pvs } : NState).stepfn =
      stepFuncOf .follower from rfl]
    simp only [stepFuncOf]
    wp_gets
    ihave #Hsrc0 : rcvSrc (GF := GF) ({ becomeFollower s m.Term' (W64 0) with prvals := pvs } : NState).gh.sn m.Type' sn $$ []
    · iapply rcvSrc_ne; notsnap_tac
    gates_fol
    try (ihave Hm := Hmb $$ Hm)
    wp_apply _P.stepFollower c ∅ r id { becomeFollower s m.Term' (W64 0) with prvals := pvs }
        ml m ents sn rs (zero_val _) ctx R.G1 R.GE (by simp [Hty])
        (by ty_other) (by ty_other) (by ty_other) (by ty_other) (by ty_other)
        (fun _ => ⟨fun _ => ⟨.inl rfl, Hent, Hctx0, Hzf, fun h => absurd rfl h, fun h => absurd rfl h⟩,
          fun h' => absurd h' (by rw [Hty]; w32_ne)⟩)
        (by ty_other)
      (fun _ => Hnors) Hgok.1 Hgok.2.1 (by xtr_tac) (by xs_tac) (by first | (intro h; simp [becomeFollower, resetTo, resetTo0] at h; done) | (intro h; rw [Hrole] at h; cases h) | (intro h; simp_all)) $$ [Hphys Hm Hsrc0 $HG $Hfg] as %err %s1 %dropped %c1 ⟨Hphys, %Hres, Herrn, HGo⟩
    · iframe Hphys Hsrc0
      wp_gets
      msg_pass
    ihave HG := stepOut_or R _ _ $$ HGo
    obtain ⟨rfl, rfl, Hs1⟩ := followerStepResult_rnoop _ _ _ _ _ _ _ _ _ (by simp [Hty]) Hres
    subst s1
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Herrn with %Herrn
    subst Herrn
    wp_auto
    try phys_out
    iapply HΦ $$ %interface.nil %{ becomeFollower s m.Term' (W64 0) with prvals := pvs }
    iframe Hphys HG
    ipureintro
    have Hfr := stepdown_frame (m := m) (s := s)
      (s' := { becomeFollower s m.Term' (W64 0) with prvals := pvs })
      (by rw [Hty]; w32_ne) (Int.le_of_lt Hgt) rfl rfl rfl rfl rfl
    exact ⟨StepEndG.fn_bf ⟨Hgt, by rw [Hty]; w32_ne, fun h => absurd h.1 (by rw [Hty]; w32_ne)⟩ hlead hnh hnv pvs (StepFnEnd.follower rfl Hres), ⟨rfl, rfl⟩, ⟨[stepdownMsg id m], by simp,
      StepCD.frame (stepdown_rest c id s m pvs Hgt) (by rframe)⟩, rfl,
      Hfr.1, Hfr.2⟩
  wp_gets
  rw [decide_eq_false Hgt]
  wp_auto
  wp_gets
  wp_apply raft.wp_load_TermC $$ Hphys as Hphys
  by_cases Hlt : uint.Z m.Term' < uint.Z s.term
  · -- stale: dropped
    wp_gets
    rw [decide_eq_true Hlt]
    wp_auto
    wp_gets
    stale_cond
    iterate 6 (try (wp_gets; rw [Hty]; try wp_auto))
    wp_gets
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_gets
    wp_apply raft.wp_load_TermC $$ Hphys as Hphys
    wp_gets
    wp_raft_logC
    ihave HG := stepOut_G0 R $$ HG
    try phys_out
    iapply HΦ $$ %interface.nil %s
    iframe Hphys HG
    ipureintro
    exact ⟨StepEndG.stale ⟨Hz, Hlt⟩ (.inl rfl), Hwf, ⟨[], fun _ Hin => absurd Hin List.not_mem_nil,
      StepCD.frame (.refl _) (RFrame.refl _)⟩, rfl,
      NetFrame.refl _, TermStep.refl _ _⟩
  -- the current term: `r.step(r, m)`; a follower of the term has no leader (the premise)
  have Hteq : m.Term' = s.term := by word
  wp_gets
  rw [decide_eq_false Hlt]
  wp_auto
  wp_gets
  rw [Hty]
  wp_auto
  wp_gets
  have hnbf : ¬ PreBF m s := PreBF.of_le (by rw [Hteq]; exact Int.le_refl _)
  imod preGate_nobf c r id s m _ _ (.inr (by rw [Hteq]; exact Int.le_refl _)) hnbf $$ Hgpre HG with HG
  wp_apply raft.wp_load_stepC $$ Hphys as Hphys
  wp_gets
  rw [show s.stepfn = stepFuncOf s.role from Hwf.1]
  cases Hrole : s.role <;> simp only [stepFuncOf]
  · transfer_follower (.inl (Htr Hz Hteq Hrole))
  · local_candidate
  · local_leader
  · local_candidate

set_option maxHeartbeats 2000000 in
/-- `MsgTimeoutNow`. -/
theorem raft.Step.wp_proofMsgTimeoutNow {nc : Bool} (_P : raft.Step.Postulates (GF := GF) (hG := hG))
    (PB : raft.Step.PbPostulates (GF := GF) (hG := hG))
    (c : CfgM) (r : Loc) (id : w64) (s : NState) (ml : Loc) (m : MessageM)
    (ents : List EntryM) (sn : Option SnapshotM) (ctx : List w8) (rs : List Loc) (R : StepG GF) :
    m.Type' = MsgTimeoutNow →
    uint.Z s.term + 1 < 2 ^ 64 →
    uint.Z m.Term' + 1 < 2 ^ 64 →
    NStateWf s →
    -- (D19i part 1) the floor at most `applied` (`hup`'s)
    uint.Z s.logst.fl ≤ uint.Z s.logst.applied →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
        "Hphys" ∷ ownRaftPhysCV c c.voters r id s ∗
        -- (stage R4) the message, as `Step` received it
        "Hm" ∷ msgIn ml DFrac.discard ⟨m, ents, sn, ctx, rs⟩ ∗
        -- (2026-11-10, Q8 stage 1 slice 11) the caller's resource and `Step`'s gates
        "HG" ∷ R.G ∗ "Hgates" ∷ stepGates c r id s m ents sn ctx rs R nc }}
      (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
    {{ (err : GoInterface) (s' : NState), RET #err;
        "Hphys" ∷ ownRaftPhysCV c c.voters r id s' ∗
        -- (#33 parity B1) the end state on the path (`StepEndG`): the role's step function's result
        "%Hend" ∷ ⌜StepEndG c id m ents ctx s s'⌝ ∗
        "%Hwf'" ∷ ⌜NStateWf s'⌝ ∗
        "%Hrefines" ∷ ⌜∃ recv, (∀ m' ∈ recv, m' = stepdownMsg id m) ∧
            StepCD c id B m s recv s'⌝ ∗
        "%Herr" ∷ ⌜err = interface.nil⌝ ∗
        "%Hframe" ∷ ⌜NetFrame s s'⌝ ∗
        "%Hterm" ∷ ⌜TermStep m s s'⌝ ∗
        "HG" ∷ stepOut R s'.outbox }} := by
  intro Hty Hnw Hnwm Hwf Hfla
  have hnh : m.Type' ≠ MsgHup := by rw [Hty]; w32_ne
  have hnv : m.Type' ≠ MsgVote := by rw [Hty]; w32_ne
  have hlead : preLead m = W64 0 := by
    unfold preLead
    rw [if_neg]
    rintro (h | h | h) <;> rw [Hty] at h <;> exact absurd h (by w32_ne)
  have Hty5 : m.Type' = MsgForgetLeader ∨ m.Type' = MsgTimeoutNow ∨ m.Type' = MsgUnreachable ∨
      m.Type' = MsgSnapStatus ∨ m.Type' = MsgTransferLeader := by simp [Hty]
  have Hsnap0 : ∀ (P : IProp GF), ⊢ (⌜m.Type' = MsgSnap⌝ -∗ P : IProp GF) := fun P => by
    iintro %Hc; exfalso; rw [Hty] at Hc; exact absurd Hc (by w32_ne)
  wp_start as ⟨Hphys, Hm, HG, Hgates⟩
  icases msgPtsC_nn _ _ _ _ _ $$ Hm with ⟨%Hnn, Hm⟩
  -- (2026-10-14, stage B7) the log facts the campaign guard reads on the full log
  icases ownRaftPhysC_log_same c r id s $$ Hphys with ⟨Hlog, Hback⟩
  icases ownRaftLog_committed _ _ $$ Hlog with ⟨%Hcm, Hlog⟩
  icases ownRaftLog_nowrap _ _ $$ Hlog with ⟨%Hlnw, Hlog⟩
  ihave Hphys := Hback $$ Hlog
  have Hlogf : (s.logst.snap = none → uint.Z s.logst.prev.index' ≤ uint.Z s.logst.applied) ∧
      uint.Z s.logst.applied ≤ uint.Z s.logst.committed ∧ uint.Z s.logst.committed + 1 < 2 ^ 64 :=
    ⟨Hcm.2, Hcm.1.2.1, by have := Hcm.1.2.2; omega⟩
  wp_auto
  wp_gets
  rw [decide_eq_false Hnn]
  wp_auto
  wp_gets
  wp_recv_gate_ns
  try wp_auto
  wp_gets
  by_cases Hz : m.Term' = W64 0
  · rw [decide_eq_true Hz]
    wp_auto
    wp_gets
    rw [Hty]
    wp_auto
    wp_gets
    have hnbf : ¬ PreBF m s := PreBF.of_zero Hz
    imod preGate_nobf c r id s m _ _ (.inl Hz) hnbf $$ Hgpre HG with HG
    wp_apply raft.wp_load_stepC $$ Hphys as Hphys
    wp_gets
    rw [show s.stepfn = stepFuncOf s.role from Hwf.1]
    cases Hrole : s.role <;> simp only [stepFuncOf]
    · timeout_follower
    · local_candidate
    · local_leader
    · local_candidate
  wp_gets
  rw [decide_eq_false Hz]
  wp_auto
  wp_gets
  wp_apply raft.wp_load_TermC $$ Hphys as Hphys
  by_cases Hgt : uint.Z s.term < uint.Z m.Term'
  · -- a later term: step down (no leader adopted), then campaign
    wp_gets
    rw [decide_eq_true Hgt]
    wp_auto
    iterate 6 (try (wp_gets; rw [Hty]; try wp_auto))
    wp_gets
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_gets
    wp_apply raft.wp_load_TermC $$ Hphys as Hphys
    wp_gets
    wp_raft_logC
    iterate 6 (try (wp_gets; rw [Hty]; try wp_auto))
    wp_gets
    bf_gate
    wp_apply _P.becomeFollower c r id s m.Term' _ (R.G1 s.outbox) (by exact Int.le_of_lt Hgt) (fun _ => rfl) $$ [$Hphys $Hgb]
      as %pvs ⟨Hphys, HG⟩
    phys_idx HG
    iterate 6 (try (wp_gets; rw [Hty]; try wp_auto))
    wp_gets
    wp_apply raft.wp_load_stepC $$ Hphys as Hphys
    wp_gets
    rw [show ({ becomeFollower s m.Term' (W64 0) with prvals := pvs } : NState).stepfn =
      stepFuncOf .follower from rfl]
    simp only [stepFuncOf]
    wp_gets
    ihave #Hsrc0 : rcvSrc (GF := GF) ({ becomeFollower s m.Term' (W64 0) with prvals := pvs } : NState).gh.sn m.Type' sn $$ []
    · iapply rcvSrc_ne; notsnap_tac
    gates_fol
    try (ihave Hm := Hmb $$ Hm)
    wp_apply _P.stepFollower c ∅ r id { becomeFollower s m.Term' (W64 0) with prvals := pvs }
        ml m ents sn rs (zero_val _) ctx R.G1 R.GE (by simp [Hty])
        (by ty_other) (by ty_other) (by ty_other) (by ty_other) (by ty_other)
        (fun _ => ⟨fun h' => absurd h' (by rw [Hty]; w32_ne), fun _ => ⟨Hnwm, ⟨rfl, rfl⟩, Hfla⟩⟩)
        (by ty_other)
      (by notfwd_tac) Hgok.1 Hgok.2.1 (by xtr_tac) (by xs_tac) (by first | (intro h; simp [becomeFollower, resetTo, resetTo0] at h; done) | (intro h; rw [Hrole] at h; cases h) | (intro h; simp_all)) $$ [Hphys Hm Hsrc0 $HG $Hfg] as %err %s1 %dropped %c1 ⟨Hphys, %Hres, Herrn, HGo⟩
    · iframe Hphys Hsrc0
      wp_gets
      msg_pass
    ihave HG := stepOut_or R _ _ $$ HGo
    obtain ⟨rfl, rfl, Hok, Hrl⟩ := followerStepResult_timeout _ _ _ _ _ _ _ _ _ Hty Hres
    have HCD := stepCD_hup (B := B) (m := m) Hok Hnwm Hlogf
    obtain ⟨Hwf1, -, ⟨Hl1, Ht1, Ht2, Hpv1, Hg1⟩, -, Hhg⟩ := Hok
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Herrn with %Herrn
    subst Herrn
    wp_auto
    try phys_out
    iapply HΦ $$ %interface.nil %s1
    iframe Hphys HG
    ipureintro
    have Hfr := stepdown_frame (m := m) (s := s)
      (s' := { becomeFollower s m.Term' (W64 0) with prvals := pvs })
      (by rw [Hty]; w32_ne) (Int.le_of_lt Hgt) rfl rfl rfl rfl rfl
    refine ⟨StepEndG.fn_bf ⟨Hgt, by rw [Hty]; w32_ne, fun h => absurd h.1 (by rw [Hty]; w32_ne)⟩ hlead hnh hnv pvs (StepFnEnd.follower rfl Hres), Hwf1, ⟨[stepdownMsg id m] ++ [], by simp,
      StepCD.trans_frame (stepdown_rest c id s m pvs Hgt) (by rframe) HCD
        (fun _ g hd => ⟨hd.1, fun h => by simp [becomeFollower] at h, hd.2.2.1,
          fun h => absurd (Hty.symm.trans h) (by w32_ne),
          fun h => absurd (Hty.symm.trans h) (by w32_ne)⟩)
        (fun hb => ⟨by simp [becomeFollower], by simpa [becomeFollower, resetTo, resetTo0] using hb.2⟩)⟩, rfl,
      Hfr.1.trans (NetFrame.of_logst Hl1 Hpv1 Hg1), ?_⟩
    refine ⟨Int.le_trans (Int.le_of_lt Hgt) Ht1, fun h => absurd h (by rw [Hty]; w32_ne),
      fun _ _ h => absurd Hty h, fun _ => ?_, fun _ => ?_,
      ⟨fun h => absurd ((Hrl h).symm.trans h) (by simp [becomeFollower]), ?_⟩⟩
    · rw [Hl1]; exact Int.le_refl _
    · have := Int.le_max_right (uint.Z s.term) (uint.Z m.Term')
      have h2 : uint.Z ({ becomeFollower s m.Term' (W64 0) with prvals := pvs } : NState).term
          = uint.Z m.Term' := rfl
      omega
    · -- (U0) the campaign was of the stepped-down follower: no snapshot pending
      exact ⟨fun h1 h2 => absurd (Hhg.snapRoleBack Hl1 h1 h2).1 (by simp [becomeFollower]),
        Hhg.roleUp Hl1 rfl (.inr rfl) (.inr Hty) Hlogf⟩
  wp_gets
  rw [decide_eq_false Hgt]
  wp_auto
  wp_gets
  wp_apply raft.wp_load_TermC $$ Hphys as Hphys
  by_cases Hlt : uint.Z m.Term' < uint.Z s.term
  · -- stale: dropped
    wp_gets
    rw [decide_eq_true Hlt]
    wp_auto
    wp_gets
    stale_cond
    iterate 6 (try (wp_gets; rw [Hty]; try wp_auto))
    wp_gets
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_gets
    wp_apply raft.wp_load_TermC $$ Hphys as Hphys
    wp_gets
    wp_raft_logC
    ihave HG := stepOut_G0 R $$ HG
    try phys_out
    iapply HΦ $$ %interface.nil %s
    iframe Hphys HG
    ipureintro
    exact ⟨StepEndG.stale ⟨Hz, Hlt⟩ (.inl rfl), Hwf, ⟨[], fun _ Hin => absurd Hin List.not_mem_nil,
      StepCD.frame (.refl _) (RFrame.refl _)⟩, rfl,
      NetFrame.refl _, TermStep.refl _ _⟩
  have Hteq : m.Term' = s.term := by word
  wp_gets
  rw [decide_eq_false Hlt]
  wp_auto
  wp_gets
  rw [Hty]
  wp_auto
  wp_gets
  have hnbf : ¬ PreBF m s := PreBF.of_le (by rw [Hteq]; exact Int.le_refl _)
  imod preGate_nobf c r id s m _ _ (.inr (by rw [Hteq]; exact Int.le_refl _)) hnbf $$ Hgpre HG with HG
  wp_apply raft.wp_load_stepC $$ Hphys as Hphys
  wp_gets
  rw [show s.stepfn = stepFuncOf s.role from Hwf.1]
  cases Hrole : s.role <;> simp only [stepFuncOf]
  · timeout_follower
  · local_candidate
  · local_leader
  · local_candidate

end StepProof

end branches

end EtcdGrove
end Perennial
