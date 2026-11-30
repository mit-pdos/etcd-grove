/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.RestartAs`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__RestartAs
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setInt
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setStr
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setLog
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.EffLog
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setConfirmed
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setBool
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsMinus
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.votesMinus
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.TermLogs__Has
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.TermLogs__With
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsP2Laws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.RaftActLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

theorem State.RestartAs.wp_proof
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_setInt : setInt.spec (GF := GF) (hG := hG))
    (wp_setStr : setStr.spec (GF := GF) (hG := hG))
    (wp_setLog : setLog.spec (GF := GF) (hG := hG))
    (wp_EffLog : EffLog.spec (GF := GF) (hG := hG))
    (wp_setConfirmed : setConfirmed.spec (GF := GF) (hG := hG))
    (wp_setBool : setBool.spec (GF := GF) (hG := hG))
    (wp_factsMinus : factsMinus.spec (GF := GF) (hG := hG))
    (wp_votesMinus : votesMinus.spec (GF := GF) (hG := hG))
    (wp_TermLogs_Has : TermLogs.Has.spec (GF := GF) (hG := hG))
    (wp_TermLogs_With : TermLogs.With.spec (GF := GF) (hG := hG)) :
    State.RestartAs.spec (GF := GF) (hG := hG) := by
  intro p s k up u ll l
  wp_start as ⟨#Hs, #Hu, #Hl, %Hk⟩
  obtain ⟨hk0, hk1, hll⟩ := Hk
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  iunfold undoRO at Hu
  icases Hu with ⟨%gu, #Hup, %Hur, #HuSuf, #HuSnap, #HuMsgs, #HuVotes⟩
  iStructNamed Hup
  obtain ⟨hu1, hu2, hu3, hu4, hu5, hu6⟩ := Hur
  ihave %HuSnapLen := logRO_len _ _ $$ HuSnap
  have hk : ((sint.nat k : Nat) : Int) = sint.Z k := by word
  have hk' : ¬ sint.Z k < 0 := by omega
  have hkb : 0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length := ⟨hk0, hk1⟩
  wp_auto
  wp_apply wp_clone p s $$ [Hs] as %q Hq
  · iexact Hs
  try wp_auto
  wp_apply wp_setInt g.CurrentTerm' s.currentTerm k gu.Term' $$ [HCurrentTerm] as %x_currentTerm #Hx_currentTerm
  · iframe HCurrentTerm; ipureintro; rw [HWf.len_currentTerm]; exact hk1
  try wp_auto
  wp_apply wp_set_currentTerm q (s) x_currentTerm (setInt s.currentTerm (sint.Z k) (sint.Z gu.Term')) (by unfold setInt setAt; rw [ite_eq_right hk', List.length_set, HWf.len_currentTerm]) $$ [Hq Hx_currentTerm] as Hq
  · iframe Hq Hx_currentTerm
  try wp_auto
  wp_apply wp_setInt g.VoteTerm' s.voteTerm k gu.VoteTerm' $$ [HVoteTerm] as %x_voteTerm #Hx_voteTerm
  · iframe HVoteTerm; ipureintro; rw [HWf.len_voteTerm]; exact hk1
  try wp_auto
  wp_apply wp_set_voteTerm q ({ s with currentTerm := setInt s.currentTerm (sint.Z k) (sint.Z gu.Term') }) x_voteTerm (setInt s.voteTerm (sint.Z k) (sint.Z gu.VoteTerm')) (by unfold setInt setAt; rw [ite_eq_right hk', List.length_set, HWf.len_voteTerm]) $$ [Hq Hx_voteTerm] as Hq
  · iframe Hq Hx_voteTerm
  try wp_auto
  wp_apply wp_setStr g.VoteFor' s.voteFor k gu.VoteFor' $$ [HVoteFor] as %x_voteFor #Hx_voteFor
  · iframe HVoteFor; ipureintro; rw [HWf.len_voteFor]; exact hk1
  try wp_auto
  wp_apply wp_set_voteFor q ({ s with currentTerm := setInt s.currentTerm (sint.Z k) (sint.Z gu.Term'), voteTerm := setInt s.voteTerm (sint.Z k) (sint.Z gu.VoteTerm') }) x_voteFor (setStr s.voteFor (sint.Z k) gu.VoteFor') (by unfold setStr setAt; rw [ite_eq_right hk', List.length_set, HWf.len_voteFor]) $$ [Hq Hx_voteFor] as Hq
  · iframe Hq Hx_voteFor
  try wp_auto
  wp_apply wp_EffLog ll l gu.Snap' u.snap gu.Base' $$ [Hl HuSnap] as %el #Hel
  · iframe Hl HuSnap
  try wp_auto
  wp_apply wp_setLog g.Log' s.log k el (effLog l u.snap (sint.Z gu.Base')) $$ [HLog Hel] as %x_log #Hx_log
  · iframe HLog Hel; ipureintro; rw [HWf.len_log]; exact hk1
  try wp_auto
  wp_apply wp_set_log q ({ s with currentTerm := setInt s.currentTerm (sint.Z k) (sint.Z gu.Term'), voteTerm := setInt s.voteTerm (sint.Z k) (sint.Z gu.VoteTerm'), voteFor := setStr s.voteFor (sint.Z k) gu.VoteFor' }) x_log (setLog s.log (sint.Z k) (effLog l u.snap (sint.Z gu.Base'))) (by unfold setLog setAt; rw [ite_eq_right hk', List.length_set, HWf.len_log]) $$ [Hq Hx_log] as Hq
  · iframe Hq Hx_log
  try wp_auto
  wp_apply wp_setLog g.Snap' s.snap k gu.Snap' u.snap $$ [HSnap HuSnap] as %x_snap #Hx_snap
  · iframe HSnap HuSnap; ipureintro; rw [HWf.len_snap]; exact hk1
  try wp_auto
  wp_apply wp_set_snap q ({ s with currentTerm := setInt s.currentTerm (sint.Z k) (sint.Z gu.Term'), voteTerm := setInt s.voteTerm (sint.Z k) (sint.Z gu.VoteTerm'), voteFor := setStr s.voteFor (sint.Z k) gu.VoteFor', log := setLog s.log (sint.Z k) (effLog l u.snap (sint.Z gu.Base')) }) x_snap (setLog s.snap (sint.Z k) u.snap) (by unfold setLog setAt; rw [ite_eq_right hk', List.length_set, HWf.len_snap]) $$ [Hq Hx_snap] as Hq
  · iframe Hq Hx_snap
  try wp_auto
  wp_apply wp_setInt g.Base' s.base k gu.Base' $$ [HBase] as %x_base #Hx_base
  · iframe HBase; ipureintro; rw [HWf.len_base]; exact hk1
  try wp_auto
  wp_apply wp_set_base q ({ s with currentTerm := setInt s.currentTerm (sint.Z k) (sint.Z gu.Term'), voteTerm := setInt s.voteTerm (sint.Z k) (sint.Z gu.VoteTerm'), voteFor := setStr s.voteFor (sint.Z k) gu.VoteFor', log := setLog s.log (sint.Z k) (effLog l u.snap (sint.Z gu.Base')), snap := setLog s.snap (sint.Z k) u.snap }) x_base (setInt s.base (sint.Z k) (sint.Z gu.Base')) (by unfold setInt setAt; rw [ite_eq_right hk', List.length_set, HWf.len_base]) $$ [Hq Hx_base] as Hq
  · iframe Hq Hx_base
  try wp_auto
  wp_apply wp_setConfirmed g.Confirmed' s.confirmed k gu.Confirmed' u.confirmed $$ [HConfirmed] as %x_confirmed #Hx_confirmed
  · iframe HConfirmed; ipureintro; exact ⟨hu5, by rw [HWf.len_confirmed]; exact hk1⟩
  try wp_auto
  wp_apply wp_set_confirmed q ({ s with currentTerm := setInt s.currentTerm (sint.Z k) (sint.Z gu.Term'), voteTerm := setInt s.voteTerm (sint.Z k) (sint.Z gu.VoteTerm'), voteFor := setStr s.voteFor (sint.Z k) gu.VoteFor', log := setLog s.log (sint.Z k) (effLog l u.snap (sint.Z gu.Base')), snap := setLog s.snap (sint.Z k) u.snap, base := setInt s.base (sint.Z k) (sint.Z gu.Base') }) x_confirmed (setConfirmed s.confirmed (sint.Z k) u.confirmed) (by unfold setConfirmed setAt; rw [ite_eq_right hk', List.length_set, HWf.len_confirmed]) $$ [Hq Hx_confirmed] as Hq
  · iframe Hq Hx_confirmed
  try wp_auto
  wp_apply wp_setStr g.Role' s.role k go!"follower" $$ [HRole] as %x_role #Hx_role
  · iframe HRole; ipureintro; rw [HWf.len_role]; exact hk1
  try wp_auto
  wp_apply wp_set_role q ({ s with currentTerm := setInt s.currentTerm (sint.Z k) (sint.Z gu.Term'), voteTerm := setInt s.voteTerm (sint.Z k) (sint.Z gu.VoteTerm'), voteFor := setStr s.voteFor (sint.Z k) gu.VoteFor', log := setLog s.log (sint.Z k) (effLog l u.snap (sint.Z gu.Base')), snap := setLog s.snap (sint.Z k) u.snap, base := setInt s.base (sint.Z k) (sint.Z gu.Base'), confirmed := setConfirmed s.confirmed (sint.Z k) u.confirmed }) x_role (setStr s.role (sint.Z k) go!"follower") (by unfold setStr setAt; rw [ite_eq_right hk', List.length_set, HWf.len_role]) $$ [Hq Hx_role] as Hq
  · iframe Hq Hx_role
  try wp_auto
  wp_apply wp_setInt g.CommitIndex' s.commitIndex k (W64 0) $$ [HCommitIndex] as %x_commitIndex #Hx_commitIndex
  · iframe HCommitIndex; ipureintro; rw [HWf.len_commitIndex]; exact hk1
  try wp_auto
  wp_apply wp_set_commitIndex q ({ s with currentTerm := setInt s.currentTerm (sint.Z k) (sint.Z gu.Term'), voteTerm := setInt s.voteTerm (sint.Z k) (sint.Z gu.VoteTerm'), voteFor := setStr s.voteFor (sint.Z k) gu.VoteFor', log := setLog s.log (sint.Z k) (effLog l u.snap (sint.Z gu.Base')), snap := setLog s.snap (sint.Z k) u.snap, base := setInt s.base (sint.Z k) (sint.Z gu.Base'), confirmed := setConfirmed s.confirmed (sint.Z k) u.confirmed, role := setStr s.role (sint.Z k) go!"follower" }) x_commitIndex (setInt s.commitIndex (sint.Z k) (sint.Z (W64 0))) (by unfold setInt setAt; rw [ite_eq_right hk', List.length_set, HWf.len_commitIndex]) $$ [Hq Hx_commitIndex] as Hq
  · iframe Hq Hx_commitIndex
  try wp_auto
  wp_apply wp_setInt g.LastApplied' s.lastApplied k gu.Snap'.len $$ [HLastApplied] as %x_lastApplied #Hx_lastApplied
  · iframe HLastApplied; ipureintro; rw [HWf.len_lastApplied]; exact hk1
  try wp_auto
  wp_apply wp_set_lastApplied q ({ s with currentTerm := setInt s.currentTerm (sint.Z k) (sint.Z gu.Term'), voteTerm := setInt s.voteTerm (sint.Z k) (sint.Z gu.VoteTerm'), voteFor := setStr s.voteFor (sint.Z k) gu.VoteFor', log := setLog s.log (sint.Z k) (effLog l u.snap (sint.Z gu.Base')), snap := setLog s.snap (sint.Z k) u.snap, base := setInt s.base (sint.Z k) (sint.Z gu.Base'), confirmed := setConfirmed s.confirmed (sint.Z k) u.confirmed, role := setStr s.role (sint.Z k) go!"follower", commitIndex := setInt s.commitIndex (sint.Z k) (sint.Z (W64 0)) }) x_lastApplied (setInt s.lastApplied (sint.Z k) (sint.Z gu.Snap'.len)) (by unfold setInt setAt; rw [ite_eq_right hk', List.length_set, HWf.len_lastApplied]) $$ [Hq Hx_lastApplied] as Hq
  · iframe Hq Hx_lastApplied
  try wp_auto
  wp_apply wp_setBool g.Transfer' s.transfer k false $$ [HTransfer] as %x_transfer #Hx_transfer
  · iframe HTransfer; ipureintro; rw [HWf.len_transfer]; exact hk1
  try wp_auto
  wp_apply wp_set_transfer q ({ s with currentTerm := setInt s.currentTerm (sint.Z k) (sint.Z gu.Term'), voteTerm := setInt s.voteTerm (sint.Z k) (sint.Z gu.VoteTerm'), voteFor := setStr s.voteFor (sint.Z k) gu.VoteFor', log := setLog s.log (sint.Z k) (effLog l u.snap (sint.Z gu.Base')), snap := setLog s.snap (sint.Z k) u.snap, base := setInt s.base (sint.Z k) (sint.Z gu.Base'), confirmed := setConfirmed s.confirmed (sint.Z k) u.confirmed, role := setStr s.role (sint.Z k) go!"follower", commitIndex := setInt s.commitIndex (sint.Z k) (sint.Z (W64 0)), lastApplied := setInt s.lastApplied (sint.Z k) (sint.Z gu.Snap'.len) }) x_transfer (setBool s.transfer (sint.Z k) false) (by unfold setBool setAt; rw [ite_eq_right hk', List.length_set, HWf.len_transfer]) $$ [Hq Hx_transfer] as Hq
  · iframe Hq Hx_transfer
  try wp_auto
  wp_apply wp_factsMinus g.Msgs' s.msgs gu.Msgs' u.msgs $$ [HMsgs HuMsgs] as %x_msgs #Hx_msgs
  · iframe HMsgs HuMsgs
  try wp_auto
  wp_apply wp_set_msgs q ({ s with currentTerm := setInt s.currentTerm (sint.Z k) (sint.Z gu.Term'), voteTerm := setInt s.voteTerm (sint.Z k) (sint.Z gu.VoteTerm'), voteFor := setStr s.voteFor (sint.Z k) gu.VoteFor', log := setLog s.log (sint.Z k) (effLog l u.snap (sint.Z gu.Base')), snap := setLog s.snap (sint.Z k) u.snap, base := setInt s.base (sint.Z k) (sint.Z gu.Base'), confirmed := setConfirmed s.confirmed (sint.Z k) u.confirmed, role := setStr s.role (sint.Z k) go!"follower", commitIndex := setInt s.commitIndex (sint.Z k) (sint.Z (W64 0)), lastApplied := setInt s.lastApplied (sint.Z k) (sint.Z gu.Snap'.len), transfer := setBool s.transfer (sint.Z k) false }) x_msgs (factsMinus s.msgs u.msgs) $$ [Hq Hx_msgs] as Hq
  · iframe Hq Hx_msgs
  try wp_auto
  wp_apply wp_votesMinus g.Votes' s.votes gu.Votes' u.votes $$ [HVotes HuVotes] as %x_votes #Hx_votes
  · iframe HVotes HuVotes
  try wp_auto
  wp_apply wp_set_votes q ({ s with currentTerm := setInt s.currentTerm (sint.Z k) (sint.Z gu.Term'), voteTerm := setInt s.voteTerm (sint.Z k) (sint.Z gu.VoteTerm'), voteFor := setStr s.voteFor (sint.Z k) gu.VoteFor', log := setLog s.log (sint.Z k) (effLog l u.snap (sint.Z gu.Base')), snap := setLog s.snap (sint.Z k) u.snap, base := setInt s.base (sint.Z k) (sint.Z gu.Base'), confirmed := setConfirmed s.confirmed (sint.Z k) u.confirmed, role := setStr s.role (sint.Z k) go!"follower", commitIndex := setInt s.commitIndex (sint.Z k) (sint.Z (W64 0)), lastApplied := setInt s.lastApplied (sint.Z k) (sint.Z gu.Snap'.len), transfer := setBool s.transfer (sint.Z k) false, msgs := factsMinus s.msgs u.msgs }) x_votes (votesMinus s.votes u.votes) $$ [Hq Hx_votes] as Hq
  · iframe Hq Hx_votes
  try wp_auto
  ihave #Hro := strsRO_at g.Role' s.role k (by rw [HWf.len_role]; exact hkb) $$ HRole
  wp_apply wp_load_at g.Role' k _ hk0 $$ [Hro]
  · iexact Hro
  try iintro -
  try wp_auto
  have hfin : ∀ (ll' : TermFn (List Entry)), ll' = (if s.role[sint.nat k]! == leader && s.ledLog.has (s.currentTerm[sint.nat k]!) then s.ledLog.with (s.currentTerm[sint.nat k]!) l else s.ledLog) →
      ({ s with currentTerm := setInt s.currentTerm (sint.Z k) (sint.Z gu.Term'), voteTerm := setInt s.voteTerm (sint.Z k) (sint.Z gu.VoteTerm'), voteFor := setStr s.voteFor (sint.Z k) gu.VoteFor', log := setLog s.log (sint.Z k) (effLog l u.snap (sint.Z gu.Base')), snap := setLog s.snap (sint.Z k) u.snap, base := setInt s.base (sint.Z k) (sint.Z gu.Base'), confirmed := setConfirmed s.confirmed (sint.Z k) u.confirmed, role := setStr s.role (sint.Z k) go!"follower", commitIndex := setInt s.commitIndex (sint.Z k) (sint.Z (W64 0)), lastApplied := setInt s.lastApplied (sint.Z k) (sint.Z gu.Snap'.len), transfer := setBool s.transfer (sint.Z k) false, msgs := factsMinus s.msgs u.msgs, votes := votesMinus s.votes u.votes, ledLog := ll' } : State) = s.restartAs (sint.nat k) u l := by
    intro ll' hll'
    unfold State.restartAs
    rw [hk, ← hu1, ← hu2, ← hu3, ← hu6, ← HuSnapLen]
    split
    · rename_i hc; rw [hll', if_pos hc]; rfl
    · rename_i hc; rw [hll', if_neg hc]; rfl
  wp_if_destruct
  · have hrl : (s.role[sint.nat k]! == leader) = true := by simpa [leader] using Hif
    icases intsRO_at g.CurrentTerm' s.currentTerm k (by rw [HWf.len_currentTerm]; exact hkb) $$ HCurrentTerm with ⟨%wc, #Hwc, %Hwcv⟩
    try wp_auto
    wp_apply wp_load_at g.CurrentTerm' k wc hk0 $$ [Hwc]
    · iexact Hwc
    try iintro -
    try wp_auto
    rw [github_com.hashicorp.raft.examples.antithesis.check.TermLogs.TypeAssumptions.ptr_Has_unfold.method_unfold]
    try wp_auto
    wp_apply wp_TermLogs_Has g.LedLog' s.ledLog wc $$ [HLedLog]
    · iexact HLedLog
    rw [Hwcv]
    cases hh : s.ledLog.has (s.currentTerm[sint.nat k]!)
    · try wp_auto
      iapply HΦ
      rw [← hfin s.ledLog (by rw [hrl, hh]; rfl)]
      iexact Hq
    · try wp_auto
      wp_apply wp_load_at g.CurrentTerm' k wc hk0 $$ [Hwc]
      · iexact Hwc
      try iintro -
      try wp_auto
      rw [github_com.hashicorp.raft.examples.antithesis.check.TermLogs.TypeAssumptions.ptr_With_unfold.method_unfold]
      try wp_auto
      wp_apply wp_TermLogs_With g.LedLog' s.ledLog wc ll l $$ [HLedLog Hl] as %x_ll #Hx_ll
      · iframe HLedLog Hl; ipureintro; exact hll
      try wp_auto
      wp_apply wp_set_ledLog q ({ s with currentTerm := setInt s.currentTerm (sint.Z k) (sint.Z gu.Term'), voteTerm := setInt s.voteTerm (sint.Z k) (sint.Z gu.VoteTerm'), voteFor := setStr s.voteFor (sint.Z k) gu.VoteFor', log := setLog s.log (sint.Z k) (effLog l u.snap (sint.Z gu.Base')), snap := setLog s.snap (sint.Z k) u.snap, base := setInt s.base (sint.Z k) (sint.Z gu.Base'), confirmed := setConfirmed s.confirmed (sint.Z k) u.confirmed, role := setStr s.role (sint.Z k) go!"follower", commitIndex := setInt s.commitIndex (sint.Z k) (sint.Z (W64 0)), lastApplied := setInt s.lastApplied (sint.Z k) (sint.Z gu.Snap'.len), transfer := setBool s.transfer (sint.Z k) false, msgs := factsMinus s.msgs u.msgs, votes := votesMinus s.votes u.votes }) x_ll (s.ledLog.with (sint.Z wc) l) $$ [Hq Hx_ll] as Hq
      · iframe Hq Hx_ll
      try wp_auto
      iapply HΦ
      rw [← hfin (s.ledLog.with (sint.Z wc) l) (by rw [hrl, hh, Hwcv]; rfl)]
      iexact Hq
  · try wp_auto
    iapply HΦ
    rw [← hfin s.ledLog (by rw [if_neg (by simp [leader]; intro h; exact absurd h (by simpa using Hif))])]
    iexact Hq

end proof

end HraftCheck
end EtcdGrove
end Perennial
