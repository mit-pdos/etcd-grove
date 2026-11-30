/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.Remember`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Remember
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsMinus
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.votesMinus
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setUndo
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws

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

set_option goose.wp.extras false in
theorem State.Remember.wp_proof
    (wp_fm : factsMinus.spec (GF := GF) (hG := hG))
    (wp_vm : votesMinus.spec (GF := GF) (hG := hG))
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_su : setUndo.spec (GF := GF) (hG := hG)) :
    State.Remember.spec (GF := GF) (hG := hG) := by
  intro p s np ns k up u
  wp_start as ⟨#Hs, Hns, Hu, %Hpre⟩
  obtain ⟨Hk0, Hk1, Hcfg⟩ := Hpre
  ihave Hns2 := stateOwn_persist np ns $$ Hns
  imod Hns2 with #Hns2
  ihave #Hn0 := Hns2
  iunfold stateRO at Hn0
  icases Hn0 with ⟨%g2, #Hp2, #Hf2⟩
  iNamed Hf2
  iNamed Hf
  iStructNamed Hp2
  irename HMsgs => HnMsgs
  irename HVotes => HnVotes
  irename Msgs => nMsgs
  irename Votes => nVotes
  iclear Cfg CurrentTerm VoteTerm VoteFor Log Snap Base Role CommitIndex LastApplied Transfer Confirmed Leaders LedLog I Ready Undo Done Pending Chain TermLen SrvLen Viol Tn Junk HCfg HCurrentTerm HVoteTerm HVoteFor HLog HSnap HBase HRole HCommitIndex HLastApplied HTransfer HConfirmed HLeaders HLedLog HReady HUndo HDone HPending HChain HTermLen HSrvLen HViol HTn HJunk
  have HWfn := HWf
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  iunfold undoOwn at Hu
  icases Hu with ⟨%gu, Hgu, %Hur, #Hus, #Husn, #Hum, #Huv⟩
  wpx
  wp_apply wp_fm g2.Msgs' ns.msgs g.Msgs' s.msgs $$ [HnMsgs HMsgs] as %fm #Hfm
  · iframe HnMsgs HMsgs
  wpx
  wp_apply wp_vm g2.Votes' ns.votes g.Votes' s.votes $$ [HnVotes HVotes] as %vm #Hvm
  · iframe HnVotes HVotes
  wpx
  wp_apply wp_clone np ns $$ [Hns2] as %q Hq
  · iexact Hns2
  wpx
  ipersist u
  have hk' : ((sint.nat k : Nat) : Int) = sint.Z k := sint_nat_cast Hk0
  wp_apply wp_su g.Undo' s.undo k u_ptr (some { u with msgs := factsMinus ns.msgs s.msgs, votes := votesMinus ns.votes s.votes }) $$ [HUndo] as %out #Hout
  · iframe HUndo
    isplitl
    · iunfold undoRO
      iexists _
      iframe u
      isplitr
      · ipureintro; exact Hur
      iframe Hus Husn Hfm Hvm
    ipureintro; rw [HWf.len_undo]; exact Hk1
  wpx
  wp_apply wp_set_undo q ns out (setUndo s.undo (sint.Z k) (some { u with msgs := factsMinus ns.msgs s.msgs, votes := votesMinus ns.votes s.votes })) (by unfold setUndo setAt; rw [if_neg (by omega), List.length_set, HWf.len_undo, Hcfg]) $$ [Hq Hout] as Hq
  · iframe Hq Hout
  wpx
  iapply HΦ
  unfold State.remember
  rw [hk']
  iexact Hq

end proof

end HraftCheck
end EtcdGrove
end Perennial
