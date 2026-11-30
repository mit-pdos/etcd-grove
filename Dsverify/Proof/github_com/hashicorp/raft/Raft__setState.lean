/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Proof/github_com/hashicorp/raft/Raft__setState.lean (241f27e).
-/
/-
The proof of `raft.(*Raft).setState`: clears the leader (`setLeader("", "")`), stores the state
in the state cell, and observes the new state if it changed (the observation's argument
`obsArg` is the caller's, passed through `observe`).
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.Raft__setState
public import Dsverify.Spec.github_com.hashicorp.raft.Raft__setLeader
public import Dsverify.Spec.github_com.hashicorp.raft.Raft__observe
public import Dsverify.Spec.github_com.hashicorp.raft.raftState__getState
public import Dsverify.Spec.github_com.hashicorp.raft.raftState__setState

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]

open github_com.hashicorp.raft proto gprot

theorem github_com.hashicorp.raft.Raft.setState.wp_proof
    (wp_setLeader : github_com.hashicorp.raft.Raft.setLeader.spec (GF := GF) (hG := hG))
    (wp_getState : github_com.hashicorp.raft.raftState.getState.spec (GF := GF) (hG := hG))
    (wp_rsSetState : github_com.hashicorp.raft.raftState.setState.spec (GF := GF) (hG := hG))
    (wp_observe : github_com.hashicorp.raft.Raft.observe.spec (GF := GF) (hG := hG)) :
    github_com.hashicorp.raft.Raft.setState.spec (GF := GF) (hG := hG) := by
  intro r γ rc i st0 st s tid
  wp_start as ⟨#His, Hst, %Hok, Harg, Htok⟩
  ihave #Hcell := isRaft_stateCell r γ rc i $$ His
  wp_auto
  wp_apply wp_setLeader $$ [$Htok] as Htok
  · iframe #
  wp_apply wp_getState.1 $$ [$Hst] as Hst
  · iframe #
  -- (#68 H2b, helper rx) the client's mirror moves at the store (`roleLaw`, with the observers' `obsArg`)
  ihave %Hrl := isRaft_roleLaw r γ rc i $$ His
  ihave #Harg := Harg
  wp_apply wp_rsSetState $$ [$Hst] as Hst
  · iframe #
    isplitr; · ipureintro; exact Hok
    iintro Hro
    iapply (Hrl st0 st s Hok) $$ [$Harg $Hro]
  wp_if_destruct
  · iapply HΦ; iframe; try iframe #
  · -- (#68 H2 R6) the observers get a quarter of the new role
    ihave ⟨Hst, Hq⟩ := (ghostVar_split_half rc.dur.role (1 : Qp).half st).1 $$ Hst
    wp_apply (wp_observe r γ rc i s _ tid st0) $$ [$Harg $Htok Hq] as ⟨Harg, Hro, Htok⟩
    · iframe #
      unfold obsRole roleW
      iright; iexists st; iframe Hq; ipureintro
      refine ⟨rfl, ?_⟩
      first | assumption | (intro h; subst h; simp_all)
    unfold obsRole roleW
    icases Hro with (%h | ⟨%st', -, Hq⟩)
    · exfalso; exact h _ rfl
    icombine Hst Hq gives %hh
    have e := hh.2
    subst e
    ihave Hst := (ghostVar_split_half rc.dur.role (1 : Qp).half _).2 $$ [Hst Hq]
    · iframe
    iapply HΦ; iframe

end proof

end Perennial
