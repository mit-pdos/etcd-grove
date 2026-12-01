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
  wp_start as ⟨#His, Hst, Hldr, Harg, Htn, Htok⟩
  ihave #Hcell := isRaft_stateCell r γ rc i $$ His
  ihave #Hd := isRaft_durInv r γ rc i $$ His
  iapply wp_fupd
  wp_auto
  wp_apply wp_setLeader $$ [$Htok] as Htok
  · iframe #
  wp_apply wp_getState.1 $$ [$Hst] as Hst
  · iframe #
  -- (#68 H2b, helper rx) the client's mirror moves at the store (`roleLaw`, with the observers' `obsArg`);
  -- (helper lc) with the crash state's role quarter and the observation token
  ihave #Hrl := isRaft_roleLaw r γ rc i $$ His
  iunfold roleLaw at Hrl
  icases Hrl with ⟨#Hrl1, #Hrl2, -⟩
  ihave #Harg := Harg
  ihave ⟨Hldr, %hst2⟩ := ldrArg_valid rc s st0 st $$ Hldr
  obtain ⟨hst, hlc⟩ := hst2
  wp_apply (wp_rsSetState r γ rc i st iprop(ghostVar rc.dur.role (1 : Qp).half.half st ∗
      ghostVar rc.names.ob (1 : Qp).half true ∗ ldrArg rc s st0 st ∗ tnOut rc.hk i st ∗
      ∃ k : Nat, rc.hk.elect.due i st k s.term ∗ obsDueOk rc false k ∗ ⌜st0 = st → k ≠ 1⌝)) $$ [Hst Hldr Htn]
  · iframe #
    isplitr; · ipureintro; exact hst
    iintro %y %X ⟨Hg, Hro, Hob, Hc⟩
    -- a leader's view of its state agrees with the crash state's
    ihave ⟨Hc, Hldr, %Hag⟩ : durCore γ rc i X ∗ ldrArg rc s st0 st ∗
        ⌜st = stLeader → X.s = s ∧ X.tp = none⌝ $$ [Hc Hldr]
    · unfold ldrArg
      icases Hldr with (%h | ⟨%h, Hsv⟩)
      · iframe; isplitl []; · ileft; ipureintro; exact h
        ipureintro; intro hl; rcases h with h | h <;> (rw [hl] at h; cases h)
      · ihave Hsv : srvVP rc s none none $$ [Hsv]
        · unfold srvV srvVP; iexact Hsv
        ihave ⟨Hc, Hsv, %Hag⟩ := durCore_srvVP_agree γ rc i X s none none $$ [Hc Hsv]
        · iframe
        ihave Hsv : srvV rc s $$ [Hsv]
        · unfold srvV srvVP; iexact Hsv
        iframe Hc; isplitl [Hsv]; · iright; iframe Hsv; ipureintro; exact h
        ipureintro; intro _; exact ⟨Hag.1, Hag.2.1⟩
    ihave ⟨%hy, Hw, Hcb⟩ := durCore_role γ rc i X st0 y $$ [Hc Hst Hg]
    · iframe
    subst hy
    ihave ⟨Hready, Hob, Hw⟩ := cellObs_ready rc i y y $$ [Hob Hw]
    · iframe
    imod Hrl1 $$ %y %st %s %hst %hlc [Harg Hro Hready Htn] with ⟨Hro, Htn, %k, Hdue, #Hk, %hk⟩
    · iframe; iframe #
    imod (ghostVar_update st rc.dur.role y) $$ Hw with Hw
    ihave ⟨Hw1, Hw2⟩ := (ghostVar_split_half rc.dur.role 1 st).1 $$ Hw
    ihave ⟨Hc1, Hc2⟩ := (ghostVar_split_half rc.dur.role (1 : Qp).half st).1 $$ Hw1
    ihave ⟨Hp1, Hp2⟩ := (ghostVar_split_half rc.dur.role (1 : Qp).half st).1 $$ Hw2
    imod (ghostVar_update true rc.names.ob false) $$ Hob with Hob
    ihave ⟨Hob1, Hob2⟩ := (ghostVar_split_half rc.names.ob 1 true).1 $$ Hob
    -- the crash state's quarter at `st`, with a leader's facts
    ihave Hc := Hcb $$ %st Hc2 [Harg]
    · unfold ldrFacts
      by_cases hl : st = stLeader
      · rw [if_pos hl]
        obtain ⟨hs, htp⟩ := Hag hl
        subst hl
        have hl := (obsArg_leader (GF := GF) (hk := rc.hk) γ i s).1
        unfold leaderObs at hl
        ihave ⟨#Hl, #Hq, #Hv, #Hran⟩ := hl $$ Harg
        rw [hs, htp]
        isplitl []; · ipureintro; rfl
        iframe #
      · rw [if_neg hl]; itrivial
    imodintro
    iframe Hc1 Hro Hc
    isplitl [Hp1 Hob1]
    · unfold cellObs; iright; iframe
    iframe Hp2 Hob2 Hldr Htn
    iexists k; iframe Hdue; iframe #; ipureintro; exact hk
  iintro ⟨Hq, Hobm, Hldr, Htn, %k, Hdue, #Hk, %hk⟩
  wp_auto
  -- the observers (if the role changed), which settle the observation token; then the client takes it back
  wp_if_destruct
  · have hk1 : k ≠ 1 := hk (by assumption)
    ihave ⟨Hv, Hldrb⟩ := ldrArg_srvVIf rc s st0 st $$ Hldr
    imod Hrl2 $$ %st %k %s %hk1 Hdue Hv with ⟨Hready, Hv, #Hled⟩
    ihave Hldr := Hldrb $$ Hv
    imod (cellObs_close rc i r st) $$ [Hq Hobm Hready] with Hst
    · iframe; iframe #
    iapply HΦ; iframe; try iframe #
  · wp_apply (wp_observe r γ rc i s _ tid st0) $$ [$Harg $Htok Hq Hdue] as ⟨Harg', Hro, Htok⟩
    · iframe #
      unfold obsRole roleW
      iright; iexists st; iframe Hq
      isplitr
      · ipureintro
        refine ⟨rfl, ?_⟩
        first | assumption | (intro h; subst h; simp_all)
      iexists k; iframe; iframe #
    unfold obsRole roleW
    icases Hro with (%h | ⟨%st', %hd, Hq, %k', Hdue, Hk'⟩)
    · exfalso; exact h _ rfl
    ihave %hk' : ⌜k' ≠ 1⌝ $$ [Hk']
    · unfold obsDueOk; iexact Hk'
    have hst' : st' = st := by
      have h := hd.1
      simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq, true_and] at h
      exact (go.intoVal_inj h).symm
    subst hst'
    ihave ⟨Hv, Hldrb⟩ := ldrArg_srvVIf rc s st0 st' $$ Hldr
    imod Hrl2 $$ %st' %k' %s %hk' Hdue Hv with ⟨Hready, Hv, #Hled⟩
    ihave Hldr := Hldrb $$ Hv
    imod (cellObs_close rc i r st') $$ [Hq Hobm Hready] with Hst
    · iframe; iframe #
    iapply HΦ; iframe; try iframe #

end proof

end Perennial
