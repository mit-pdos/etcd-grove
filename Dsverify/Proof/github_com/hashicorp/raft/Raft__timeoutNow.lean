/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Proof/github_com/hashicorp/raft/Raft__timeoutNow.lean (241f27e).
-/
/-
The proof of `raft.(*Raft).timeoutNow` (stage 2): `setLeader("", "")`, `setState(Candidate)`, the
transfer flag set, and the (empty) response.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.Raft__timeoutNow
public import Dsverify.Spec.github_com.hashicorp.raft.Raft__setLeader
public import Dsverify.Spec.github_com.hashicorp.raft.Raft__setState
public import Dsverify.Spec.github_com.hashicorp.raft.RPC__Respond
public import Dsverify.Proof.github_com.hashicorp.raft.main.MainCLemmas
public import Dsverify.Proof.github_com.hashicorp.raft.handlers.Base
public import Dsverify.Proof.github_com.hashicorp.raft.DurHelpers
public import Perennial.Spec.sync.atomic.Bool__Store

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

theorem github_com.hashicorp.raft.Raft.timeoutNow.wp_proof
    (wp_setLeader : github_com.hashicorp.raft.Raft.setLeader.spec (GF := GF) (hG := hG))
    (wp_setState : github_com.hashicorp.raft.Raft.setState.spec (GF := GF) (hG := hG))
    (wp_Respond : github_com.hashicorp.raft.RPC.Respond.spec (GF := GF) (hG := hG))
    (wp_Bool_Store : sync.atomic.Bool.Store.spec (GF := GF) (hG := hG)) :
    github_com.hashicorp.raft.Raft.timeoutNow.spec (GF := GF) (hG := hG) :=
  fun r γ rc i rpc p rq γc s st tid c F b o => by
  wp_start as ⟨#Hr, Hm, HF, Htok, Hp, Hbag, Hann, Hch⟩
  ihave #Hcft := isRaft_cftCell r γ rc i $$ Hr
  wp_auto
  wp_apply wp_setLeader r γ rc i _ _ $$ [$Hr $Htok] as Htok
  -- (#68 H2b, helper hk: X1) the TimeoutNow token out of the slot, for the client's response law
  icases mainOwnAtG_split_pwT r γ rc i s st _ $$ Hm with ⟨Hsl, Hpw, %cfg, %ccfg, %cidx, %li, Hc, #Hcfg, %Hli,
    Hst, Hm⟩
  -- (#68 H2b, helper hr: P5-G3) the store of `Candidate` closes the pre-election epoch, before the flag's store
  icases tnIn_candV rc.hk i st b o $$ Hsl with ⟨Htin, Hsl⟩
  rw [show (Candidate : val) = #stCandidate from rfl]
  wp_apply wp_setState r γ rc i _ stCandidate s $$ [$Hr $Hst $Htok Htin] as ⟨Hst, -, Htok, Htout⟩
  · isplitr; · unfold ldrArg; ileft; ipureintro; right; rfl
    isplitr; · iapply obsArg_state γ i s stCandidate (Or.inr rfl)
    iexact Htin
  ihave Hsl := Hsl $$ Htout
  iunfold mslotV at Hsl
  icases Hsl with ⟨Htn, Hpv, -⟩
  -- (#68 H2 R3) the transfer flag set, (helper hk: X1) its mirror with it
  iunfold reqAnn at Hann
  icases Hann with ⟨-, -, Hfl⟩
  wp_apply (wp_cft_StoreM wp_Bool_Store r rc F true) $$ [$Hcft $HF] as HF
  wp_alloc q as Hq
  wp_auto
  -- (#68 H2b, R5) the answer's `done`, from the flight token (`respLaw`); (helper hk) the token turned `true`, the
  -- role parked until the send (X2)
  ihave %Hlaw := isRaft_respLaw r γ rc i $$ Hr
  ihave #Hdur := isRaft_durInv r γ rc i $$ Hr
  -- (#68 H2b, helper hx: X3) the `state` cell, settled at `Candidate`, lends the client its mirror and `ready`
  ihave #Hsc := isRaft_stateCell r γ rc i $$ Hr
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  ihave Hdn := respFire_tn_pw γ rc i r c γc Hlaw $$ [$Hdur $Hsc $Hfl $Hch $Hpw $Hst $Htn]
  imod Hdn $$ Hnc with ⟨Hnc, Hdone, Hpw, Hst, Hw⟩
  iframe Hnc
  imodintro
  iapply wp_fupd
  wp_apply wp_Respond rpc_ptr rpc γc _ _ _ $$ [$rpc $Hbag Hq Hdone] as ⟨rpc, Hsent⟩
  · unfold rpcRespOkP
    iexists q
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    unfold tnRespQ
    iexists _
    iframe Hq
    isplitr [Hdone]
    · iexists [], []
      isplitl
      · iapply ownSlice_nil
      · iapply ownSlice_nil
    · simp only [raftAnn]; iexact Hdone
  -- (#68 H2b, helper hz: §12.8.f G1) the TimeoutNow token back with the send
  imod (respSent_pwX rc _ _ _ _ _) $$ [Hpw Hst Hw Hsent] with ⟨Hpw, Hst, Htn⟩
  · iframe Hpw Hst Hw Hsent
  imodintro
  iapply HΦ
  iframe Htok HF
  iapply Hm $$ %stCandidate %(mslotV rc.hk i stCandidate true none) [] [$Hc] [$Hst] [$Hpw] [Htn Hpv]
  · ipureintro; left; decide
  · unfold mslotV; iframe; ipureintro; intro _; rfl

end proof

end Perennial
