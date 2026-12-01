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
  fun r γ rc i rpc p rq γc s st tid c => by
  wp_start as ⟨#Hr, Hm, Htok, Hp, Hbag, Hann, Hch⟩
  ihave #Hcft := isRaft_cftCell r γ rc i $$ Hr
  wp_auto
  wp_apply wp_setLeader r γ rc i _ _ $$ [$Hr $Htok] as Htok
  icases mainOwnAt_split_pw r γ rc i s st $$ Hm with ⟨Hpw, %cfg, %ccfg, %cidx, %li, Hc, #Hcfg, %Hli, Hst, Hm⟩
  rw [show (Candidate : val) = #stCandidate from rfl]
  wp_apply wp_setState r γ rc i _ stCandidate s $$ [$Hr $Hst $Htok] as ⟨Hst, -, Htok⟩
  · isplitr; · unfold ldrArg; ileft; ipureintro; right; rfl
    iapply obsArg_state γ i s stCandidate (Or.inr rfl)
  -- (#68 H2 R3) the transfer flag set with the TimeoutNow's token (`reqAnn`'s `hk.net.tn`)
  iunfold reqAnn at Hann
  icases Hann with ⟨#Htn, -, Hfl⟩
  wp_apply wp_cft_Store wp_Bool_Store r _ true $$ [$Hcft]
  · iright; iexact Htn
  wp_alloc q as Hq
  wp_auto
  -- (#68 H2b, R5) the answer's `done`, from the flight token (`respLaw`)
  ihave %Hlaw := isRaft_respLaw r γ rc i $$ Hr
  ihave #Hdur := isRaft_durInv r γ rc i $$ Hr
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  ihave Hdn := respFire_any_pw γ rc i (.tn c) true 0 γc Hlaw (fun _ _ => True.intro) (fun _ => True.intro)
    $$ [$Hdur $Hfl $Hch $Hpw]
  imod Hdn $$ Hnc with ⟨Hnc, Hdone, Hpw, Hw⟩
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
  imod (respSent_pw rc _ _ _ _) $$ [Hpw Hw Hsent] with Hpw
  · iframe Hpw Hw Hsent
  imodintro
  iapply HΦ
  iframe Htok
  iapply Hm $$ %stCandidate [] [$Hc] [$Hst] [$Hpw]
  ipureintro; left; decide

end proof

end Perennial
