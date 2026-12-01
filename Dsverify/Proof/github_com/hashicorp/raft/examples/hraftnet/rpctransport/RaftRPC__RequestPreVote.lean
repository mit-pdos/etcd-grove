/-
The proof of `rpctransport.RaftRPC.RequestPreVote`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.RaftRPC__RequestPreVote
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.fromPreVoteReq
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.toPreVoteResp
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport__deliver

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.rpctransport.Assumptions]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

open github_com.hashicorp.raft.examples.hraftnet.rpctransport


theorem github_com.hashicorp.raft.examples.hraftnet.rpctransport.RaftRPC.RequestPreVote.wp_proof
    (wp_fromPreVoteReq : github_com.hashicorp.raft.examples.hraftnet.rpctransport.fromPreVoteReq.spec (GF := GF) (hG := hG))
    (wp_toPreVoteResp : github_com.hashicorp.raft.examples.hraftnet.rpctransport.toPreVoteResp.spec (GF := GF) (hG := hG))
    (wp_deliver : github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport.deliver.spec (GF := GF) (hG := hG)) :
    github_com.hashicorp.raft.examples.hraftnet.rpctransport.RaftRPC.RequestPreVote.spec (GF := GF) (hG := hG) := by
  intro s γ snapP wa i W C args reply w v c T li lt e
  wp_start as ⟨#Hs, Hargs, Hown, %Hv, Hwr, Hrep⟩
  unfold isRcv
  icases Hs with ⟨%t, #Hs, #Ht⟩
  ihave %Hwch : ⌜∀ m γc, ⊢ (wa i).ch m γc⌝ $$ [Ht]
  · unfold isTrans; iNamed Ht; ipureintro; exact Hwch
  unfold preVoteReqOwn hdrOwn
  icases Hown with ⟨%Hw, ⟨%Hpv, Hid, Had⟩⟩
  wp_auto
  wp_apply wp_fromPreVoteReq $$ [$Hargs $Hid $Had] as %p ⟨Hargs, Hid, Had, %i0, %d0, Hp, Hi, Hd⟩
  ipersist Hp
  obtain ⟨hT, hLI, hLT, ⟨hpv3, hid, had⟩⟩ := Hv
  obtain ⟨hwT, hwLI, hwLT⟩ := Hw
  ipersist Hi
  ipersist Hd
  ihave #Hi' : (i0 ↦*□ c : IProp GF) $$ [Hi]
  · rw [← hid]; iexact Hi
  ihave #Hd' : (d0 ↦*□ c : IProp GF) $$ [Hd]
  · rw [← had]; iexact Hd
  ihave Hs2 : (s ↦□ RaftRPC.mk t : IProp GF) $$ []
  · iexact Hs
  iStructNamed Hs2
  (try (irename : ("_" ∷ True : IProp GF) => Hjunk; iclear Hjunk))
  wp_auto
  wp_apply (wp_deliver t γ snapP wa i W C _ _ false
      (fun γi => github_com.hashicorp.raft.rpcRespOkP github_com.hashicorp.raft.RequestPreVoteResponse.ty
        (github_com.hashicorp.raft.pvRespQ γ (wa i) c T li lt e γi))) $$ [$Ht Hp Hwr]
    as %res %err ⟨%γi, %r, ⟨%Hres, %Herr⟩, HQ⟩
  · iintro %ch %γc Hb
    isplit
    · unfold github_com.hashicorp.raft.rpcP
      ileft
      isplitr
      · ipureintro; rfl
      iright; iright; ileft
      iexists p, _, c, T, li, lt, e, γc
      ihave Hwc := Hwch (.pv c T li lt e) γc
      iframe Hp Hb Hwr Hwc
      isplitr
      · ipureintro; rfl
      unfold github_com.hashicorp.raft.pvReq github_com.hashicorp.raft.hdrOk
      iframe Hi' Hd'
      ipureintro
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [hwT]; exact hT
      · rw [hwLI]; exact hLI
      · rw [hwLT]; exact hLT
      · rw [Hpv]; exact hpv3
    · iintro %Hf
      exact absurd Hf (by decide)
  subst Herr Hres
  unfold github_com.hashicorp.raft.rpcRespOkP github_com.hashicorp.raft.pvRespQ
  icases HQ with ⟨%q, ⟨%Hen, %Hrq⟩, %rp, Hq, Hrv, HA⟩
  -- (#68 H2b) raft never answers a pre-vote with an error
  · rw [Hen, Hrq]
    wp_auto
    iunfold github_com.hashicorp.raft.pvResp at Hrv
    icases Hrv with ⟨Hterm, ⟨%snd, Hh⟩⟩
    iunfold github_com.hashicorp.raft.hdrOk at Hh
    icases Hh with ⟨%Hpv3, #Hid0, #Had0⟩
    wp_apply wp_toPreVoteResp $$ [$Hq $Hid0 $Had0] as %i1 %d1 ⟨Hq, -, -, Hi1, Hd1⟩
    (try wp_auto)
    iapply HΦ
    iexists _, ⟨false, [], ⟨rp.RPCHeader'.ProtocolVersion', snd, snd⟩, rp.Term', rp.Granted'⟩
    iframe Hrep
    unfold preVoteRespOwn hdrOwn pvRespW
    isplitl [Hi1 Hd1]
    · isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
      isplitr
      · ipureintro; rfl
      iframe Hi1 Hd1
    · isplitr [HA]
      · iright
        isplitr
        · ipureintro; rfl
        iframe Hterm
        ipureintro
        exact ⟨snd, Hpv3, rfl, rfl⟩
      · unfold wAnn; iright; iexists γi; iexact HA

end proof

end Perennial
