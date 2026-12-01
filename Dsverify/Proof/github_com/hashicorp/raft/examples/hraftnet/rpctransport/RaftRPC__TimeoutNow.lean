/-
The proof of `rpctransport.RaftRPC.TimeoutNow`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.RaftRPC__TimeoutNow
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.fromHeader
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.toHeader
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


theorem github_com.hashicorp.raft.examples.hraftnet.rpctransport.RaftRPC.TimeoutNow.wp_proof
    (wp_fromHeader : github_com.hashicorp.raft.examples.hraftnet.rpctransport.fromHeader.spec (GF := GF) (hG := hG))
    (wp_toHeader : github_com.hashicorp.raft.examples.hraftnet.rpctransport.toHeader.spec (GF := GF) (hG := hG))
    (wp_deliver : github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport.deliver.spec (GF := GF) (hG := hG)) :
    github_com.hashicorp.raft.examples.hraftnet.rpctransport.RaftRPC.TimeoutNow.spec (GF := GF) (hG := hG) := by
  intro s γ snapP wa i W C args reply w h c
  wp_start as ⟨#Hs, Hargs, Hown, %Hv, Hwr, Hrep⟩
  unfold isRcv
  icases Hs with ⟨%t, #Hs, #Ht⟩
  ihave %Hwch : ⌜∀ m γc, ⊢ (wa i).ch m γc⌝ $$ [Ht]
  · unfold isTrans; iNamed Ht; ipureintro; exact Hwch
  unfold hdrOwn
  icases Hown with ⟨%Hpv, Hid, Had⟩
  unfold tnReqW hdrIs at Hv
  obtain ⟨hpv3, hid, had⟩ := Hv
  wp_auto
  wp_apply wp_fromHeader $$ [$Hid $Had] as %i0 %d0 ⟨Hid, Had, Hi, Hd⟩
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
  (try wp_auto)
  wp_alloc p as Hp
  ipersist Hp
  (try wp_auto)
  wp_apply (wp_deliver t γ snapP wa i W C _ _ false
      (fun γi => github_com.hashicorp.raft.rpcRespOkP github_com.hashicorp.raft.TimeoutNowResponse.ty
        (github_com.hashicorp.raft.tnRespQ (wa i) c γi))) $$ [$Ht Hp Hwr]
    as %res %err ⟨%γi, %r, ⟨%Hres, %Herr⟩, HQ⟩
  · iintro %ch %γc Hb
    isplit
    · unfold github_com.hashicorp.raft.rpcP
      ileft
      isplitr
      · ipureintro; rfl
      iright; iright; iright
      iexists p, _, c, γc
      ihave Hwc := Hwch (.tn c) γc
      iframe Hp Hb Hwr Hwc
      isplitr
      · ipureintro; rfl
      unfold github_com.hashicorp.raft.tnReq github_com.hashicorp.raft.hdrOk
      iframe Hi' Hd'
      ipureintro
      rw [Hpv]; exact hpv3
    · iintro %Hf
      exact absurd Hf (by decide)
  subst Herr Hres
  unfold github_com.hashicorp.raft.rpcRespOkP github_com.hashicorp.raft.tnRespQ
  icases HQ with ⟨%q, ⟨%Hen, %Hrq⟩, %rp, Hq, ⟨%id1, %ad1, #Hid1, #Had1⟩, HA⟩
  rw [Hen, Hrq]
  wp_auto
  wp_apply wp_toHeader $$ [$Hid1 $Had1] as %i1 %d1 ⟨-, -, Hi1, Hd1⟩
  (try wp_auto)
  iapply HΦ
  iexists _, ⟨(zeroValDef : TimeoutResp).Failed', (zeroValDef : TimeoutResp).Err', ⟨rp.RPCHeader'.ProtocolVersion', id1, ad1⟩⟩
  iframe Hrep
  unfold timeoutRespOwn hdrOwn
  isplitl [Hi1 Hd1]
  · isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · ipureintro; rfl
    iframe Hi1 Hd1
  · unfold wAnn; iright; iexists γi; iexact HA

end proof

end Perennial
