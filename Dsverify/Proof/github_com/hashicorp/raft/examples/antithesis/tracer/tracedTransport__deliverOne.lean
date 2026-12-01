/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty): `tracer.tracedTransport.deliverOne`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__deliverOne
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__syncRole
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__flushReply
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.errRefused
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Name
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.appendReq
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evRecv
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Sink__Emit
public import Perennial.Golang.Theory.Chan.Idioms.Bag

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft (StableOp LogOp StableAbs LogAbs isStableStore isLogStore storeN logPtr getLogPost isNotFoundErr Log)
open github_com.hashicorp.raft.proto (RLog)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

set_option goose.wp.extras true

theorem tracedTransport.deliverOne.wp_proof (wp_syncRole : Tracer.syncRole.spec (GF := GF))
    (wp_flushReply : Tracer.flushReply.spec (GF := GF)) (wp_errRefused : errRefused.spec (GF := GF))
    (wp_Name : Name.spec (GF := GF)) (wp_appendReq : appendReq.spec (GF := GF))
    (wp_evRecv : evRecv.spec (GF := GF)) (wp_Emit : Sink.Emit.spec (GF := GF))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    tracedTransport.deliverOne.spec (GF := GF) := by
  intro tt t tc γa inner snapP wa W C ch rpc
  wp_start as ⟨#Htt, #Hsync, #Hrx, Hrpc, Hdl, #Hatt⟩
  ihave #Htt' := Htt
  iunfold isTT at Htt'
  icases Htt' with ⟨-, #Ht, #Hcons, #Htr, #HiT, #Hch⟩
  -- (#68 H2b, helper hc: F1) the wire's error give-back (the kit's transport's premise)
  ihave %Hwbk : ⌜∀ m γc, ⊢ (wa tc.i).back m γc⌝ $$ [HiT]
  · iunfold github_com.hashicorp.raft.examples.hraftnet.rpctransport.isTrans at HiT
    iNamed HiT; ipureintro; exact Hwbk
  ihave #Htr' := Htr
  iunfold isTracer at Htr'
  icases Htr' with ⟨%sk, %ach, %rm, %fm, #Hsk, #Hsink, -, -, -, -, #Hfm, -⟩
  ihave ⟨%fm', %γd, #Hfm', #Hmu, Hgd, Hidle⟩ := dlTok_true t tc $$ Hdl
  ihave %Hfe := typedPointsto_agree_wand _ _ _ _ _ $$ Hfm Hfm'
  subst Hfe
  iunfold rxLaws at Hrx
  icases Hrx with ⟨#Hae, #Hrv, #Hpv, #Htn⟩
  iunfold github_com.hashicorp.raft.isRpcChan at Hch
  icases Hch with ⟨%γch, #Hcb⟩
  iunfold github_com.hashicorp.raft.rpcP at Hrpc
  icases Hrpc with (⟨%Hrd, Hk⟩ | Hk)
  · icases Hk with (Hk | Hk | Hk | Hk)
    · iunfold github_com.hashicorp.raft.aeRpcP at Hk
      icases Hk with ⟨%p, %rq, %snd, %T, %prev, %pt, %ents, %lci, %ss, %γc, %hc, #Hp, #Hrq, Hwreq, Hout, -⟩
      wp_auto
      simp only [hc]
      wp_auto
      wp_apply (chan.wp_make2 (V := github_com.hashicorp.raft.RPCResponse) (W64 1)) as %inC %γi ⟨#HinC, %Hcap, Hown⟩
      · ipureintro; decide
      imod (github_com.hashicorp.raft.respCh_start inC (fun γs _ v => (github_com.hashicorp.raft.rpcRespP github_com.hashicorp.raft.AppendEntriesResponse.ty (github_com.hashicorp.raft.aeRespQ tc.γ (github_com.hashicorp.raft.raftAnn tc.rc.hk tc.i) tc.i snd T prev pt ents lci ss γs) ((github_com.hashicorp.raft.raftAnn tc.rc.hk tc.i).back (.ae snd T prev pt ents lci) γs)) v) (fun _ _ => iprop(False)) γi) $$ HinC [Hown] with ⟨%γs, -, #Hsp, Hprod, Hrcv⟩
      · iright; iexact Hown
      ihave %Hcp := spsc_cap_of inC γi γs _ _ Hcap $$ [HinC Hsp]
      · iframe HinC Hsp
      try wp_auto
      irename «$r0» => Hf
      ihave %Hfn := typedPointsto_not_null _ _ _ $$ Hf
      ipersist Hf
      try wp_auto
      ihave Hstep := syncLaw_open tc $$ Hsync
      wp_apply wp_syncRole t tc γa false iprop(True) $$ [$Htr Hstep]
      · isplitr
        · iapply attDone_false
        iapply syncArg_false
        isplit
        · itrivial
        · iexact Hstep
      try wp_auto
      ihave #Hp' := Hp
      iStructNamed Hp'
      iStructNamed RPCHeader
      ihave #Hrq' := Hrq
      iunfold github_com.hashicorp.raft.aeReq at Hrq'
      icases Hrq' with ⟨-, #Hh, -⟩
      ihave #Hh' := Hh
      iunfold github_com.hashicorp.raft.hdrOk at Hh'
      icases Hh' with ⟨-, #Hid, -⟩
      simp only [hc]
      wp_auto
      wp_apply wp_bytes_to_string $$ Hid as -
      wp_apply wp_Name (snd : GoString)
      try wp_auto
      ihave #Hl := aeReq_logPtrs tc.γ rq snd T prev pt ents lci ss $$ Hrq
      wp_apply wp_appendReq p DFrac.discard rq (prev + 1) ents $$ [$Hp $Hl] as %g ⟨-, #Hg⟩
      try wp_auto
      wp_apply wp_evRecv go!"append" (nameV snd) g (aeReqV rq ents) $$ [$Hg] as %pe Hpe
      wp_apply wp_Emit sk tc.sc pe (evRecvV go!"append" (nameV snd) (aeReqV rq ents))
          iprop(rxSet tc (.ae snd T prev pt ents lci) γs ∗
            aeReplyObl tc wa rq snd T prev pt ents lci ss γs γc) $$ [Hpe Hwreq Hidle] as ⟨-, Hset, HK⟩
      · iframe Hsink Hpe
        iintro %r
        iunfold aeRxLaw at Hae
        iapply Hae $$ %rq %snd %T %prev %pt %ents %lci %ss %r %γs %γc Hidle Hrq Hwreq
      try wp_auto
      wp_apply wp_Lock fm (replyInv t tc γd) as ⟨Hlk, Hinv⟩
      · iexact Hmu
      iunfold replyInv at Hinv
      icases Hinv with ⟨%f0, Hfl0, Hc0⟩
      imod flightCell_set t tc γd f0 $$ [$Hc0 $Hgd] with ⟨Hgd, Hgd', Hcr⟩
      iunfold rxSet at Hset
      imod Hset $$ Hcr Hrcv with ⟨Hrcv, Hcr, Hann, Hchan⟩
      ihave Hcell : flightCell t tc γd «$r0_ptr» $$ [HK Hrcv Hout Hgd' Hcr]
      · iunfold flightCell
        iright
        iexists rpc, inC, rpc.RespChan', γs, γc, (github_com.hashicorp.raft.rpcRespP github_com.hashicorp.raft.AppendEntriesResponse.ty (github_com.hashicorp.raft.aeRespQ tc.γ (github_com.hashicorp.raft.raftAnn tc.rc.hk tc.i) tc.i snd T prev pt ents lci ss γs) ((github_com.hashicorp.raft.raftAnn tc.rc.hk tc.i).back (.ae snd T prev pt ents lci) γs)), (github_com.hashicorp.raft.rpcRespP github_com.hashicorp.raft.AppendEntriesResponse.ty (github_com.hashicorp.raft.aeRespQ tc.γ (wa tc.i) tc.i snd T prev pt ents lci ss γc) ((wa tc.i).back (.ae snd T prev pt ents lci) γc))
        isplitr
        · ipureintro; exact Hfn
        isplitr
        · ipureintro; exact Hcp
        iframe Hf Hsp Hrcv Hout Hgd' Hcr
        iapply aeFlightStep t tc wa rpc p rq snd T prev pt ents lci ss γs γc hc (Hwbk _ _) $$ [HK]
        iframe Hp Hrq HK
        iunfold attS; iexists γa; iexact Hatt
      wp_auto
      wp_apply wp_Unlock fm (replyInv t tc γd) $$ [Hlk Hfl0 Hcell]
      · iframe Hmu Hlk
        inext
        iunfold replyInv
        iexists «$r0_ptr»
        iframe Hfl0 Hcell
      try wp_auto
      wp_apply (wp_bag_send γch ch _ (github_com.hashicorp.raft.rpcP tc.γ (github_com.hashicorp.raft.raftAnn tc.rc.hk tc.i) snapP tc.i)) $$ [$Hcb Hann Hchan Hprod]
      · iunfold github_com.hashicorp.raft.rpcP
        ileft
        isplitr
        · ipureintro; simpa using Hrd
        ileft
        iunfold github_com.hashicorp.raft.aeRpcP
        iexists p, rq, snd, T, prev, pt, ents, lci, ss, γs
        isplitr
        · ipureintro; simp
        iframe Hp Hrq Hann Hchan
        unfold github_com.hashicorp.raft.respCh; iframe Hsp Hprod
      try wp_auto
      ihave Hdl : dlTok t tc false $$ [Hgd]
      · iunfold dlTok
        iexists fm, γd
        iframe Hfm Hmu Hgd
        ileft; ipureintro; rfl
      wp_for
      wp_apply wp_flushReply t tc γa true iprop(True) $$ [$Htr Hdl] as %b ⟨Hdl, -⟩
      · isplitl [Hdl]
        · iright; iexact Hdl
        iapply flushArg_true
      icases Hdl with (%h | Hdl)
      · cases h
      try wp_auto
      wp_if_destruct
      · rcases b with _ | _
        · wp_apply time.wp_Sleep
          wp_for_post
          iframe
        · exact absurd (go.intoVal_inj Hif) (by decide)
      · rcases b with _ | _
        · exact absurd rfl Hif
        · rw [ite_eq_left_of_eq_true _ _ (by simp)]
          try wp_auto
          iapply HΦ
          iexact Hdl
    · icases Hk with ⟨%p, %rq, %c0, %T, %li, %lt, %γc, %hc, #Hp, #Hrq, Hwreq, Hout, -⟩
      wp_auto
      simp only [hc]
      wp_auto
      wp_apply (chan.wp_make2 (V := github_com.hashicorp.raft.RPCResponse) (W64 1)) as %inC %γi ⟨#HinC, %Hcap, Hown⟩
      · ipureintro; decide
      imod (github_com.hashicorp.raft.respCh_start inC (fun γs _ v => (github_com.hashicorp.raft.rpcRespP github_com.hashicorp.raft.RequestVoteResponse.ty (github_com.hashicorp.raft.rvRespQ tc.γ (github_com.hashicorp.raft.raftAnn tc.rc.hk tc.i) tc.i c0 T li lt γs) ((github_com.hashicorp.raft.raftAnn tc.rc.hk tc.i).back (.rv c0 T li lt) γs)) v) (fun _ _ => iprop(False)) γi) $$ HinC [Hown] with ⟨%γs, -, #Hsp, Hprod, Hrcv⟩
      · iright; iexact Hown
      ihave %Hcp := spsc_cap_of inC γi γs _ _ Hcap $$ [HinC Hsp]
      · iframe HinC Hsp
      try wp_auto
      irename «$r0» => Hf
      ihave %Hfn := typedPointsto_not_null _ _ _ $$ Hf
      ipersist Hf
      try wp_auto
      ihave Hstep := syncLaw_open tc $$ Hsync
      wp_apply wp_syncRole t tc γa false iprop(True) $$ [$Htr Hstep]
      · isplitr
        · iapply attDone_false
        iapply syncArg_false
        isplit
        · itrivial
        · iexact Hstep
      try wp_auto
      iunfold rvRxLaw at Hrv
      imod Hrv $$ %rq %c0 %T %li %lt %γs %γc Hidle Hrq Hwreq with ⟨Hset, HK⟩
      simp only [hc]
      wp_auto
      wp_apply wp_Lock fm (replyInv t tc γd) as ⟨Hlk, Hinv⟩
      · iexact Hmu
      iunfold replyInv at Hinv
      icases Hinv with ⟨%f0, Hfl0, Hc0⟩
      imod flightCell_set t tc γd f0 $$ [$Hc0 $Hgd] with ⟨Hgd, Hgd', Hcr⟩
      iunfold rxSet at Hset
      imod Hset $$ Hcr Hrcv with ⟨Hrcv, Hcr, Hann, Hchan⟩
      ihave Hcell : flightCell t tc γd «$r0_ptr» $$ [HK Hrcv Hout Hgd' Hcr]
      · iunfold flightCell
        iright
        iexists rpc, inC, rpc.RespChan', γs, γc, (github_com.hashicorp.raft.rpcRespP github_com.hashicorp.raft.RequestVoteResponse.ty (github_com.hashicorp.raft.rvRespQ tc.γ (github_com.hashicorp.raft.raftAnn tc.rc.hk tc.i) tc.i c0 T li lt γs) ((github_com.hashicorp.raft.raftAnn tc.rc.hk tc.i).back (.rv c0 T li lt) γs)), (github_com.hashicorp.raft.rpcRespP github_com.hashicorp.raft.RequestVoteResponse.ty (github_com.hashicorp.raft.rvRespQ tc.γ (wa tc.i) tc.i c0 T li lt γc) ((wa tc.i).back (.rv c0 T li lt) γc))
        isplitr
        · ipureintro; exact Hfn
        isplitr
        · ipureintro; exact Hcp
        iframe Hf Hsp Hrcv Hout Hgd' Hcr
        iapply rvFlightStep t tc wa rpc p rq c0 T li lt γs γc hc (Hwbk _ _) $$ [HK]
        iframe Hp Hrq HK
      wp_auto
      wp_apply wp_Unlock fm (replyInv t tc γd) $$ [Hlk Hfl0 Hcell]
      · iframe Hmu Hlk
        inext
        iunfold replyInv
        iexists «$r0_ptr»
        iframe Hfl0 Hcell
      try wp_auto
      wp_apply (wp_bag_send γch ch _ (github_com.hashicorp.raft.rpcP tc.γ (github_com.hashicorp.raft.raftAnn tc.rc.hk tc.i) snapP tc.i)) $$ [$Hcb Hann Hchan Hprod]
      · iunfold github_com.hashicorp.raft.rpcP
        ileft
        isplitr
        · ipureintro; simpa using Hrd
        iright; ileft
        iexists p, rq, c0, T, li, lt, γs
        isplitr
        · ipureintro; simp
        iframe Hp Hrq Hann Hchan
        unfold github_com.hashicorp.raft.respCh; iframe Hsp Hprod
      try wp_auto
      ihave Hdl : dlTok t tc false $$ [Hgd]
      · iunfold dlTok
        iexists fm, γd
        iframe Hfm Hmu Hgd
        ileft; ipureintro; rfl
      wp_for
      wp_apply wp_flushReply t tc γa true iprop(True) $$ [$Htr Hdl] as %b ⟨Hdl, -⟩
      · isplitl [Hdl]
        · iright; iexact Hdl
        iapply flushArg_true
      icases Hdl with (%h | Hdl)
      · cases h
      try wp_auto
      wp_if_destruct
      · rcases b with _ | _
        · wp_apply time.wp_Sleep
          wp_for_post
          iframe
        · exact absurd (go.intoVal_inj Hif) (by decide)
      · rcases b with _ | _
        · exact absurd rfl Hif
        · rw [ite_eq_left_of_eq_true _ _ (by simp)]
          try wp_auto
          iapply HΦ
          iexact Hdl
    · icases Hk with ⟨%p, %rq, %c0, %T, %li, %lt, %e, %γc, %hc, #Hp, #Hrq, Hwreq, Hout, -⟩
      wp_auto
      simp only [hc]
      wp_auto
      wp_apply (chan.wp_make2 (V := github_com.hashicorp.raft.RPCResponse) (W64 1)) as %inC %γi ⟨#HinC, %Hcap, Hown⟩
      · ipureintro; decide
      imod (github_com.hashicorp.raft.respCh_start inC (fun γs _ v => (github_com.hashicorp.raft.rpcRespOkP github_com.hashicorp.raft.RequestPreVoteResponse.ty (github_com.hashicorp.raft.pvRespQ tc.γ (github_com.hashicorp.raft.raftAnn tc.rc.hk tc.i) c0 T li lt e γs)) v) (fun _ _ => iprop(False)) γi) $$ HinC [Hown] with ⟨%γs, -, #Hsp, Hprod, Hrcv⟩
      · iright; iexact Hown
      ihave %Hcp := spsc_cap_of inC γi γs _ _ Hcap $$ [HinC Hsp]
      · iframe HinC Hsp
      try wp_auto
      irename «$r0» => Hf
      ihave %Hfn := typedPointsto_not_null _ _ _ $$ Hf
      ipersist Hf
      try wp_auto
      ihave Hstep := syncLaw_open tc $$ Hsync
      wp_apply wp_syncRole t tc γa false iprop(True) $$ [$Htr Hstep]
      · isplitr
        · iapply attDone_false
        iapply syncArg_false
        isplit
        · itrivial
        · iexact Hstep
      try wp_auto
      iunfold pvRxLaw at Hpv
      imod Hpv $$ %rq %c0 %T %li %lt %e %γs %γc Hidle Hrq Hwreq with ⟨Hset, HK⟩
      simp only [hc]
      wp_auto
      wp_apply wp_Lock fm (replyInv t tc γd) as ⟨Hlk, Hinv⟩
      · iexact Hmu
      iunfold replyInv at Hinv
      icases Hinv with ⟨%f0, Hfl0, Hc0⟩
      imod flightCell_set t tc γd f0 $$ [$Hc0 $Hgd] with ⟨Hgd, Hgd', Hcr⟩
      iunfold rxSet at Hset
      imod Hset $$ Hcr Hrcv with ⟨Hrcv, Hcr, Hann, Hchan⟩
      ihave Hcell : flightCell t tc γd «$r0_ptr» $$ [HK Hrcv Hout Hgd' Hcr]
      · iunfold flightCell
        iright
        iexists rpc, inC, rpc.RespChan', γs, γc, (github_com.hashicorp.raft.rpcRespOkP github_com.hashicorp.raft.RequestPreVoteResponse.ty (github_com.hashicorp.raft.pvRespQ tc.γ (github_com.hashicorp.raft.raftAnn tc.rc.hk tc.i) c0 T li lt e γs)), (github_com.hashicorp.raft.rpcRespOkP github_com.hashicorp.raft.RequestPreVoteResponse.ty (github_com.hashicorp.raft.pvRespQ tc.γ (wa tc.i) c0 T li lt e γc))
        isplitr
        · ipureintro; exact Hfn
        isplitr
        · ipureintro; exact Hcp
        iframe Hf Hsp Hrcv Hout Hgd' Hcr
        iapply pvFlightStep t tc wa rpc p rq c0 T li lt e γs γc hc $$ [HK]
        iframe Hp Hrq HK
      wp_auto
      wp_apply wp_Unlock fm (replyInv t tc γd) $$ [Hlk Hfl0 Hcell]
      · iframe Hmu Hlk
        inext
        iunfold replyInv
        iexists «$r0_ptr»
        iframe Hfl0 Hcell
      try wp_auto
      wp_apply (wp_bag_send γch ch _ (github_com.hashicorp.raft.rpcP tc.γ (github_com.hashicorp.raft.raftAnn tc.rc.hk tc.i) snapP tc.i)) $$ [$Hcb Hann Hchan Hprod]
      · iunfold github_com.hashicorp.raft.rpcP
        ileft
        isplitr
        · ipureintro; simpa using Hrd
        iright; iright; ileft
        iexists p, rq, c0, T, li, lt, e, γs
        isplitr
        · ipureintro; simp
        iframe Hp Hrq Hann Hchan
        unfold github_com.hashicorp.raft.respCh; iframe Hsp Hprod
      try wp_auto
      ihave Hdl : dlTok t tc false $$ [Hgd]
      · iunfold dlTok
        iexists fm, γd
        iframe Hfm Hmu Hgd
        ileft; ipureintro; rfl
      wp_for
      wp_apply wp_flushReply t tc γa true iprop(True) $$ [$Htr Hdl] as %b ⟨Hdl, -⟩
      · isplitl [Hdl]
        · iright; iexact Hdl
        iapply flushArg_true
      icases Hdl with (%h | Hdl)
      · cases h
      try wp_auto
      wp_if_destruct
      · rcases b with _ | _
        · wp_apply time.wp_Sleep
          wp_for_post
          iframe
        · exact absurd (go.intoVal_inj Hif) (by decide)
      · rcases b with _ | _
        · exact absurd rfl Hif
        · rw [ite_eq_left_of_eq_true _ _ (by simp)]
          try wp_auto
          iapply HΦ
          iexact Hdl
    · icases Hk with ⟨%p, %rq, %c0, %γc, %hc, #Hp, #Hrq, Hwreq, Hout, -⟩
      wp_auto
      simp only [hc]
      wp_auto
      wp_apply (chan.wp_make2 (V := github_com.hashicorp.raft.RPCResponse) (W64 1)) as %inC %γi ⟨#HinC, %Hcap, Hown⟩
      · ipureintro; decide
      imod (github_com.hashicorp.raft.respCh_start inC (fun γs _ v => (github_com.hashicorp.raft.rpcRespOkP github_com.hashicorp.raft.TimeoutNowResponse.ty (github_com.hashicorp.raft.tnRespQ (github_com.hashicorp.raft.raftAnn tc.rc.hk tc.i) c0 γs)) v) (fun _ _ => iprop(False)) γi) $$ HinC [Hown] with ⟨%γs, -, #Hsp, Hprod, Hrcv⟩
      · iright; iexact Hown
      ihave %Hcp := spsc_cap_of inC γi γs _ _ Hcap $$ [HinC Hsp]
      · iframe HinC Hsp
      try wp_auto
      irename «$r0» => Hf
      ihave %Hfn := typedPointsto_not_null _ _ _ $$ Hf
      ipersist Hf
      try wp_auto
      ihave Hstep := syncLaw_open tc $$ Hsync
      wp_apply wp_syncRole t tc γa false iprop(True) $$ [$Htr Hstep]
      · isplitr
        · iapply attDone_false
        iapply syncArg_false
        isplit
        · itrivial
        · iexact Hstep
      try wp_auto
      ihave #Hp' := Hp
      iStructNamed Hp'
      iStructNamed RPCHeader
      ihave #Hrq' := Hrq
      iunfold github_com.hashicorp.raft.tnReq at Hrq'
      ihave #Hh' := Hrq'
      iunfold github_com.hashicorp.raft.hdrOk at Hh'
      icases Hh' with ⟨-, #Hid, -⟩
      simp only [hc]
      wp_auto
      wp_apply wp_bytes_to_string $$ Hid as -
      wp_apply wp_Name (c0 : GoString)
      try wp_auto
      ihave #Hz := reqRO_zero (GF := GF)
      wp_apply wp_evRecv go!"timeoutnow" (nameV c0) (Perennial.zero_val G.Req) ({} : Req) $$ [$Hz] as %pe Hpe
      wp_apply wp_Emit sk tc.sc pe (evRecvV go!"timeoutnow" (nameV c0) {})
          iprop(rxSet tc (.tn c0) γs ∗
            tnReplyObl tc wa c0 γs γc)
          $$ [Hpe Hwreq Hidle] as ⟨-, Hset, HK⟩
      · iframe Hsink Hpe
        iintro %r
        iunfold tnRxLaw at Htn
        iapply Htn $$ %rq %c0 %r %γs %γc Hidle Hrq Hwreq
      try wp_auto
      wp_apply wp_Lock fm (replyInv t tc γd) as ⟨Hlk, Hinv⟩
      · iexact Hmu
      iunfold replyInv at Hinv
      icases Hinv with ⟨%f0, Hfl0, Hc0⟩
      imod flightCell_set t tc γd f0 $$ [$Hc0 $Hgd] with ⟨Hgd, Hgd', Hcr⟩
      iunfold rxSet at Hset
      imod Hset $$ Hcr Hrcv with ⟨Hrcv, Hcr, Hann, Hchan⟩
      ihave Hcell : flightCell t tc γd «$r0_ptr» $$ [HK Hrcv Hout Hgd' Hcr]
      · iunfold flightCell
        iright
        iexists rpc, inC, rpc.RespChan', γs, γc, (github_com.hashicorp.raft.rpcRespOkP github_com.hashicorp.raft.TimeoutNowResponse.ty (github_com.hashicorp.raft.tnRespQ (github_com.hashicorp.raft.raftAnn tc.rc.hk tc.i) c0 γs)), (github_com.hashicorp.raft.rpcRespOkP github_com.hashicorp.raft.TimeoutNowResponse.ty (github_com.hashicorp.raft.tnRespQ (wa tc.i) c0 γc))
        isplitr
        · ipureintro; exact Hfn
        isplitr
        · ipureintro; exact Hcp
        iframe Hf Hsp Hrcv Hout Hgd' Hcr
        iapply tnFlightStep t tc wa rpc p rq c0 γs γc hc $$ [HK]
        iframe Hp Hrq HK
      wp_auto
      wp_apply wp_Unlock fm (replyInv t tc γd) $$ [Hlk Hfl0 Hcell]
      · iframe Hmu Hlk
        inext
        iunfold replyInv
        iexists «$r0_ptr»
        iframe Hfl0 Hcell
      try wp_auto
      wp_apply (wp_bag_send γch ch _ (github_com.hashicorp.raft.rpcP tc.γ (github_com.hashicorp.raft.raftAnn tc.rc.hk tc.i) snapP tc.i)) $$ [$Hcb Hann Hchan Hprod]
      · iunfold github_com.hashicorp.raft.rpcP
        ileft
        isplitr
        · ipureintro; simpa using Hrd
        iright; iright; iright
        iexists p, rq, c0, γs
        isplitr
        · ipureintro; simp
        iframe Hp Hrq Hann Hchan
        unfold github_com.hashicorp.raft.respCh; iframe Hsp Hprod
      try wp_auto
      ihave Hdl : dlTok t tc false $$ [Hgd]
      · iunfold dlTok
        iexists fm, γd
        iframe Hfm Hmu Hgd
        ileft; ipureintro; rfl
      wp_for
      wp_apply wp_flushReply t tc γa true iprop(True) $$ [$Htr Hdl] as %b ⟨Hdl, -⟩
      · isplitl [Hdl]
        · iright; iexact Hdl
        iapply flushArg_true
      icases Hdl with (%h | Hdl)
      · cases h
      try wp_auto
      wp_if_destruct
      · rcases b with _ | _
        · wp_apply time.wp_Sleep
          wp_for_post
          iframe
        · exact absurd (go.intoVal_inj Hif) (by decide)
      · rcases b with _ | _
        · exact absurd rfl Hif
        · rw [ite_eq_left_of_eq_true _ _ (by simp)]
          try wp_auto
          iapply HΦ
          iexact Hdl

  · -- an install: refused at once
    iunfold github_com.hashicorp.raft.isRpcP at Hk
    icases Hk with ⟨%p, %rq, %snd, %T, %s, %st, %b, %rd, %γc, %hc, #Hp, -, -, -, Hout, -⟩
    obtain ⟨hc, -⟩ := hc
    wp_auto
    simp only [hc]
    wp_auto
    wp_apply wp_errRefused as %err #Herr
    ihave #Hok := github_com.hashicorp.raft.examples.hraftnet.rpctransport.errStr_errOk err $$ Herr
    ihave %Hne := github_com.hashicorp.raft.errOk_ne_nil _ $$ Hok
    try wp_auto
    iunfold github_com.hashicorp.raft.respCh at Hout
    icases Hout with ⟨#Hosp, Hopr⟩
    wp_apply (wp_spsc_send γc _ (fun _ v => github_com.hashicorp.raft.rpcRespAnyP github_com.hashicorp.raft.InstallSnapshotResponse.ty
        (github_com.hashicorp.raft.isRespQ tc.γ (wa tc.i) snd T s st γc) ((wa tc.i).back (.is snd T s st) γc) v) (fun _ => iprop(False)) [] _) $$ [$Hosp $Hopr] as -
    · iunfold github_com.hashicorp.raft.rpcRespAnyP
      ileft
      isplitr
      · ipureintro; simpa using Hne
      iapply (Hwbk (.is snd T s st) γc)
    try wp_auto
    iapply HΦ
    iunfold dlTok
    iexists fm, γd
    iframe Hfm Hmu Hgd
    iright; iexact Hidle

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
