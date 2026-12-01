/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.tracedTransport.RequestPreVote`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__RequestPreVote
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__beforeSend
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Name
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.preVoteReq
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.voteResp
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evSend
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evFail
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evReturn
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Sink__Emit
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport__RequestPreVote

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft (aeReq aeResp rvReq rvResp pvReq pvResp tnReq respAnn ChanAnn isHb errNotIn unexpCmd)
open github_com.hashicorp.raft.examples.hraftnet.rpctransport (errStr)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions] [hRB : ReceiptBoundLe GF (2 ^ 62)]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

set_option goose.wp.extras true

theorem tracedTransport.RequestPreVote.wp_proof (wp_beforeSend : Tracer.beforeSend.spec (GF := GF))
    (wp_Name : Name.spec (GF := GF)) (wp_preVoteReq : preVoteReq.spec (GF := GF)) (wp_voteResp : voteResp.spec (GF := GF))
    (wp_evSend : evSend.spec (GF := GF)) (wp_evFail : evFail.spec (GF := GF))
    (wp_evReturn : evReturn.spec (GF := GF)) (wp_Emit : Sink.Emit.spec (GF := GF))
    (wp_inner : github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport.RequestPreVote.spec (GF := GF) (hG := hG)) :
    tracedTransport.RequestPreVote.spec (GF := GF) := by
  intro tt t tc γa inner snapP wa W C ch j args resp rq rp0 dq c T li lt e
  wp_start as ⟨#Htt, #Hl, #Hvj, Hargs, #Hrq, %Hown, %Hcj, #Hvc, #Hprd, Hresp⟩
  iunfold isTT at Htt
  icases Htt with ⟨#Hin, #Ht, #Hc, #Htr, #Htrans, #Hrpc⟩
  ihave #Hrpk : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rpctransport $$ []
  · iPkgInit
  ihave #Htr' := Htr
  iunfold isTracer at Htr'
  icases Htr' with ⟨%sk, %ch', %rm, %fm, #Hsk, #Hsink, -, -, -, -, -, -⟩
  iunfold txLaws at Hl
  icases Hl with ⟨-, -, -, #Hlaw, -⟩
  iunfold pvLaw at Hlaw
  icases Hlaw with ⟨%PQ, #Hpsy, #Hsend, #Hret, #Hfail⟩
  wp_auto
  -- (#68 H2b, helper hu: §12.6.2 S1) the sync for the request's epoch: `PQ e`
  ihave Hstep := Hpsy $$ %e %T %li %lt []
  · rw [← Hcj.1]; iexact Hprd
  wp_apply wp_beforeSend t tc γa (PQ e) $$ [$Htr $Hstep] as ⟨-, HQ⟩
  try wp_auto
  wp_apply wp_Name (j : GoString)
  try wp_auto
  wp_apply wp_preVoteReq args dq rq $$ [$Hargs] as %g ⟨Hargs, #Hg⟩
  try wp_auto
  wp_apply wp_evSend go!"prevote" (nameV j) g (pvReqV rq) $$ [$Hg] as %p Hp
  wp_apply wp_Emit sk tc.sc p (evSendV go!"prevote" (nameV j) (pvReqV rq))
      ((wa j).req (.pv c T li lt e)) $$ [Hp HQ] as ⟨-, Hwreq⟩
  · iframe Hsink Hp
    iintro %r
    iapply Hsend $$ %j %rq %c %T %li %lt %e %r Hvj Hrq %Hown %Hcj Hvc Hprd HQ
  try wp_auto
  wp_apply wp_inner inner tc.γ snapP wa tc.i W C (j : GoString) j args resp rq rp0 dq c T li lt e
    $$ [$Hrpk $Htrans $Hargs $Hrq $Hresp $Hwreq] as %err ⟨Hargs, Hr⟩
  try wp_auto
  icases Hr with (⟨%He, %rp, Hresp, #Hae, Hwr⟩ | ⟨#He, #Hni, Hresp⟩)
  · subst He
    try wp_auto
    wp_apply wp_voteResp rp.Term' rp.Granted' as %gr %Hgr
    wp_apply wp_evReturn go!"prevote" (nameV j) g gr (pvReqV rq) (voteRespV rp.Term' rp.Granted') $$ [$Hg] as %p2 Hp2
    · ipureintro; exact Hgr
    ihave Hstep := Hret $$ %j %rq %c %T %li %lt %e %rp Hvj Hrq Hae Hwr
    wp_apply wp_Emit sk tc.sc p2 (evReturnV go!"prevote" (nameV j) (pvReqV rq) (voteRespV rp.Term' rp.Granted'))
        (respAnn tc.rc.hk j (.pv c T li lt e) rp.Granted' (uint.nat rp.Term')) $$ [Hp2 Hstep] as ⟨-, #Hann⟩
    · iframe Hsink Hp2
      iexact Hstep
    try wp_auto
    iapply HΦ
    iframe Hargs
    ileft
    isplitr
    · ipureintro; rfl
    iexists rp
    iframe Hresp Hae Hann
  · ihave #He' := He
    iunfold errStr at He'
    icases He' with ⟨%x, %msg, %Hex, -⟩
    subst Hex
    try wp_auto
    wp_apply wp_evFail go!"prevote" (nameV j) g (pvReqV rq) $$ [$Hg] as %p2 Hp2
    wp_apply wp_Emit sk tc.sc p2 (evFailV go!"prevote" (nameV j) (pvReqV rq)) iprop(True) $$ [Hp2] as ⟨-, -⟩
    · iframe Hsink Hp2
      iintro %r
      iapply emitStep_true
      iapply Hfail $$ %j %rq %r Hvj
    try wp_auto
    iapply HΦ
    iframe Hargs
    iright
    iframe He Hni Hresp

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
