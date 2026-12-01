/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.tracedTransport.RequestVote`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__RequestVote
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__beforeSend
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Name
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.voteReq
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.voteResp
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evSend
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evFail
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evReturn
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Sink__Emit
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport__RequestVote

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

theorem tracedTransport.RequestVote.wp_proof (wp_beforeSend : Tracer.beforeSend.spec (GF := GF))
    (wp_Name : Name.spec (GF := GF)) (wp_voteReq : voteReq.spec (GF := GF)) (wp_voteResp : voteResp.spec (GF := GF))
    (wp_evSend : evSend.spec (GF := GF)) (wp_evFail : evFail.spec (GF := GF))
    (wp_evReturn : evReturn.spec (GF := GF)) (wp_Emit : Sink.Emit.spec (GF := GF))
    (wp_inner : github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport.RequestVote.spec (GF := GF) (hG := hG)) :
    tracedTransport.RequestVote.spec (GF := GF) := by
  intro tt t tc γa inner snapP wa W C ch j args resp rq rp0 dq c T li lt
  wp_start as ⟨#Htt, #Hl, #Hvj, Hargs, #Hrq, %Hown, #Hpt, #Hpv, Hresp⟩
  iunfold isTT at Htt
  icases Htt with ⟨#Hin, #Ht, #Hc, #Htr, #Htrans, #Hrpc⟩
  ihave #Hrpk : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rpctransport $$ []
  · iPkgInit
  ihave #Htr' := Htr
  iunfold isTracer at Htr'
  icases Htr' with ⟨%sk, %ch', %rm, %fm, #Hsk, #Hsink, -, -, -, -, -, -⟩
  iunfold txLaws at Hl
  icases Hl with ⟨#Hsync, -, #Hlaw, -, -⟩
  iunfold rvLaw at Hlaw
  icases Hlaw with ⟨#Hsend, #Hret, #Hfail⟩
  wp_auto
  ihave Hstep := syncLaw_open tc $$ Hsync
  wp_apply wp_beforeSend t tc γa iprop(True) $$ [$Htr $Hstep] as ⟨-, -⟩
  try wp_auto
  wp_apply wp_Name (j : GoString)
  try wp_auto
  wp_apply wp_voteReq args dq rq $$ [$Hargs] as %g ⟨Hargs, #Hg⟩
  try wp_auto
  wp_apply wp_evSend go!"vote" (nameV j) g (rvReqV rq) $$ [$Hg] as %p Hp
  wp_apply wp_Emit sk tc.sc p (evSendV go!"vote" (nameV j) (rvReqV rq))
      ((wa j).req (.rv c T li lt)) $$ [Hp] as ⟨-, Hwreq⟩
  · iframe Hsink Hp
    iintro %r
    iapply Hsend $$ %j %rq %c %T %li %lt %r Hvj Hrq %Hown Hpt Hpv
  try wp_auto
  wp_apply wp_inner inner tc.γ snapP wa tc.i W C (j : GoString) j args resp rq rp0 dq c T li lt
    $$ [$Hrpk $Htrans $Hargs $Hrq $Hresp $Hwreq] as %err ⟨Hargs, Hr⟩
  try wp_auto
  icases Hr with (⟨%He, %rp, Hresp, #Hae, Hwr⟩ | ⟨#He, Hresp⟩)
  · subst He
    try wp_auto
    wp_apply wp_voteResp rp.Term' rp.Granted' as %gr %Hgr
    wp_apply wp_evReturn go!"vote" (nameV j) g gr (rvReqV rq) (voteRespV rp.Term' rp.Granted') $$ [$Hg] as %p2 Hp2
    · ipureintro; exact Hgr
    ihave Hstep := Hret $$ %j %rq %c %T %li %lt %rp Hvj Hrq %Hown Hae Hwr
    wp_apply wp_Emit sk tc.sc p2 (evReturnV go!"vote" (nameV j) (rvReqV rq) (voteRespV rp.Term' rp.Granted'))
        (respAnn tc.rc.hk j (.rv c T li lt) rp.Granted' (uint.nat rp.Term')) $$ [Hp2 Hstep] as ⟨-, #Hann⟩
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
    wp_apply wp_evFail go!"vote" (nameV j) g (rvReqV rq) $$ [$Hg] as %p2 Hp2
    wp_apply wp_Emit sk tc.sc p2 (evFailV go!"vote" (nameV j) (rvReqV rq)) iprop(True) $$ [Hp2] as ⟨-, -⟩
    · iframe Hsink Hp2
      iintro %r
      iapply emitStep_true
      iapply Hfail $$ %j %rq %r Hvj
    try wp_auto
    iapply HΦ
    iframe Hargs
    iright
    iframe He Hresp

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
