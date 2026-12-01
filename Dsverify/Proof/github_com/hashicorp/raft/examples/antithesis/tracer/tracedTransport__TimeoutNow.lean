/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.tracedTransport.TimeoutNow`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__TimeoutNow
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__beforeSend
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Name
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evSend
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evFail
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evReturn
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Sink__Emit
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport__TimeoutNow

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

theorem tracedTransport.TimeoutNow.wp_proof (wp_beforeSend : Tracer.beforeSend.spec (GF := GF))
    (wp_Name : Name.spec (GF := GF))
    (wp_evSend : evSend.spec (GF := GF)) (wp_evFail : evFail.spec (GF := GF))
    (wp_evReturn : evReturn.spec (GF := GF)) (wp_Emit : Sink.Emit.spec (GF := GF))
    (wp_inner : github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport.TimeoutNow.spec (GF := GF) (hG := hG)) :
    tracedTransport.TimeoutNow.spec (GF := GF) := by
  intro tt t tc γa inner snapP wa W C ch j args resp rq rp0 dq c
  wp_start as ⟨#Htt, #Hl, #Hvj, Hargs, #Hrq, %Hown, #Hled, Hresp⟩
  iunfold isTT at Htt
  icases Htt with ⟨#Hin, #Ht, #Hc, #Htr, #Htrans, #Hrpc⟩
  ihave #Hrpk : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rpctransport $$ []
  · iPkgInit
  ihave #Htr' := Htr
  iunfold isTracer at Htr'
  icases Htr' with ⟨%sk, %ch', %rm, %fm, #Hsk, #Hsink, -, -, -, -, -, -⟩
  iunfold txLaws at Hl
  icases Hl with ⟨#Hsync, -, -, -, #Hlaw⟩
  iunfold tnLaw at Hlaw
  icases Hlaw with ⟨#Hsend, #Hret, #Hfail⟩
  wp_auto
  ihave Hstep := syncLaw_open tc $$ Hsync
  wp_apply wp_beforeSend t tc γa iprop(True) $$ [$Htr $Hstep] as ⟨-, -⟩
  try wp_auto
  wp_apply wp_Name (j : GoString)
  try wp_auto
  ihave #Hz := reqRO_zero (GF := GF)
  wp_apply wp_evSend go!"timeoutnow" (nameV j) (Perennial.zero_val G.Req) ({} : Req) $$ [$Hz] as %p Hp
  wp_apply wp_Emit sk tc.sc p (evSendV go!"timeoutnow" (nameV j) {})
      ((wa j).req (.tn c)) $$ [Hp] as ⟨-, Hwreq⟩
  · iframe Hsink Hp
    iintro %r
    iapply Hsend $$ %j %rq %c %r Hvj Hrq %Hown Hled
  try wp_auto
  wp_apply wp_inner inner tc.γ snapP wa tc.i W C (j : GoString) j args resp rq rp0 dq c
    $$ [$Hrpk $Htrans $Hargs $Hrq $Hresp $Hwreq] as %err ⟨Hargs, Hr⟩
  try wp_auto
  icases Hr with (⟨%He, %rp, Hresp, -, Hwr⟩ | ⟨#He, Hresp⟩)
  · subst He
    try wp_auto
    wp_apply wp_evReturn go!"timeoutnow" (nameV j) (Perennial.zero_val G.Req) (Perennial.zero_val G.Resp) ({} : Req) ({} : Resp) $$ [$Hz] as %p2 Hp2
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    ihave Hstep := Hret $$ %j %c Hvj Hwr
    wp_apply wp_Emit sk tc.sc p2 (evReturnV go!"timeoutnow" (nameV j) {} {}) iprop(True) $$ [Hp2 Hstep] as ⟨-, -⟩
    · iframe Hsink Hp2
      iintro %r
      iapply emitStep_true
      iapply Hstep
    try wp_auto
    iapply HΦ
    iframe Hargs
    ileft
    isplitr
    · ipureintro; rfl
    iexists rp
    iframe Hresp
  · ihave #He' := He
    iunfold errStr at He'
    icases He' with ⟨%x, %msg, %Hex, -⟩
    subst Hex
    try wp_auto
    wp_apply wp_evFail go!"timeoutnow" (nameV j) (Perennial.zero_val G.Req) ({} : Req) $$ [$Hz] as %p2 Hp2
    wp_apply wp_Emit sk tc.sc p2 (evFailV go!"timeoutnow" (nameV j) {}) iprop(True) $$ [Hp2] as ⟨-, -⟩
    · iframe Hsink Hp2
      iintro %r
      iapply emitStep_true
      iapply Hfail $$ %j %r Hvj
    try wp_auto
    iapply HΦ
    iframe Hargs
    iright
    iframe He Hresp

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
