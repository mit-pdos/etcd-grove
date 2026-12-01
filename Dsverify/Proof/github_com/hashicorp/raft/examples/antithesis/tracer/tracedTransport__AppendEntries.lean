/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.tracedTransport.AppendEntries`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__AppendEntries
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__beforeSend
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.isHeartbeat
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Name
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.appendReq
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.appendResp
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evSend
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evFail
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evReturn
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Sink__Emit
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport__AppendEntries
public import Perennial.Golang.Theory.IfJoin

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

theorem tracedTransport.AppendEntries.wp_proof (wp_beforeSend : Tracer.beforeSend.spec (GF := GF))
    (wp_isHeartbeat : isHeartbeat.spec (GF := GF)) (wp_Name : Name.spec (GF := GF))
    (wp_appendReq : appendReq.spec (GF := GF)) (wp_appendResp : appendResp.spec (GF := GF))
    (wp_evSend : evSend.spec (GF := GF)) (wp_evFail : evFail.spec (GF := GF))
    (wp_evReturn : evReturn.spec (GF := GF)) (wp_Emit : Sink.Emit.spec (GF := GF))
    (wp_AE : github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport.AppendEntries.spec (GF := GF) (hG := hG)) :
    tracedTransport.AppendEntries.spec (GF := GF) := by
  intro tt t tc γa inner snapP wa W C ch j args resp rq rp0 dq snd T prev pt ents lci ss
  wp_start as ⟨#Htt, #Hl, #Hvj, Hargs, #Hrq, #Hpv, #Hown, Hresp⟩
  iunfold isTT at Htt
  icases Htt with ⟨#Hin, #Ht, #Hc, #Htr, #Htrans, #Hrpc⟩
  ihave #Hrpk : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rpctransport $$ []
  · iPkgInit
  ihave #Htr' := Htr
  iunfold isTracer at Htr'
  icases Htr' with ⟨%sk, %ch', %rm, %fm, #Hsk, #Hsink, -, -, -, -, -, -⟩
  iunfold txLaws at Hl
  icases Hl with ⟨#Hsync, #Hae, -, -, -⟩
  iunfold aeLaw at Hae
  icases Hae with ⟨#Hsend, #Hret, #Hfail⟩
  ihave #Hlp := aeReq_logPtrs tc.γ rq snd T prev pt ents lci ss $$ Hrq
  wp_auto
  ihave Hstep := syncLaw_open tc $$ Hsync
  wp_apply wp_beforeSend t tc γa iprop(True) $$ [$Htr $Hstep] as ⟨-, -⟩
  wp_apply wp_isHeartbeat args dq rq $$ [$Hargs] as %b ⟨Hargs, %Hb⟩
  try wp_auto
  wp_if_join (fun x => iprop(⌜x = executeVal⌝ ∗ kind_ptr ↦ aeKindV rq)) with [kind]
  · try wp_auto
    isplitr
    · ipureintro; first | rfl | trivial
    have h : aeKindV rq = go!"append" := by simp [aeKindV, ← Hb]
    rw [h]; iexact kind
  · try wp_auto
    isplitr
    · ipureintro; first | rfl | trivial
    have h : aeKindV rq = go!"heartbeat" := by simp [aeKindV, ← Hb]
    rw [h]; iexact kind
  iintro %x ⟨%Hx, kind⟩
  subst Hx
  try wp_auto
  wp_apply wp_Name (j : GoString)
  try wp_auto
  wp_apply wp_appendReq args dq rq (prev + 1) ents $$ [$Hargs $Hlp] as %g ⟨Hargs, #Hg⟩
  try wp_auto
  wp_apply wp_evSend (aeKindV rq) (nameV j) g (aeReqV rq ents) $$ [$Hg] as %p Hp
  wp_apply wp_Emit sk tc.sc p (evSendV (aeKindV rq) (nameV j) (aeReqV rq ents))
      ((wa j).req (.ae snd T prev pt ents lci)) $$ [Hp] as ⟨-, Hwreq⟩
  · iframe Hsink Hp
    iintro %r
    iapply Hsend $$ %j %rq %snd %T %prev %pt %ents %lci %ss %r Hvj Hrq Hpv Hown
  try wp_auto
  wp_apply wp_AE inner tc.γ snapP wa tc.i W C (j : GoString) j args resp rq rp0 dq snd T prev pt ents lci ss
    $$ [$Hrpk $Htrans $Hargs $Hrq $Hresp $Hwreq] as %err ⟨Hargs, Hr⟩
  try wp_auto
  icases Hr with (⟨%He, %rp, Hresp, #Hae, Hwr, #Hfw⟩ | ⟨#He, Hresp⟩)
  · subst He
    try wp_auto
    wp_apply wp_appendResp resp (DFrac.own 1) rp $$ [$Hresp] as %gr ⟨Hresp, %Hgr⟩
    wp_apply wp_evReturn (aeKindV rq) (nameV j) g gr (aeReqV rq ents) (aeRespV rp) $$ [$Hg] as %p2 Hp2
    · ipureintro; exact Hgr
    ihave Hstep := Hret $$ %j %rq %snd %T %prev %pt %ents %lci %ss %rp Hvj Hrq Hown Hae Hwr Hfw
    wp_apply wp_Emit sk tc.sc p2 (evReturnV (aeKindV rq) (nameV j) (aeReqV rq ents) (aeRespV rp))
        (iprop(respAnn tc.rc.hk j (.ae snd T prev pt ents lci) rp.Success' (uint.nat rp.Term') ∗
          github_com.hashicorp.raft.aeFail tc.γ tc.rc.hk.noSnap rp j T prev (isHb prev ents lci))) $$ [Hp2 Hstep]
        as ⟨-, #Hann, #Hfl⟩
    · iframe Hsink Hp2
      iexact Hstep
    try wp_auto
    iapply HΦ
    iframe Hargs
    ileft
    isplitr
    · ipureintro; rfl
    iexists rp
    iframe Hresp Hae Hann Hfl
  · ihave #He' := He
    iunfold errStr at He'
    icases He' with ⟨%x, %msg, %Hex, -⟩
    subst Hex
    try wp_auto
    · try wp_auto
      wp_apply wp_evFail (aeKindV rq) (nameV j) g (aeReqV rq ents) $$ [$Hg] as %p2 Hp2
      wp_apply wp_Emit sk tc.sc p2 (evFailV (aeKindV rq) (nameV j) (aeReqV rq ents)) iprop(True) $$ [Hp2] as ⟨-, -⟩
      · iframe Hsink Hp2
        iintro %r
        iapply emitStep_true
        iapply Hfail $$ %j %rq %snd %T %prev %pt %ents %lci %ss %r Hvj Hrq
      try wp_auto
      iapply HΦ
      iframe Hargs
      iright
      iframe He Hresp

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
