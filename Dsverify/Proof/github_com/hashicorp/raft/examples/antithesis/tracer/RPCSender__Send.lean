/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.RPCSender.Send`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.RPCSender__Send
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Conn__Call
public import Perennial.Proof.time.Link

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft.examples.antithesis (ReportV encReport reportOwn)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions] [bvi : go.BasicIntoValInj]
variable [asem : github_com.hashicorp.raft.examples.antithesis.Assumptions]

set_option goose.wp.extras true

open github_com.hashicorp.raft.examples.antithesis (ackOk collSvc encAck AckV enc_Report dec_Ack antCodec reportOwn_wire)
open github_com.hashicorp.raft.examples.hraftnet.rpctransport (ptrI answers)

include asem in
theorem RPCSender.Send.wp_proof
    (wp_Call : hraftnet.rpctransport.Conn.Call.spec (GF := GF) (hG := hG)) :
    RPCSender.Send.spec (GF := GF) := by
  intro s P p w va
  wp_start as ⟨#Hs, #Hp, #Hown, #Hsent, %Hfit⟩
  iunfold isRPCSender at Hs
  icases Hs with ⟨%c, %W, %a, %to, %re, #Hc, #Hto, #Hre, #Hconn, %Hss, #Hcod⟩
  ihave #Hpkr : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.hashicorp.raft.examples.hraftnet.rpctransport $$ []
  · iPkgInit
  ihave %Hwire := reportOwn_wire _ _ _ $$ Hown
  have hsm : net.rpc.splitSM go!"Collector.Report" = some (go!"Collector", go!"Report") := by decide
  (try wp_auto)
  wp_for
  (try wp_auto)
  wp_apply (wp_Call c W a go!"Collector.Report" go!"Collector" go!"Report" (collSvc P)
      (ptrI Report.ty p) (ptrI Ack.ty «$r0_ptr»)
      (fun rep msg => iprop(⌜msg = []⌝ -∗ ackOk P va rep)) iprop(True)
      iprop(«$r0_ptr» ↦ (Perennial.zero_val Ack)) (fun _ _ => sendOk P va) antCodec to iprop(True))
    $$ [«$r0»] as %rc Hrc
  · iframe Hconn Hcod
    isplitr
    · ipureintro
      refine ⟨hsm, ?_, by simp [ptrI, interface.mkOk]⟩
      rw [Hss]; simp
    isplitr
    · ipureintro; decide
    isplitr
    · itrivial
    isplitr
    · iintro -
      iapply (enc_Report p DfracDiscarded w va)
      iframe Hp Hown
      iintro - -
      isplitr
      · ipureintro; exact Hfit.1
      isplitl
      · unfold collSvc
        isplitr
        · ipureintro; rfl
        iexists va
        isplitr
        · ipureintro; exact ⟨rfl, Hwire, Hfit.2⟩
        iframe Hsent
        unfold answers
        isplitl
        · iintro %rep Hok -
          iexact Hok
        iintro %msg %hm %he
        exact absurd he hm
      itrivial
    isplitl [«$r0»]
    · iexact «$r0»
    imodintro
    iintro HD %rep Hrep
    ihave Hok := Hrep $$ %rfl
    iunfold ackOk at Hok
    icases Hok with ⟨%acc, %hrep, Hacc⟩
    subst hrep
    iapply (dec_Ack «$r0_ptr» ⟨acc⟩)
    iframe HD
    iintro %w' - -
    unfold sendOk
    cases acc
    · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hacc
    · simp only [↓reduceIte]; ileft; iexact Hacc
  icases Hrc with (⟨%h0, -, %rep, #Hθ⟩ | ⟨%h1, -, -⟩ | %h2)
  · subst h0
    (try wp_auto)
    wp_for_post
    iapply HΦ
    iexact Hθ
  · subst h1
    (try wp_auto)
    wp_apply time.wp_Sleep
    wp_for_post
    iframe
  · subst h2
    (try wp_auto)
    wp_apply time.wp_Sleep
    wp_for_post
    iframe

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
