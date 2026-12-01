/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx).

**The traced transport meets raft's transport contract** (`iface/Net.lean`'s `isTransport`, with the
tracer's hooks `tc.rc.hk`) over the kit's transport whose wire carries the annotations `wa`: `tt_isTransport`,
from the specs of its methods (hypotheses, which the linking module passes) and the caller's steps
(`txLaws`: the role report before each call, each call's `rpc.send`/`rpc.return`/`rpc.fail`, which turn
raft's request facts into the wire's annotations and the wire's response annotations into raft's
`respAnn`). Its consumer is the traced transport's own channel (`isTT`), which `Transport`'s delivering
goroutine fills.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__Consumer
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__LocalAddr
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__EncodePeer
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__DecodePeer
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__SetHeartbeatHandler
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__AppendEntriesPipeline
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__AppendEntries
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__RequestVote
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__RequestPreVote
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__InstallSnapshot
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__TimeoutNow

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft (isTransport ChanAnn)
open github_com.hashicorp.raft.examples.hraftnet.rpctransport (errStr errStr_errOk errStr_errNoFmt)

section results
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

/-- **The traced transport `tt` is server `tc.i`'s transport**, with the tracer's hooks. -/
theorem tt_isTransport
    (wp_Consumer : tracedTransport.Consumer.spec (GF := GF))
    (wp_LocalAddr : tracedTransport.LocalAddr.spec (GF := GF))
    (wp_EncodePeer : tracedTransport.EncodePeer.spec (GF := GF))
    (wp_DecodePeer : tracedTransport.DecodePeer.spec (GF := GF))
    (wp_SetHeartbeatHandler : tracedTransport.SetHeartbeatHandler.spec (GF := GF))
    (wp_AppendEntriesPipeline : tracedTransport.AppendEntriesPipeline.spec (GF := GF))
    (wp_AppendEntries : tracedTransport.AppendEntries.spec (GF := GF))
    (wp_RequestVote : tracedTransport.RequestVote.spec (GF := GF))
    (wp_RequestPreVote : tracedTransport.RequestPreVote.spec (GF := GF))
    (wp_InstallSnapshot : tracedTransport.InstallSnapshot.spec (GF := GF))
    (wp_TimeoutNow : tracedTransport.TimeoutNow.spec (GF := GF))
    (tt t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (inner : Loc)
    (snapP : Nat → List w8 → IProp GF) (wa : github_com.hashicorp.raft.proto.SID → ChanAnn GF)
    (W : net.rpc.RpcWorld GF) (C : net.rpc.CodecSpec GF) (ch : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗
      isTT tt t tc γa inner snapP wa W C ch ∗ txLaws tc wa ⊢
      isTransport (interface.mk (go.GoType.PointerType tracedTransport.ty) #tt) tc.γ tc.rc.hk snapP tc.i ch tc.rc.pvd
        (github_com.hashicorp.raft.cidxProvLe tc.γ tc.rc tc.i) := by
  iintro ⟨#Hpkg, #Htt, #Hl⟩
  ihave #Htt' := Htt
  iunfold isTT at Htt'
  icases Htt' with ⟨-, -, -, -, -, #Hrpc⟩
  iunfold isTransport
  iframe Hrpc
  isplitr
  · imodintro
    iintro %Φ HΦ
    iapply wp_Consumer tt t tc γa inner snapP wa W C ch $$ [$Hpkg $Htt]
    inext; iintro -; iexact HΦ
  isplitr
  · imodintro
    iintro %Φ HΦ
    iapply wp_LocalAddr tt t tc γa inner snapP wa W C ch $$ [$Hpkg $Htt]
    inext; iintro -; iexact HΦ
  isplitr
  · imodintro
    iintro %id %a %Φ HΦ
    iapply wp_EncodePeer tt t tc γa inner snapP wa W C ch id a $$ [$Hpkg $Htt]
    inext; iexact HΦ
  isplitr
  · imodintro
    iintro %buf %dq %b %Φ Hb HΦ
    iapply wp_DecodePeer tt t tc γa inner snapP wa W C ch buf dq b $$ [$Hpkg $Htt $Hb]
    inext; iexact HΦ
  isplitr
  · imodintro
    iintro %cb %Φ -  HΦ
    iapply wp_SetHeartbeatHandler tt cb $$ [$Hpkg]
    inext; iintro -; iexact HΦ
  isplitr
  · imodintro
    iintro %id %j %T %Φ - HΦ
    iapply wp_AppendEntriesPipeline tt id j $$ [$Hpkg]
    inext; iintro %p %err ⟨#Hok, #He⟩; iapply HΦ; iright; iframe Hok; iexists _; iexact He
  isplitr
  · imodintro
    iintro %j %args %resp %rq %rp0 %dq %snd %T %prev %pt %ents %lci %ss %tid %Φ #Hvj Hargs #Hrq #Hpv #Hown #Hled Hresp Htok HΦ
    ihave #Hown' : aeOwnP tc snd j T lci $$ []
    · unfold aeOwnP
      icases Hown with ⟨%h1, #H2, #H3⟩
      iframe H2 H3 Hled; ipureintro; exact h1
    iapply wp_AppendEntries tt t tc γa inner snapP wa W C ch j args resp rq rp0 dq snd T prev pt ents lci ss
      $$ [$Hpkg $Htt $Hl $Hvj $Hargs $Hrq $Hpv $Hown' $Hresp]
    inext; iintro %err ⟨Hargs, Hr⟩
    iapply HΦ $$ Hargs Htok
    icases Hr with (Hok | ⟨#He, Hrp⟩)
    · ileft; iexact Hok
    · iright; iframe Hrp; iapply errStr_errOk $$ He
  isplitr
  · imodintro
    iintro %j %args %resp %rq %rp0 %dq %c %T %li %lt %tid %Φ #Hvj Hargs #Hrq %Hown #Hpt #Hpv Hresp Htok HΦ
    iapply wp_RequestVote tt t tc γa inner snapP wa W C ch j args resp rq rp0 dq c T li lt
      $$ [$Hpkg $Htt $Hl $Hvj $Hargs $Hrq $Hpt $Hpv $Hresp]
    · ipureintro; exact Hown
    inext; iintro %err ⟨Hargs, Hr⟩
    iapply HΦ $$ Hargs Htok
    icases Hr with (Hok | ⟨#He, Hrp⟩)
    · ileft; iexact Hok
    · iright; iframe Hrp; iapply errStr_errOk $$ He
  isplitr
  · imodintro
    iintro %j %args %resp %rq %rp0 %dq %c %T %li %lt %e %tid %Φ #Hvj Hargs #Hrq %Hown %Hcj #Hvc #Hprd Hresp Htok HΦ
    iapply wp_RequestPreVote tt t tc γa inner snapP wa W C ch j args resp rq rp0 dq c T li lt e
      $$ [$Hpkg $Htt $Hl $Hvj $Hargs $Hrq $Hvc $Hprd $Hresp]
    · ipureintro; exact ⟨Hown, Hcj⟩
    inext; iintro %err ⟨Hargs, Hr⟩
    iapply HΦ $$ Hargs Htok
    icases Hr with (Hok | ⟨#He, #Hni, Hrp⟩)
    · ileft; iexact Hok
    · iright; iframe Hrp Hni; iapply errStr_errOk $$ He
  isplitr
  · imodintro
    iintro %id %j %args %resp %rq %rp0 %dq %snd %T %s %st %b %data %tid %Φ - Hargs Hrq Hresp Hs Htok HΦ
    iapply wp_InstallSnapshot tt id j args resp (GoInterface.ok data) $$ [$Hpkg]
    inext; iintro %err #He
    iapply HΦ $$ Hargs Htok
    iright
    iframe Hresp
    ihave #Hok := errStr_errOk err $$ He
    iapply github_com.hashicorp.raft.errOk_ne_nil $$ Hok
  · imodintro
    iintro %j %args %resp %rq %rp0 %dq %c %tid %Φ #Hvj Hargs #Hrq %Hown #Hled Hresp Htok HΦ
    iapply wp_TimeoutNow tt t tc γa inner snapP wa W C ch j args resp rq rp0 dq c
      $$ [$Hpkg $Htt $Hl $Hvj $Hargs $Hrq $Hresp $Hled]
    · ipureintro; exact Hown
    inext; iintro %err ⟨Hargs, Hr⟩
    iapply HΦ $$ Hargs Htok
    icases Hr with (Hok | ⟨#He, Hrp⟩)
    · ileft; iexact Hok
    · iright
      ihave %Hnf := errStr_errNoFmt err $$ He
      iframe %Hnf
      isplitr
      · iapply errStr_errOk $$ He
      · iexists rp0; iexact Hrp

end results

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
