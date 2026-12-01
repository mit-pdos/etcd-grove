/-
**The hraft kit transport meets raft's transport contract** (`iface/Net.lean`'s `isTransport`;
notes/dsv-hraft.md, S4): server `i`'s transport `t` (`isTrans`, what `New` returns), as an interface
value, satisfies `isTransport` with its consumer channel, from the specs of its methods (taken as
hypotheses, as a proof takes its callees': the kit's `Link` passes their results). The codec laws
(`CodecLaws`) are `isTrans`'s premise, so the theorem is parametric in them.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport__Consumer
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport__LocalAddr
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport__EncodePeer
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport__DecodePeer
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport__SetHeartbeatHandler
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport__AppendEntriesPipeline
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport__AppendEntries
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport__RequestVote
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport__RequestPreVote
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport__InstallSnapshot
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport__TimeoutNow

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.hraftnet.rpctransport

open github_com.hashicorp.raft github_com.hashicorp.raft.proto github_com.hashicorp.raft.gprot

section results
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.rpctransport.Assumptions]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

/-- The transport's consumer channel is server `i`'s RPC channel. -/
theorem isTrans_consumer (t : Loc) (γ : GNames) (snapP : Nat → List w8 → IProp GF) (wa : github_com.hashicorp.raft.proto.SID → github_com.hashicorp.raft.ChanAnn GF) (i : SID)
    (W : net.rpc.RpcWorld GF) (C : net.rpc.CodecSpec GF) :
    isTrans (GF := GF) t γ snapP wa i W C ⊢
      ∃ ch, t.[Transport, go!"consumer"] ↦□ ch ∗ isRpcChan γ (wa i) snapP i ch := by
  iintro #Ht
  unfold isTrans
  iNamed Ht
  iexists ch
  iframe Hconsumer Hrpc

/-- **Server `i`'s transport meets the transport contract**, with its consumer channel. -/
theorem Transport_isTransport
    (wp_Consumer : Transport.Consumer.spec (GF := GF) (hG := hG))
    (wp_LocalAddr : Transport.LocalAddr.spec (GF := GF) (hG := hG))
    (wp_EncodePeer : Transport.EncodePeer.spec (GF := GF) (hG := hG))
    (wp_DecodePeer : Transport.DecodePeer.spec (GF := GF) (hG := hG))
    (wp_SetHeartbeatHandler : Transport.SetHeartbeatHandler.spec (GF := GF) (hG := hG))
    (wp_AppendEntriesPipeline : Transport.AppendEntriesPipeline.spec (GF := GF) (hG := hG))
    (wp_AppendEntries : Transport.AppendEntries.spec (GF := GF) (hG := hG))
    (wp_RequestVote : Transport.RequestVote.spec (GF := GF) (hG := hG))
    (wp_RequestPreVote : Transport.RequestPreVote.spec (GF := GF) (hG := hG))
    (wp_InstallSnapshot : Transport.InstallSnapshot.spec (GF := GF) (hG := hG))
    (wp_TimeoutNow : Transport.TimeoutNow.spec (GF := GF) (hG := hG))
    (t : Loc) (γ : GNames) (snapP : Nat → List w8 → IProp GF) (wa : github_com.hashicorp.raft.proto.SID → github_com.hashicorp.raft.ChanAnn GF)
    (hwa : wa = raftAnn RaftHooks.trivial) (i : SID)
    (W : net.rpc.RpcWorld GF) (C : net.rpc.CodecSpec GF) (pvd : Bool) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rpctransport ∗
      isTrans t γ snapP wa i W C ⊢
      ∃ ch, □ ∀ lciP : Nat → Nat → IProp GF,
        isTransport ⟨go.GoType.PointerType Transport.ty, #t⟩ γ RaftHooks.trivial snapP i ch pvd lciP := by
  subst hwa
  iintro ⟨#Hpkg, #Ht⟩
  icases isTrans_consumer t γ snapP (raftAnn RaftHooks.trivial) i W C $$ Ht with ⟨%ch, #Hcons, #Hrpc⟩
  iexists ch
  iintro !> %lciP
  unfold isTransport
  iframe Hrpc
  isplitr
  · imodintro
    iintro %Φ HΦ
    iapply wp_Consumer t γ snapP (raftAnn RaftHooks.trivial) i W C ch $$ [$Hpkg $Ht $Hcons]
    inext; iintro -; iexact HΦ
  isplitr
  · imodintro
    iintro %Φ HΦ
    iapply wp_LocalAddr t γ snapP (raftAnn RaftHooks.trivial) i W C $$ [$Hpkg $Ht]
    inext; iintro -; iexact HΦ
  isplitr
  · imodintro
    iintro %id %a %Φ HΦ
    iapply wp_EncodePeer t id a $$ [$Hpkg]
    inext; iexact HΦ
  isplitr
  · imodintro
    iintro %buf %dq %b %Φ Hb HΦ
    iapply wp_DecodePeer t buf dq b $$ [$Hpkg $Hb]
    inext; iexact HΦ
  isplitr
  · imodintro
    iintro %cb %Φ #Hh HΦ
    rw [hbAnn_trivial] -- (#68 H2b, R5) the heartbeat handler's annotations are the channel's here
    iapply wp_SetHeartbeatHandler t γ snapP (raftAnn RaftHooks.trivial) i W C cb $$ [$Hpkg $Ht $Hh]
    inext; iintro -; iexact HΦ
  isplitr
  · imodintro
    iintro %id %j %T %Φ -  HΦ
    iapply wp_AppendEntriesPipeline t γ snapP (raftAnn RaftHooks.trivial) i W C id j T $$ [$Hpkg $Ht]
    · ipureintro; rfl
    inext; iintro %p %err Hr; iapply HΦ; ileft; iexact Hr
  isplitr
  · imodintro
    iintro %j %args %resp %rq %rp0 %dq %snd %T %prev %pt %ents %lci %ss %tid %Φ - Hargs Hrq - - - Hresp Htok HΦ
    ihave #Hwr := reqAnn_trivial (GF := GF) j (.ae snd T prev pt ents lci)
    iapply wp_AppendEntries t γ snapP (raftAnn RaftHooks.trivial) i W C (j : GoString) j args resp rq rp0 dq snd T prev pt ents lci ss
      $$ [$Hpkg $Ht $Hargs $Hrq $Hresp $Hwr]
    inext; iintro %err ⟨Hargs, Hr⟩
    iapply HΦ $$ Hargs Htok
    icases Hr with (Hok | ⟨#He, Hrp⟩)
    · ileft
      icases Hok with ⟨%He, %rp, Hrp, Hae, -⟩
      ihave #Hann := respAnn_trivial (GF := GF) j (.ae snd T prev pt ents lci) rp.Success' (uint.nat rp.Term')
      ihave #Hfl : aeFail (GF := GF) γ RaftHooks.trivial.noSnap rp j T prev (isHb prev ents lci) $$ []
      · rw [show (RaftHooks.trivial (GF := GF)).noSnap = false from rfl]; iapply aeFail_false
      isplitr; · ipureintro; exact He
      iexists rp; iframe Hrp Hae; isplitr; · iexact Hfl
      iexact Hann
    · iright; iframe Hrp; iapply errStr_errOk $$ He
  isplitr
  · imodintro
    iintro %j %args %resp %rq %rp0 %dq %c %T %li %lt %tid %Φ - Hargs Hrq - - - Hresp Htok HΦ
    ihave #Hwr := reqAnn_trivial (GF := GF) j (.rv c T li lt)
    iapply wp_RequestVote t γ snapP (raftAnn RaftHooks.trivial) i W C (j : GoString) j args resp rq rp0 dq c T li lt
      $$ [$Hpkg $Ht $Hargs $Hrq $Hresp $Hwr]
    inext; iintro %err ⟨Hargs, Hr⟩
    iapply HΦ $$ Hargs Htok
    icases Hr with (Hok | ⟨#He, Hrp⟩)
    · ileft
      icases Hok with ⟨%He, %rp, Hrp, Hae, -⟩
      ihave #Hann := respAnn_trivial (GF := GF) j (.rv c T li lt) rp.Granted' (uint.nat rp.Term')
      isplitr; · ipureintro; exact He
      iexists rp; iframe; try iexact Hann
    · iright; iframe Hrp; iapply errStr_errOk $$ He
  isplitr
  · imodintro
    iintro %j %args %resp %rq %rp0 %dq %c %T %li %lt %e %tid %Φ - Hargs Hrq - - - - Hresp Htok HΦ
    ihave #Hwr := reqAnn_trivial (GF := GF) j (.pv c T li lt e)
    iapply wp_RequestPreVote t γ snapP (raftAnn RaftHooks.trivial) i W C (j : GoString) j args resp rq rp0 dq c T li lt e
      $$ [$Hpkg $Ht $Hargs $Hrq $Hresp $Hwr]
    inext; iintro %err ⟨Hargs, Hr⟩
    iapply HΦ $$ Hargs Htok
    icases Hr with (Hok | ⟨#He, #Hni, Hrp⟩)
    · ileft
      icases Hok with ⟨%He, %rp, Hrp, Hae, -⟩
      ihave #Hann := respAnn_trivial (GF := GF) j (.pv c T li lt e) rp.Granted' (uint.nat rp.Term')
      isplitr; · ipureintro; exact He
      iexists rp; iframe; try iexact Hann
    · iright; iframe Hrp Hni; iapply errStr_errOk $$ He
  isplitr
  · imodintro
    iintro %id %j %args %resp %rq %rp0 %dq %snd %T %s %st %b %data %tid %Φ - Hargs Hrq Hresp Hs Htok HΦ
    ihave #Hwr := reqAnn_trivial (GF := GF) j (.is snd T s st)
    iapply wp_InstallSnapshot t γ snapP (raftAnn RaftHooks.trivial) i W C id j args resp rq rp0 dq snd T s st b data
      $$ [$Hpkg $Ht $Hargs $Hrq $Hresp $Hs $Hwr]
    inext; iintro %err ⟨Hargs, Hr⟩
    iapply HΦ $$ Hargs Htok
    icases Hr with (⟨%He, %rp, Hrp, Hae, -⟩ | ⟨#He, Hrp⟩)
    · ileft
      ihave #Hann := respAnn_trivial (GF := GF) j (.is snd T s st) rp.Success' (uint.nat rp.Term')
      iframe %He; iexists rp; iframe; try iexact Hann
    · iright; iframe Hrp
      ihave #Hok := errStr_errOk err $$ He
      iapply errOk_ne_nil $$ Hok
  · imodintro
    iintro %j %args %resp %rq %rp0 %dq %c %tid %Φ - Hargs Hrq - - Hresp Htok HΦ
    ihave #Hwr := reqAnn_trivial (GF := GF) j (.tn c)
    iapply wp_TimeoutNow t γ snapP (raftAnn RaftHooks.trivial) i W C (j : GoString) j args resp rq rp0 dq c
      $$ [$Hpkg $Ht $Hargs $Hrq $Hresp $Hwr]
    inext; iintro %err ⟨Hargs, Hr⟩
    iapply HΦ $$ Hargs Htok
    icases Hr with (⟨%He, %rp, Hrp, -, -⟩ | ⟨#He, Hrp⟩)
    · ileft; iframe %He; iexists rp; iexact Hrp
    · iright
      ihave %Hnf := errStr_errNoFmt err $$ He
      iframe %Hnf
      isplitr
      · iapply errStr_errOk $$ He
      · iexists rp0; iexact Hrp

end results

end github_com.hashicorp.raft.examples.hraftnet.rpctransport

end Perennial
