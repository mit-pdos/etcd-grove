/-
Lean-first (no Rocq counterpart).

# The traced transport's receive path, as the specs see it (#68 H2b, helper ty, 2026-11-30)

The vocabulary of the specs of `tracer/transport.go`'s `Transport`, `deliver` and `deliverOne`: the delivering
goroutine takes each request off the kit's channel (the wire's annotations `wa`, `rpcP … (wa i)`), reports
it, and hands it to raft on the traced consumer (raft's annotations, `rpcP … (raftAnn hk i)`: hook R1's
`reqAnn`, with R5's flight token), with a response channel of its own (`in`) whose answer the tracer
reports (`flushReply`, the flight cell's step) before passing it on to the wire's channel (`out`).

**The caller's steps** (persistent laws, the hypotheses the protocol's `Proto/` lemmas supply), per kind:
* at the delivery (`aeRxLaw`: the report `rpc.recv`; `rvRxLaw`, `pvRxLaw`, `tnRxLaw`: no report, a TimeoutNow's
  receive being reported with its reply, §12.8.b), from
  the idle token `flightR null` (helper rxb: the deliverer's, `dlTok`; the reply's obligation gives it back),
  raft's request facts and the wire's request annotation, (helper rxd) the set step `rxSet` (raft's annotations
  of the request, `reqAnn`, from the null cell's token `cellR` at the set) and the reply's obligation;
* **the reply's obligation** (`aeReplyObl`, ...: exclusive, made at the delivery, spent at the reply): raft's
  answer an error, the flight ends (`flightR null`, and the null cell's token `cellR`); a response, with the responder's facts and raft's
  `done` (R5), reported as `rpc.reply` (with the commit index read and its provenance), giving the wire's
  response annotation and ending the flight.

`aeFlightStep`, ...: the flight cell's step (`flightCell`), built from the obligation.

**The copy ticket** (helper cp's `cpAnn`, `Proto/Hooks.lean`; helper ls, 2026-11-30): an AppendEntries'
ticket travels in the wire's request annotation (the deployment's `wa j` holds `cpAnn γ j` in its `req`;
`aeLaw`'s send step gives it, `cpOut_send`), so `aeRxLaw` receives it with `(wa tc.i).req`. Its prover
deposits it at the `rpc.recv` report (`cpAnn_ae`, `ant_register_syncC` with `cpOk_recv`), gets it back
(`cpOut_recv`) and keeps it inside the reply's obligation it returns (`aeReplyObl` is a proposition its
prover establishes, so it may hold the ticket), which the tracer keeps in the flight cell with the request
in flight (`aeFlightStep`); the obligation's response case spends it at the `rpc.reply` report
(`cpOk_reply`), its error case drops it. Nothing of the ticket is the tracer's: no spec here names it.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.TxDefs

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftTrace

open Iris Iris.BI HraftCheck HraftCollect
open github_com.hashicorp.raft (aeReq aeResp rvReq rvResp pvReq pvResp tnReq reqAnn ChanAnn isHb NetMsg
  cidxProv raftAnn rpcRespP rpcRespOkP aeRespQ rvRespQ pvRespQ tnRespQ hdrOk RPC RPCResponse errOk)
open github_com.hashicorp.raft.proto (SID RLog Snap)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

/-- A report's step, its continuation weakened. -/
theorem emitStep_wand (sc : SinkCtx GF) (ev : Event) (r : Nat) (Q Q' : Nat → IProp GF) :
    emitStep sc ev r Q ⊢ (∀ r', Q r' -∗ Q' r') -∗ emitStep sc ev r Q' := by
  iintro Hs Hw
  iunfold emitStep at Hs
  iunfold emitStep
  iintro HR Hrc
  imod Hs $$ HR Hrc with ⟨%Hfit, Hsent, Hk⟩
  imodintro
  iframe Hsent
  isplitr
  · ipureintro; exact Hfit
  iintro #Hok
  imod Hk $$ Hok with HQ
  imodintro
  iapply Hw $$ %(r + 1) HQ

/-- (helper he) **An AppendEntries' reply obligation's response case**: raft's answer a response, with the responder's
facts and raft's `done` (R5), reported as `rpc.reply` (with the commit index read and its provenance), giving the
wire's response annotation and ending the flight. (#68 H2b, helper hh: FC2) Before the read, the obligation names the
read's lower bound `k` (`0`, or raft's `cidxLb`, from the success answer's bound through the client's commit tie), and
the report gets `k ≤ c`. (helper hl: R7) Raft's answer at its channel's heartbeat allowance, the wire's given back
(the deployment's raft channel allows none: its answers acknowledge). -/
def aeReplyResp (tc : TracerCtx GF) (wa : SID → ChanAnn GF) (rq : github_com.hashicorp.raft.AppendEntriesRequest)
    (snd : SID) (T prev pt : Nat) (ents : RLog) (lci : Nat) (ss : Snap) (γi γo : SpscNames) : IProp GF :=
  iprop(∀ rp : github_com.hashicorp.raft.AppendEntriesResponse,
      aeResp tc.γ rp tc.i T (prev + ents.length) ((raftAnn tc.rc.hk tc.i).hb ∧ isHb prev ents lci) ss -∗
      github_com.hashicorp.raft.aeFail tc.γ tc.rc.hk.noSnap rp tc.i T prev (isHb prev ents lci) -∗
      tc.rc.hk.net.done tc.i (.ae snd T prev pt ents lci) γi rp.Success' (uint.nat rp.Term') -∗
      (⌜rp.Success' = false⌝ ∨ ∃ g : GName, (raftAnn tc.rc.hk tc.i).tc g ∗ monoNatLbOwn g (Nat.min lci (prev + ents.length))) -∗
      tc.cellR (some γi) -∗ chanUsed γi ={⊤}=∗
      ∃ k : Nat, (⌜k = 0⌝ ∨ github_com.hashicorp.raft.cidxLb tc.rc k) ∗
      ∀ c : w64, cidxProv tc.γ tc.rc tc.i (uint.nat c) -∗ ⌜k ≤ uint.nat c⌝ -∗ ∀ r : Nat,
      emitStep tc.sc (evReplyV go!"append" (nameV snd) (aeReqV rq ents) (aeRespV rp) c) r
        (fun r' => iprop(tc.sc.R r' ∗ (wa tc.i).resp (.ae snd T prev pt ents lci) γo rp.Success' (uint.nat rp.Term') ∗
          aeResp tc.γ rp tc.i T (prev + ents.length) ((wa tc.i).hb ∧ isHb prev ents lci) ss ∗
          github_com.hashicorp.raft.aeFail tc.γ (wa tc.i).ns rp tc.i T prev (isHb prev ents lci) ∗
          (⌜rp.Success' = false⌝ ∨ ∃ g : GName, (wa tc.i).tc g ∗ monoNatLbOwn g (Nat.min lci (prev + ents.length))) ∗
          (tc.flightR null ∗ tc.cellR none))))

/-- **An AppendEntries' reply obligation** (made at its delivery). (#68 H2b, helper hc: F1) Its error branch gets
what raft's error answer gives back (`raftAnn`'s `back`: the request's flight and channel tokens); (helper he) its
response case `aeReplyResp`. -/
def aeReplyObl (tc : TracerCtx GF) (wa : SID → ChanAnn GF) (rq : github_com.hashicorp.raft.AppendEntriesRequest)
    (snd : SID) (T prev pt : Nat) (ents : RLog) (lci : Nat) (ss : Snap) (γi γo : SpscNames) : IProp GF :=
  iprop(((raftAnn tc.rc.hk tc.i).back (.ae snd T prev pt ents lci) γi -∗
      tc.cellR (some γi) -∗ chanUsed γi ={⊤}=∗ tc.flightR null ∗ tc.cellR none) ∧
    aeReplyResp tc wa rq snd T prev pt ents lci ss γi γo)

/-- (helper he) A RequestVote's reply obligation's response case. -/
def rvReplyResp (tc : TracerCtx GF) (wa : SID → ChanAnn GF) (rq : github_com.hashicorp.raft.RequestVoteRequest)
    (c0 : SID) (T li lt : Nat) (γi γo : SpscNames) : IProp GF :=
  iprop(∀ rp : github_com.hashicorp.raft.RequestVoteResponse,
      rvResp tc.γ rp tc.i c0 T -∗
      tc.rc.hk.net.done tc.i (.rv c0 T li lt) γi rp.Granted' (uint.nat rp.Term') -∗
      tc.cellR (some γi) -∗ chanUsed γi -∗
      ∀ c : w64, cidxProv tc.γ tc.rc tc.i (uint.nat c) -∗ ∀ r : Nat,
      emitStep tc.sc (evReplyV go!"vote" (nameV c0) (rvReqV rq) (voteRespV rp.Term' rp.Granted') c) r
        (fun r' => iprop(tc.sc.R r' ∗ (wa tc.i).resp (.rv c0 T li lt) γo rp.Granted' (uint.nat rp.Term') ∗
          (tc.flightR null ∗ tc.cellR none))))

/-- A RequestVote's reply obligation (its error branch as `aeReplyObl`'s). -/
def rvReplyObl (tc : TracerCtx GF) (wa : SID → ChanAnn GF) (rq : github_com.hashicorp.raft.RequestVoteRequest)
    (c0 : SID) (T li lt : Nat) (γi γo : SpscNames) : IProp GF :=
  iprop(((raftAnn tc.rc.hk tc.i).back (.rv c0 T li lt) γi -∗
      tc.cellR (some γi) -∗ chanUsed γi ={⊤}=∗ tc.flightR null ∗ tc.cellR none) ∧
    rvReplyResp tc wa rq c0 T li lt γi γo)

/-- A pre-vote's reply obligation (raft never answers one with an error). -/
def pvReplyObl (tc : TracerCtx GF) (wa : SID → ChanAnn GF) (rq : github_com.hashicorp.raft.RequestPreVoteRequest)
    (c0 : SID) (T li lt e : Nat) (γi γo : SpscNames) : IProp GF :=
  iprop(∀ rp : github_com.hashicorp.raft.RequestPreVoteResponse,
      pvResp tc.γ rp T -∗
      tc.rc.hk.net.done tc.i (.pv c0 T li lt e) γi rp.Granted' (uint.nat rp.Term') -∗
      tc.cellR (some γi) -∗ chanUsed γi -∗
      ∀ c : w64, cidxProv tc.γ tc.rc tc.i (uint.nat c) -∗ ∀ r : Nat,
      emitStep tc.sc (evReplyV go!"prevote" (nameV c0) (pvReqV rq) (voteRespV rp.Term' rp.Granted') c) r
        (fun r' => iprop(tc.sc.R r' ∗ (wa tc.i).resp (.pv c0 T li lt e) γo rp.Granted' (uint.nat rp.Term') ∗
          (tc.flightR null ∗ tc.cellR none))))

/-- A TimeoutNow's reply obligation (raft never answers one with an error). (#68 H2b, helper hy: §12.8.b, race S2
(b2)) Two reports, nested: the request's receive `rpc.recv`, then its reply. -/
def tnReplyObl (tc : TracerCtx GF) (wa : SID → ChanAnn GF) (c0 : SID) (γi γo : SpscNames) : IProp GF :=
  iprop(tc.rc.hk.net.done tc.i (.tn c0) γi true 0 -∗ tc.cellR (some γi) -∗ chanUsed γi -∗ ∀ r : Nat,
      emitStep tc.sc (evRecvV go!"timeoutnow" (nameV c0) {}) r (fun r' => iprop(tc.sc.R r' ∗
        ∀ r2 : Nat, emitStep tc.sc (evReplyTNV (nameV c0)) r2
          (fun r'' => iprop(tc.sc.R r'' ∗ (wa tc.i).resp (.tn c0) γo true 0 ∗ (tc.flightR null ∗ tc.cellR none))))))

/-- (helper rxd) **The deliverer's set step** of the request `m` answered on the channel of spsc names `γc`: at the
set (the request stored as the one in flight, under `replyMu`), from the null cell's token `cellR`, raft's
annotations of the request (`reqAnn`, with its flight token) and its channel's (`chan`). Raft gets its flight
token only once the cell holds the request, so a flusher lent `cellR` at the idle cell knows raft has none. -/
def rxSet (tc : TracerCtx GF) (m : github_com.hashicorp.raft.NetMsg) (γc : SpscNames) : IProp GF :=
  iprop(tc.cellR none -∗ spscConsumer (V := RPCResponse) γc [] ={⊤}=∗ spscConsumer (V := RPCResponse) γc [] ∗
    tc.cellR (some γc) ∗ reqAnn tc.rc.hk tc.i m ∗ tc.rc.hk.net.chan tc.i m γc)

/-- **An AppendEntries' delivery** (the caller's step): its report `rpc.recv`, giving raft's annotations
and the reply's obligation. -/
def aeRxLaw (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : IProp GF :=
  iprop(□ ∀ (rq : github_com.hashicorp.raft.AppendEntriesRequest) (snd : SID) (T prev pt : Nat) (ents : RLog)
      (lci : Nat) (ss : Snap) (r : Nat) (γc γo : SpscNames),
    tc.flightR null -∗ aeReq tc.γ rq snd T prev pt ents lci ss -∗ (wa tc.i).req (.ae snd T prev pt ents lci) -∗
    emitStep tc.sc (evRecvV go!"append" (nameV snd) (aeReqV rq ents)) r
      (fun r' => iprop(tc.sc.R r' ∗ rxSet tc (.ae snd T prev pt ents lci) γc ∗
        aeReplyObl tc wa rq snd T prev pt ents lci ss γc γo)))

/-- A RequestVote's delivery (not reported). -/
def rvRxLaw (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : IProp GF :=
  iprop(□ ∀ (rq : github_com.hashicorp.raft.RequestVoteRequest) (c0 : SID) (T li lt : Nat) (γc γo : SpscNames),
    tc.flightR null -∗ rvReq tc.γ rq c0 T li lt -∗ (wa tc.i).req (.rv c0 T li lt) ={⊤}=∗
    rxSet tc (.rv c0 T li lt) γc ∗ rvReplyObl tc wa rq c0 T li lt γc γo)

/-- A pre-vote's delivery (not reported). -/
def pvRxLaw (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : IProp GF :=
  iprop(□ ∀ (rq : github_com.hashicorp.raft.RequestPreVoteRequest) (c0 : SID) (T li lt e : Nat) (γc γo : SpscNames),
    tc.flightR null -∗ pvReq rq c0 T li lt -∗ (wa tc.i).req (.pv c0 T li lt e) ={⊤}=∗
    rxSet tc (.pv c0 T li lt e) γc ∗ pvReplyObl tc wa rq c0 T li lt e γc γo)

/-- A TimeoutNow's delivery (not reported: (#68 H2b, helper hy: §12.8.b, race S2 (b2)) its receive is reported with
its reply, `tnReplyObl`). (#68 H2b, helper hz: notes §12.8.f G2) With the role sync `deliverOne` makes before the set
(`deliver` awaits `Attach`, so the sync reads and reports), at the caller's `Q`, which the set step is given: what the
caller learns of a completed sync. -/
def tnRxLaw (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : IProp GF :=
  iprop(∃ Q : IProp GF, □ syncStep tc Q ∗ □ ∀ (rq : github_com.hashicorp.raft.TimeoutNowRequest) (c0 : SID) (γc γo : SpscNames),
    Q -∗ tc.flightR null -∗ tnReq rq c0 -∗ (wa tc.i).req (.tn c0) ={⊤}=∗
    rxSet tc (.tn c0) γc ∗ tnReplyObl tc wa c0 γc γo)

/-- **The receive path's laws** (the caller's steps). -/
def rxLaws (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : IProp GF :=
  iprop(aeRxLaw tc wa ∗ rvRxLaw tc wa ∗ pvRxLaw tc wa ∗ tnRxLaw tc wa)

instance rxLaws_persistent (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : Persistent (rxLaws (GF := GF) tc wa) := by
  unfold rxLaws aeRxLaw rvRxLaw pvRxLaw tnRxLaw; infer_instance

/-! ## The flight cell's steps -/

theorem rx_aeReq_persistent γ rq snd T prev pt ents lci ss :
    Persistent (aeReq (GF := GF) γ rq snd T prev pt ents lci ss) := by
  unfold aeReq hdrOk github_com.hashicorp.raft.gprot.aeValid; infer_instance

/-- **An AppendEntries' flight step**: from its reply obligation, raft's answer `Pin` (raft's annotations)
reported, the wire's `Pout` given. -/
theorem aeFlightStep (t : Loc) (tc : TracerCtx GF) (wa : SID → ChanAnn GF) (rpc : RPC) (p : Loc)
    (rq : github_com.hashicorp.raft.AppendEntriesRequest) (snd : SID) (T prev pt : Nat) (ents : RLog) (lci : Nat)
    (ss : Snap) (γi γo : SpscNames)
    (hc : rpc.Command' = interface.mkOk (go.GoType.PointerType github_com.hashicorp.raft.AppendEntriesRequest.ty) #p)
    (hwb : ⊢ (wa tc.i).back (.ae snd T prev pt ents lci) γo) :
    p ↦□ rq ∗ aeReq tc.γ rq snd T prev pt ents lci ss ∗ aeReplyObl tc wa rq snd T prev pt ents lci ss γi γo ∗
      attS t tc ⊢
      ∀ resp, rpcRespP github_com.hashicorp.raft.AppendEntriesResponse.ty
          (aeRespQ tc.γ (raftAnn tc.rc.hk tc.i) tc.i snd T prev pt ents lci ss γi)
          ((raftAnn tc.rc.hk tc.i).back (.ae snd T prev pt ents lci) γi) resp -∗
        tc.cellR (some γi) -∗ spscConsumer (V := RPCResponse) γi [resp] -∗
        |={⊤}=> replyStep t tc rpc resp
          iprop(rpcRespP github_com.hashicorp.raft.AppendEntriesResponse.ty
            (aeRespQ tc.γ (wa tc.i) tc.i snd T prev pt ents lci ss γo) ((wa tc.i).back (.ae snd T prev pt ents lci) γo) resp ∗
            (tc.flightR null ∗ tc.cellR none)) := by
  haveI := rx_aeReq_persistent (GF := GF) tc.γ rq snd T prev pt ents lci ss
  iintro ⟨#Hp, #Hrq, HK, #Hatt⟩ %resp Hin Hcr Hcu
  ihave Hcu : chanUsed γi $$ [Hcu]
  · iunfold chanUsed; iexists resp; iexact Hcu
  iunfold aeReplyObl at HK
  iunfold rpcRespP at Hin
  icases Hin with (⟨#Herr, HE⟩ | ⟨%q, %Hq, Hq⟩)
  · icases HK with ⟨HK, -⟩
    imod HK $$ HE Hcr Hcu with HF
    ihave %Hne := github_com.hashicorp.raft.errOk_ne_nil _ $$ Herr
    imodintro
    iunfold replyStep
    ileft
    iframe HF
    isplitr
    · ipureintro; exact Hne
    iunfold rpcRespP
    ileft; iframe Herr; iapply hwb
  · obtain ⟨he, hr⟩ := Hq
    iunfold aeRespQ at Hq
    icases Hq with ⟨%rp, Hq, #Hresp, Hdone, #Hfl, Hcb⟩
    icases HK with ⟨-, HK⟩
    iunfold aeReplyResp at HK
    ihave #Hl := aeReq_logPtrs tc.γ rq snd T prev pt ents lci ss $$ Hrq
    ihave #Hrq' := Hrq
    iunfold aeReq at Hrq'
    icases Hrq' with ⟨-, #Hh, -⟩
    imod HK $$ %rp Hresp Hfl Hdone Hcb Hcr Hcu with ⟨%k, Hk, HK⟩
    imodintro
    iunfold replyStep
    iright
    isplitr
    · ipureintro; exact he
    iexists k
    isplitl [Hk]
    · icases Hk with (%h | #Hlb)
      · ileft; ipureintro; exact h
      · iright; iframe Hatt Hlb
    iintro %c #Hc %hkc
    ileft
    iexists p, q, rq, rp, snd, (prev + 1), ents
    isplitr
    · ipureintro; exact ⟨hc, hr⟩
    iframe Hp Hh Hl Hq
    iintro Hq %r
    ihave Hs := HK $$ %c Hc %hkc %r
    iapply emitStep_wand $$ Hs
    iintro %r' ⟨HR, Hw, #Hwr, #Hwf, Hwc, HF⟩
    iframe HR HF
    iunfold rpcRespP
    iright
    iexists q
    isplitr
    · ipureintro; exact ⟨he, hr⟩
    iunfold aeRespQ
    iexists rp
    iframe Hq Hwr Hw Hwf Hwc

theorem rx_rvReq_persistent γ rq c T li lt : Persistent (rvReq (GF := GF) γ rq c T li lt) := by
  unfold rvReq hdrOk; infer_instance

/-- A RequestVote's flight step. -/
theorem rvFlightStep (t : Loc) (tc : TracerCtx GF) (wa : SID → ChanAnn GF) (rpc : RPC) (p : Loc)
    (rq : github_com.hashicorp.raft.RequestVoteRequest) (c0 : SID) (T li lt : Nat) (γi γo : SpscNames)
    (hc : rpc.Command' = interface.mkOk (go.GoType.PointerType github_com.hashicorp.raft.RequestVoteRequest.ty) #p)
    (hwb : ⊢ (wa tc.i).back (.rv c0 T li lt) γo) :
    p ↦□ rq ∗ rvReq tc.γ rq c0 T li lt ∗ rvReplyObl tc wa rq c0 T li lt γi γo ⊢
      ∀ resp, rpcRespP github_com.hashicorp.raft.RequestVoteResponse.ty
          (rvRespQ tc.γ (raftAnn tc.rc.hk tc.i) tc.i c0 T li lt γi)
          ((raftAnn tc.rc.hk tc.i).back (.rv c0 T li lt) γi) resp -∗
        tc.cellR (some γi) -∗ spscConsumer (V := RPCResponse) γi [resp] -∗
        |={⊤}=> replyStep t tc rpc resp
          iprop(rpcRespP github_com.hashicorp.raft.RequestVoteResponse.ty
            (rvRespQ tc.γ (wa tc.i) tc.i c0 T li lt γo) ((wa tc.i).back (.rv c0 T li lt) γo) resp ∗
            (tc.flightR null ∗ tc.cellR none)) := by
  haveI := rx_rvReq_persistent (GF := GF) tc.γ rq c0 T li lt
  iintro ⟨#Hp, #Hrq, HK⟩ %resp Hin Hcr Hcu
  ihave Hcu : chanUsed γi $$ [Hcu]
  · iunfold chanUsed; iexists resp; iexact Hcu
  iunfold rvReplyObl at HK
  iunfold rpcRespP at Hin
  icases Hin with (⟨#Herr, HE⟩ | ⟨%q, %Hq, Hq⟩)
  · icases HK with ⟨HK, -⟩
    imod HK $$ HE Hcr Hcu with HF
    ihave %Hne := github_com.hashicorp.raft.errOk_ne_nil _ $$ Herr
    imodintro
    iunfold replyStep
    ileft
    iframe HF
    isplitr
    · ipureintro; exact Hne
    iunfold rpcRespP
    ileft; iframe Herr; iapply hwb
  · obtain ⟨he, hr⟩ := Hq
    iunfold rvRespQ at Hq
    icases Hq with ⟨%rp, Hq, #Hresp, Hdone⟩
    icases HK with ⟨-, HK⟩
    iunfold rvReplyResp at HK
    ihave #Hrq' := Hrq
    iunfold rvReq at Hrq'
    icases Hrq' with ⟨-, #Hh, -⟩
    imodintro
    iunfold replyStep
    iright
    isplitr
    · ipureintro; exact he
    iexists 0
    isplitr
    · ileft; ipureintro; rfl
    iintro %c #Hc -
    iright; ileft
    iexists p, q, rq, rp, c0
    isplitr
    · ipureintro; exact ⟨hc, hr⟩
    iframe Hp Hh Hq
    iintro Hq %r
    ihave Hs := HK $$ %rp Hresp Hdone Hcr Hcu %c Hc %r
    iapply emitStep_wand $$ Hs
    iintro %r' ⟨HR, Hw, HF⟩
    iframe HR HF
    iunfold rpcRespP
    iright
    iexists q
    isplitr
    · ipureintro; exact ⟨he, hr⟩
    iunfold rvRespQ
    iexists rp
    iframe Hq Hresp Hw

theorem rx_pvReq_persistent rq c T li lt : Persistent (pvReq (GF := GF) rq c T li lt) := by
  unfold pvReq hdrOk; infer_instance

/-- A pre-vote's flight step. -/
theorem pvFlightStep (t : Loc) (tc : TracerCtx GF) (wa : SID → ChanAnn GF) (rpc : RPC) (p : Loc)
    (rq : github_com.hashicorp.raft.RequestPreVoteRequest) (c0 : SID) (T li lt e : Nat) (γi γo : SpscNames)
    (hc : rpc.Command' = interface.mkOk (go.GoType.PointerType github_com.hashicorp.raft.RequestPreVoteRequest.ty) #p) :
    p ↦□ rq ∗ pvReq rq c0 T li lt ∗ pvReplyObl tc wa rq c0 T li lt e γi γo ⊢
      ∀ resp, rpcRespOkP github_com.hashicorp.raft.RequestPreVoteResponse.ty
          (pvRespQ tc.γ (raftAnn tc.rc.hk tc.i) c0 T li lt e γi) resp -∗
        tc.cellR (some γi) -∗ spscConsumer (V := RPCResponse) γi [resp] -∗
        |={⊤}=> replyStep t tc rpc resp
          iprop(rpcRespOkP github_com.hashicorp.raft.RequestPreVoteResponse.ty
            (pvRespQ tc.γ (wa tc.i) c0 T li lt e γo) resp ∗ (tc.flightR null ∗ tc.cellR none)) := by
  haveI := rx_pvReq_persistent (GF := GF) rq c0 T li lt
  iintro ⟨#Hp, #Hrq, HK⟩ %resp Hin Hcr Hcu
  ihave Hcu : chanUsed γi $$ [Hcu]
  · iunfold chanUsed; iexists resp; iexact Hcu
  iunfold pvReplyObl at HK
  iunfold rpcRespOkP at Hin
  icases Hin with ⟨%q, %Hq, Hq⟩
  obtain ⟨he, hr⟩ := Hq
  iunfold pvRespQ at Hq
  icases Hq with ⟨%rp, Hq, #Hresp, Hdone⟩
  ihave #Hh := Hrq
  iunfold pvReq at Hh
  icases Hh with ⟨-, #Hh⟩
  imodintro
  iunfold replyStep
  iright
  isplitr
  · ipureintro; exact he
  iexists 0
  isplitr
  · ileft; ipureintro; rfl
  iintro %c #Hc -
  iright; iright; ileft
  iexists p, q, rq, rp, c0
  isplitr
  · ipureintro; exact ⟨hc, hr⟩
  iframe Hp Hh Hq
  iintro Hq %r
  ihave Hs := HK $$ %rp Hresp Hdone Hcr Hcu %c Hc %r
  iapply emitStep_wand $$ Hs
  iintro %r' ⟨HR, Hw, HF⟩
  iframe HR HF
  iunfold rpcRespOkP
  iexists q
  isplitr
  · ipureintro; exact ⟨he, hr⟩
  iunfold pvRespQ
  iexists rp
  iframe Hq Hresp Hw

/-- A TimeoutNow's flight step. -/
theorem tnFlightStep (t : Loc) (tc : TracerCtx GF) (wa : SID → ChanAnn GF) (rpc : RPC) (p : Loc)
    (rq : github_com.hashicorp.raft.TimeoutNowRequest) (c0 : SID) (γi γo : SpscNames)
    (hc : rpc.Command' = interface.mkOk (go.GoType.PointerType github_com.hashicorp.raft.TimeoutNowRequest.ty) #p) :
    p ↦□ rq ∗ tnReq rq c0 ∗ tnReplyObl tc wa c0 γi γo ⊢
      ∀ resp, rpcRespOkP github_com.hashicorp.raft.TimeoutNowResponse.ty
          (tnRespQ (raftAnn tc.rc.hk tc.i) c0 γi) resp -∗
        tc.cellR (some γi) -∗ spscConsumer (V := RPCResponse) γi [resp] -∗
        |={⊤}=> replyStep t tc rpc resp
          iprop(rpcRespOkP github_com.hashicorp.raft.TimeoutNowResponse.ty (tnRespQ (wa tc.i) c0 γo) resp ∗
            (tc.flightR null ∗ tc.cellR none)) := by
  iintro ⟨#Hp, #Hrq, HK⟩ %resp Hin Hcr Hcu
  ihave Hcu : chanUsed γi $$ [Hcu]
  · iunfold chanUsed; iexists resp; iexact Hcu
  iunfold rpcRespOkP at Hin
  icases Hin with ⟨%q, %Hq, Hq⟩
  obtain ⟨he, hr⟩ := Hq
  iunfold tnRespQ at Hq
  icases Hq with ⟨%rp, Hq, #Hhd, Hdone⟩
  iunfold tnReplyObl at HK
  ihave HK := HK $$ Hdone Hcr Hcu
  imodintro
  iunfold replyStep
  iright
  isplitr
  · ipureintro; exact he
  iexists 0
  isplitr
  · ileft; ipureintro; rfl
  iintro %c - -
  iright; iright; iright
  iexists p, q, rq, c0
  isplitr
  · ipureintro; exact ⟨hc, hr⟩
  iframe Hp
  isplitr
  · iunfold tnReq at Hrq; iexact Hrq
  iintro %r
  ihave Hs := HK $$ %r
  iapply emitStep_wand $$ Hs
  iintro %r' ⟨HR, HK⟩
  iframe HR
  iintro %r2
  ihave Hs := HK $$ %r2
  iapply emitStep_wand $$ Hs
  iintro %r'' ⟨HR, Hw, HF⟩
  iframe HR HF
  iunfold rpcRespOkP
  iexists q
  isplitr
  · ipureintro; exact ⟨he, hr⟩
  iunfold tnRespQ
  iexists rp
  iframe Hq Hhd Hw

end defs

end HraftTrace
end EtcdGrove
end Perennial
