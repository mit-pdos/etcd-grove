/-
Lean-first (no Rocq counterpart).

# The tracer's wrappers, as the specs see them (#68 H2b, helper tx, 2026-11-30)

The vocabulary of the specs of `tracer/fsm.go`, `tracer/transport.go` and `Tracer`'s remaining methods
(`observe`, `Attach`, `Boot`, `flushReply`, `reportReply`):

* `isTFSM f t tc γa s`: a `*tracedFSM` over the kit's store `s`, reporting through the tracer `t`;
* **the caller's steps** (persistent laws, the hypotheses the wrappers' specs leave to the deployment,
  helper tw's `emitStep` style: the tracer only orders and delivers, the law does the report protocol's
  work):
  - `syncLaw tc`: a report point outside raft's main goroutine (an outgoing call, a delivery, an
    `Apply`, a store write) peeks at raft's role through hook R6's mirror (`Raft.State()`'s third form)
    and reports it (`syncStep`; helper ty, replacing tx's borrowed `roleW`, which no goroutine but the
    main one holds);
  - `applyLaw tc fsmOwn`: the report of `fsm.apply` of a committed command, with the commit index raft
    returned (`cidxProv`);
  - the transport's send, return and fail laws (`TxLaws`, below).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.TracerDefs
public import Dsverify.Proof.github_com.hashicorp.raft.iface.FSM
public import Dsverify.Proof.github_com.hashicorp.raft.iface.Net
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Trans

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftTrace

open Iris Iris.BI HraftCheck HraftCollect
open github_com.hashicorp.raft (RCtx isRaft roleW cidxProv)
open github_com.hashicorp.raft.gprot (GNames)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]

/-- **A `*tracedFSM`** over the kit's store `s`, reporting through the tracer `t`. -/
def isTFSM (f t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (s : Loc) : IProp GF :=
  iprop(f.[github_com.hashicorp.raft.examples.antithesis.tracer.tracedFSM, go!"inner"] ↦□ s ∗
    f.[github_com.hashicorp.raft.examples.antithesis.tracer.tracedFSM, go!"t"] ↦□ t ∗ isTracer t tc γa)

instance isTFSM_persistent (f t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (s : Loc) :
    Persistent (isTFSM (GF := GF) f t tc γa s) := by
  unfold isTFSM; infer_instance

/-- A report's step that gives back only the report state gives it with `True`. -/
theorem emitStep_true (sc : SinkCtx GF) (ev : Event) (r : Nat) :
    emitStep sc ev r (fun r' => sc.R r') ⊢ emitStep sc ev r (fun r' => iprop(sc.R r' ∗ True)) := by
  iintro Hs
  iunfold emitStep at Hs
  iunfold emitStep
  iintro HR Hrc
  imod Hs $$ HR Hrc with ⟨%Hfit, Hsent, Hk⟩
  imodintro
  iframe Hsent
  isplitr
  · ipureintro; exact Hfit
  iintro #Hok
  imod Hk $$ Hok with HR
  imodintro
  isplitl [HR]
  · iexact HR
  · itrivial

/-- **A report point off raft's main goroutine** (the caller's step; helper ty: restated over hook R6's
mirror, so that any goroutine can make it): under `roleMu`, raft's role is peeked at the read
(`Raft.State()`'s third form) and reported (`syncStep`). The deployment keeps the mirror's other half with
the role last reported (`roleR`), which `roleLaw` keeps in step with raft's. -/
def syncLaw (tc : TracerCtx GF) : IProp GF := iprop(□ syncStep tc iprop(True))

instance syncLaw_persistent (tc : TracerCtx GF) : Persistent (syncLaw (GF := GF) tc) := by
  unfold syncLaw; infer_instance

/-- Using `syncLaw`: the report's step. -/
theorem syncLaw_open (tc : TracerCtx GF) : syncLaw tc ⊢ syncStep tc iprop(True) := by
  iintro #H
  iunfold syncLaw at H
  iexact H

/-- **The report of a role change raft announces** (the caller's step, from the role observer, `observe`):
raft's main goroutine changes its role to `st` and lends the observer its role quarter at `st` and what it
knows of the change (`obsArg`: for `Leader`, the election won); the role is reported, keeping both. (#68 H2b, helper
hz: notes §12.8.f T-8) The observer flushes the reply in flight first (`flushReply`): the caller names the flush's step
`flushArg tc P'`, whose `P'` the report is given. -/
def obsLaw (tc : TracerCtx GF) : IProp GF :=
  iprop(□ ∀ (s : github_com.hashicorp.raft.proto.SState) (st : w32) (k : Nat),
    github_com.hashicorp.raft.obsArg tc.γ tc.rc.hk tc.i s (interface.mkOk github_com.hashicorp.raft.RaftState.ty #st) -∗
    roleW tc.rc st -∗ tc.rc.hk.elect.due tc.i st k s.term -∗ github_com.hashicorp.raft.obsDueOk tc.rc false k -∗
    ∃ P' : IProp GF, flushArg tc P' ∗ (P' -∗ roleStep tc (roleNameV (uint.nat st))
      iprop(github_com.hashicorp.raft.obsArg tc.γ tc.rc.hk tc.i s (interface.mkOk github_com.hashicorp.raft.RaftState.ty #st) ∗
        roleW tc.rc st ∗ ∃ k' : Nat, tc.rc.hk.elect.due tc.i st k' s.term ∗ ⌜k' ≠ 1⌝)))

instance obsLaw_persistent (tc : TracerCtx GF) : Persistent (obsLaw (GF := GF) tc) := by
  unfold obsLaw; infer_instance

/-- `Boot`'s last term: the term of the log's last entry (`hi`), `0` for an empty log or a missing entry. -/
def bootLastTerm (A : github_com.hashicorp.raft.LogAbs) : w64 :=
  if uint.nat A.hi = 0 then W64 0 else
    match A.m.lookup (uint.nat A.hi) with
    | some e => W64 (e.term : Int)
    | none => W64 0

/-- **The report of the node's boot** (the caller's step, before `NewRaft`): the stored term, vote term and
vote (`Name`), the log's first index as the store answers it, its last index and last term (`bootLastTerm`),
of stores whose contents `A`, `B` and first index satisfy the caller's `P` (helper bt: the deployment's, the
bootstrapped stores, first index `1`); the caller's one-shot `Pb` (helper bt: the deployment's boot ticket and
the role pieces) is consumed, and (helper lw) the caller gets `Q` (the deployment's: the node's `Tok.ready`, which
the boot's acceptance mints and every other law needs). -/
def bootLaw (tc : TracerCtx GF)
    (P : github_com.hashicorp.raft.LogAbs → github_com.hashicorp.raft.StableAbs → w64 → Prop)
    (Pb Q : IProp GF) : IProp GF :=
  iprop(□ ∀ (A : github_com.hashicorp.raft.LogAbs) (B : github_com.hashicorp.raft.StableAbs) (first : w64) (r : Nat),
    ⌜P A B first⌝ -∗ Pb -∗
    emitStep tc.sc (evBootV ((B.ints.lookup (go!"CurrentTerm" : List w8)).getD (W64 0))
        ((B.ints.lookup (go!"LastVoteTerm" : List w8)).getD (W64 0))
        (nameV ((B.bytes.lookup (go!"LastVoteCand" : List w8)).getD [])) first A.hi (bootLastTerm A)) r
      (fun r' => iprop(tc.sc.R r' ∗ Q)))

instance bootLaw_persistent (tc : TracerCtx GF) P Pb Q : Persistent (bootLaw (GF := GF) tc P Pb Q) := by
  unfold bootLaw; infer_instance

/-- (helper bt) **The log store's first index at the contents `A`**: `FirstIndex()` returns `fi` (the boot's
store: an `InmemStore` whose `lowIndex` its client view keeps, `inmemLogsLo`). -/
def bootFirstIs (x : GoInterfaceOk) (own : github_com.hashicorp.raft.LogAbs → IProp GF)
    (A : github_com.hashicorp.raft.LogAbs) (fi : w64) : IProp GF :=
  iprop(∀ (tid : Nat) (Φ : val → IProp GF), rtok tid -∗ own A -∗
    (own A -∗ rtok tid -∗ Φ (PairV #fi #interface.nil)) -∗
    WP (App (Val #(methods x.ty go!"FirstIndex" x.v)) (Val #())) {{ Φ }})

/-- **The report of `fsm.apply`** (the caller's step): raft applies the committed command `e` at `k`, the
next after `k0` (`isFSM`'s `Apply` premises), the server's commit index read as `c` (with its
provenance; #68 H2b, helper ci: at least `k`, from raft's `cidxLb`, `Raft.CommitIndex`); the report
`evApply(k, entOf e, c)`. (Helper fa) `appH` is the caller's FSM position, which the report moves from `k0` to
`k` (the traced FSM's state carries it beside the store's, so raft's `isFSM` rows pin the last command applied). -/
def applyLaw (tc : TracerCtx GF) (appH : Nat → IProp GF) : IProp GF :=
  iprop(□ ∀ (k0 k : Nat) (e : github_com.hashicorp.raft.proto.Entry) (c : w64) (r : Nat),
    appH k0 -∗ ⌜k0 < k ∧ e.kind = github_com.hashicorp.raft.proto.kCommand⌝ -∗
    github_com.hashicorp.raft.gprot.CIdx tc.γ k e -∗ github_com.hashicorp.raft.gprot.durLb tc.γ tc.i k -∗
    github_com.hashicorp.raft.noCmdBetween tc.γ k0 k -∗ cidxProv tc.γ tc.rc tc.i (uint.nat c) -∗
    ⌜k ≤ uint.nat c⌝ -∗
    emitStep tc.sc (evApplyV (W64 k) (entOf e) c) r (fun r' => iprop(tc.sc.R r' ∗ appH k)))

instance applyLaw_persistent (tc : TracerCtx GF) (appH : Nat → IProp GF) :
    Persistent (applyLaw (GF := GF) tc appH) := by
  unfold applyLaw; infer_instance

end defs

/-! ## The traced transport -/

section transport
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

open github_com.hashicorp.raft (aeReq aeResp rvReq rvResp pvReq pvResp tnReq hdrOk respAnn ChanAnn isHb NetMsg)
open github_com.hashicorp.raft.proto (SID RLog Snap)

instance tx_aeReq_persistent γ rq snd T prev pt ents lci ss :
    Persistent (aeReq (GF := GF) γ rq snd T prev pt ents lci ss) := by
  unfold aeReq hdrOk github_com.hashicorp.raft.gprot.aeValid; infer_instance

instance tx_aeResp_persistent γ rp j T k hb ss : Persistent (aeResp (GF := GF) γ rp j T k hb ss) := by
  unfold aeResp hdrOk github_com.hashicorp.raft.respWit; infer_instance

instance tx_rvReq_persistent γ rq c T li lt : Persistent (rvReq (GF := GF) γ rq c T li lt) := by
  unfold rvReq hdrOk; infer_instance

instance tx_rvResp_persistent γ rp j c T : Persistent (rvResp (GF := GF) γ rp j c T) := by
  unfold rvResp hdrOk; infer_instance

instance tx_pvReq_persistent rq c T li lt : Persistent (pvReq (GF := GF) rq c T li lt) := by
  unfold pvReq hdrOk; infer_instance

instance tx_pvResp_persistent γ rp T : Persistent (pvResp (GF := GF) γ rp T) := by
  unfold pvResp hdrOk; infer_instance

instance tx_tnReq_persistent rq c : Persistent (tnReq (GF := GF) rq c) := by
  unfold tnReq hdrOk; infer_instance

/-- An AppendEntries request's entries, as `appendReq` reads them. -/
theorem aeReq_logPtrs (γ : GNames) (rq : github_com.hashicorp.raft.AppendEntriesRequest) (snd : SID)
    (T prev pt : Nat) (ents : RLog) (lci : Nat) (ss : Snap) :
    aeReq (GF := GF) γ rq snd T prev pt ents lci ss ⊢ logPtrsAt rq.Entries' (prev + 1) ents := by
  iintro #H
  iunfold aeReq at H
  icases H with ⟨-, -, -, ⟨%ptrs, #Hp, %Hl, #Hs⟩, -, -⟩
  iunfold logPtrsAt
  iexists ptrs
  iframe Hp
  isplitr
  · ipureintro; exact Hl
  iexact Hs

/-- The kind an AppendEntries is reported as (`heartbeat` for a heartbeat, `isHeartbeat`). -/
def aeKindV (rq : github_com.hashicorp.raft.AppendEntriesRequest) : Str :=
  if isHbV rq = true then go!"heartbeat" else go!"append"

/-- **A `*tracedTransport`** of server `tc.i` over the kit's transport `inner` (whose wire carries the
annotations `wa`), reporting through the tracer `t`; its consumer `ch` is raft's RPC channel (with raft's
annotations, `raftAnn`). -/
def isTT (tt t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (inner : Loc) (snapP : Nat → List w8 → IProp GF)
    (wa : SID → ChanAnn GF) (W : net.rpc.RpcWorld GF) (C : net.rpc.CodecSpec GF) (ch : Loc) : IProp GF :=
  iprop(tt.[github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport, go!"inner"] ↦□ inner ∗
    tt.[github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport, go!"t"] ↦□ t ∗
    tt.[github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport, go!"consumer"] ↦□ ch ∗
    isTracer t tc γa ∗
    github_com.hashicorp.raft.examples.hraftnet.rpctransport.isTrans inner tc.γ snapP wa tc.i W C ∗
    github_com.hashicorp.raft.isRpcChan tc.γ (github_com.hashicorp.raft.raftAnn tc.rc.hk tc.i) snapP tc.i ch)

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
instance isTT_persistent tt t tc γa inner snapP wa W C ch :
    Persistent (isTT (GF := GF) tt t tc γa inner snapP wa W C ch) := by
  unfold isTT; infer_instance

/-- (#68 H2b, helper ae) **The sender's premise of an AppendEntries** (raft's transport contract `isTransport`):
the request the node's own, to another server, the node the leader of its term, its commit index's provenance (a
leader commit's term at most `T`, helper mx), (helper af) the node observed as the leader of `T` (the hook `led`). -/
def aeOwnP (tc : TracerCtx GF) (snd j : SID) (T lci : Nat) : IProp GF :=
  iprop(⌜snd = tc.i ∧ j ≠ tc.i⌝ ∗ github_com.hashicorp.raft.gprot.leaderIs tc.γ T tc.i ∗
    github_com.hashicorp.raft.cidxProvLe tc.γ tc.rc tc.i T lci ∗ tc.rc.hk.elect.led tc.i T)

instance aeOwnP_persistent tc snd j T lci : Persistent (aeOwnP (GF := GF) tc snd j T lci) := by
  unfold aeOwnP; infer_instance

/-- **An outgoing AppendEntries' reports** (the caller's steps, over the wire `wa`; #68 H2b, helper rf: to
the server `j`, which is the peer reported, raft's transport contract `isTransport`): its `rpc.send`
gives the wire's request annotation (which carries the request's copy ticket, `cpAnn`, minted by the
send's report: `RxDefs.lean`'s header); its `rpc.return` (the responder's facts, the wire's response
annotation and (#68 H2b, helper ae) the responder's failure witness at the wire's `ns`, which the kit
transport passes on, in hand) gives raft's (`respAnn`, and `aeFail` at raft's `noSnap`); its `rpc.fail`
nothing. -/
def aeLaw (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : IProp GF :=
  iprop((□ ∀ (j : SID) (rq : github_com.hashicorp.raft.AppendEntriesRequest) (snd : SID)
        (T prev pt : Nat) (ents : RLog) (lci : Nat) (ss : Snap) (r : Nat),
      github_com.hashicorp.raft.gprot.isSrv tc.γ j -∗
      aeReq tc.γ rq snd T prev pt ents lci ss -∗ github_com.hashicorp.raft.aePrev tc.γ tc.rc.hk.noSnap j T prev ents lci -∗
      aeOwnP tc snd j T lci -∗
      emitStep tc.sc (evSendV (aeKindV rq) (nameV j) (aeReqV rq ents)) r
        (fun r' => iprop(tc.sc.R r' ∗ (wa j).req (.ae snd T prev pt ents lci)))) ∗
    (□ ∀ (j : SID) (rq : github_com.hashicorp.raft.AppendEntriesRequest) (snd : SID)
        (T prev pt : Nat) (ents : RLog) (lci : Nat) (ss : Snap) (rp : github_com.hashicorp.raft.AppendEntriesResponse),
      github_com.hashicorp.raft.gprot.isSrv tc.γ j -∗
      aeReq tc.γ rq snd T prev pt ents lci ss -∗ aeOwnP tc snd j T lci -∗
      aeResp tc.γ rp j T (prev + ents.length) (isHb prev ents lci) ss -∗
      (∃ γo : SpscNames, (wa j).resp (.ae snd T prev pt ents lci) γo rp.Success' (uint.nat rp.Term')) -∗
      github_com.hashicorp.raft.aeFail tc.γ (wa j).ns rp j T prev (isHb prev ents lci) -∗ ∀ r : Nat,
      emitStep tc.sc (evReturnV (aeKindV rq) (nameV j) (aeReqV rq ents) (aeRespV rp)) r
        (fun r' => iprop(tc.sc.R r' ∗ respAnn tc.rc.hk j (.ae snd T prev pt ents lci) rp.Success' (uint.nat rp.Term') ∗
          github_com.hashicorp.raft.aeFail tc.γ tc.rc.hk.noSnap rp j T prev (isHb prev ents lci)))) ∗
    (□ ∀ (j : SID) (rq : github_com.hashicorp.raft.AppendEntriesRequest) (snd : SID)
        (T prev pt : Nat) (ents : RLog) (lci : Nat) (ss : Snap) (r : Nat),
      github_com.hashicorp.raft.gprot.isSrv tc.γ j -∗ aeReq tc.γ rq snd T prev pt ents lci ss -∗
      emitStep tc.sc (evFailV (aeKindV rq) (nameV j) (aeReqV rq ents)) r (fun r' => tc.sc.R r')))

/-- An outgoing RequestVote's reports (as `aeLaw`). -/
def rvLaw (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : IProp GF :=
  iprop((□ ∀ (j : SID) (rq : github_com.hashicorp.raft.RequestVoteRequest) (c : SID)
        (T li lt : Nat) (r : Nat),
      github_com.hashicorp.raft.gprot.isSrv tc.γ j -∗ rvReq tc.γ rq c T li lt -∗
      ⌜github_com.hashicorp.raft.rvOwn tc.i c T li lt⌝ -∗ tc.rc.hk.net.term c T -∗ tc.rc.hk.net.vote c T li lt -∗
      emitStep tc.sc (evSendV go!"vote" (nameV j) (rvReqV rq)) r
        (fun r' => iprop(tc.sc.R r' ∗ (wa j).req (.rv c T li lt)))) ∗
    (□ ∀ (j : SID) (rq : github_com.hashicorp.raft.RequestVoteRequest) (c : SID)
        (T li lt : Nat) (rp : github_com.hashicorp.raft.RequestVoteResponse),
      github_com.hashicorp.raft.gprot.isSrv tc.γ j -∗ rvReq tc.γ rq c T li lt -∗
      ⌜github_com.hashicorp.raft.rvOwn tc.i c T li lt⌝ -∗ rvResp tc.γ rp j c T -∗
      (∃ γo : SpscNames, (wa j).resp (.rv c T li lt) γo rp.Granted' (uint.nat rp.Term')) -∗ ∀ r : Nat,
      emitStep tc.sc (evReturnV go!"vote" (nameV j) (rvReqV rq) (voteRespV rp.Term' rp.Granted')) r
        (fun r' => iprop(tc.sc.R r' ∗ respAnn tc.rc.hk j (.rv c T li lt) rp.Granted' (uint.nat rp.Term')))) ∗
    (□ ∀ (j : SID) (rq : github_com.hashicorp.raft.RequestVoteRequest) (r : Nat),
      github_com.hashicorp.raft.gprot.isSrv tc.γ j -∗
      emitStep tc.sc (evFailV go!"vote" (nameV j) (rvReqV rq)) r (fun r' => tc.sc.R r')))

/-- An outgoing pre-vote's reports (as `aeLaw`). -/
def pvLaw (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : IProp GF :=
  iprop(∃ PQ : Nat → IProp GF,
    (□ ∀ (e T li lt : Nat), tc.rc.hk.elect.pvRd tc.i e T li lt -∗ syncStep tc (PQ e)) ∗
    (□ ∀ (j : SID) (rq : github_com.hashicorp.raft.RequestPreVoteRequest) (c : SID)
        (T li lt e : Nat) (r : Nat),
      github_com.hashicorp.raft.gprot.isSrv tc.γ j -∗ pvReq rq c T li lt -∗ ⌜github_com.hashicorp.raft.pvOwn tc.rc.pvd rq⌝ -∗
      ⌜c = tc.i ∧ j ≠ tc.i⌝ -∗ github_com.hashicorp.raft.gprot.isSrv tc.γ c -∗
      tc.rc.hk.elect.pvRd c e T li lt -∗ PQ e -∗
      emitStep tc.sc (evSendV go!"prevote" (nameV j) (pvReqV rq)) r
        (fun r' => iprop(tc.sc.R r' ∗ (wa j).req (.pv c T li lt e)))) ∗
    (□ ∀ (j : SID) (rq : github_com.hashicorp.raft.RequestPreVoteRequest) (c : SID)
        (T li lt e : Nat) (rp : github_com.hashicorp.raft.RequestPreVoteResponse),
      github_com.hashicorp.raft.gprot.isSrv tc.γ j -∗ pvReq rq c T li lt -∗ pvResp tc.γ rp T -∗
      (∃ γo : SpscNames, (wa j).resp (.pv c T li lt e) γo rp.Granted' (uint.nat rp.Term')) -∗ ∀ r : Nat,
      emitStep tc.sc (evReturnV go!"prevote" (nameV j) (pvReqV rq) (voteRespV rp.Term' rp.Granted')) r
        (fun r' => iprop(tc.sc.R r' ∗ respAnn tc.rc.hk j (.pv c T li lt e) rp.Granted' (uint.nat rp.Term')))) ∗
    (□ ∀ (j : SID) (rq : github_com.hashicorp.raft.RequestPreVoteRequest) (r : Nat),
      github_com.hashicorp.raft.gprot.isSrv tc.γ j -∗
      emitStep tc.sc (evFailV go!"prevote" (nameV j) (pvReqV rq)) r (fun r' => tc.sc.R r')))

/-- An outgoing TimeoutNow's reports (as `aeLaw`; raft asks nothing of the response); (helper tn) its send with
raft's premises (its own, to another server, observed as leader). -/
def tnLaw (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : IProp GF :=
  iprop((□ ∀ (j : SID) (rq : github_com.hashicorp.raft.TimeoutNowRequest) (c : SID) (r : Nat),
      github_com.hashicorp.raft.gprot.isSrv tc.γ j -∗ tnReq rq c -∗ ⌜c = tc.i ∧ j ≠ tc.i⌝ -∗
      (∃ T : Nat, tc.rc.hk.elect.led tc.i T) -∗
      emitStep tc.sc (evSendV go!"timeoutnow" (nameV j) {}) r
        (fun r' => iprop(tc.sc.R r' ∗ (wa j).req (.tn c)))) ∗
    (□ ∀ (j : SID) (c : SID),
      github_com.hashicorp.raft.gprot.isSrv tc.γ j -∗ (∃ γo : SpscNames, (wa j).resp (.tn c) γo true 0) -∗ ∀ r : Nat,
      emitStep tc.sc (evReturnV go!"timeoutnow" (nameV j) {} {}) r (fun r' => tc.sc.R r')) ∗
    (□ ∀ (j : SID) (r : Nat),
      github_com.hashicorp.raft.gprot.isSrv tc.γ j -∗
      emitStep tc.sc (evFailV go!"timeoutnow" (nameV j) {}) r (fun r' => tc.sc.R r')))

/-- **The outgoing calls' laws** (the caller's steps): the role report before each call (`syncLaw`), and
each kind's reports. -/
def txLaws (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : IProp GF :=
  iprop(syncLaw tc ∗ aeLaw tc wa ∗ rvLaw tc wa ∗ pvLaw tc wa ∗ tnLaw tc wa)

instance txLaws_persistent (tc : TracerCtx GF) (wa : SID → ChanAnn GF) :
    Persistent (txLaws (GF := GF) tc wa) := by
  unfold txLaws syncLaw aeLaw rvLaw pvLaw tnLaw; infer_instance

end transport

/-! ## A non-blocking receive on a bag channel

(A local workaround: Perennial's `Chan/Idioms/Bag.lean` has the blocking receive's atomic update,
`bag_recv_au`, but none for a `select` with a `default`; proposed as a Perennial lemma,
`notes/perennial-changes.md`.) -/

section bag
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable {V : Type} [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V] {t : go.GoType}
  [IntoValTyped (GF := GF) V t]

/-- **A non-blocking receive on a bag**: a value sent is received with its resource; otherwise the
not-ready resource `Pnr` is kept. -/
theorem bag_nb_recv_au_alt (γ : ChanNames) (ch : Loc) (P : V → IProp GF) (Φ : V → Bool → IProp GF)
    (Pnr : IProp GF) :
    ⊢ £ 1 -∗ isChanBag γ ch P -∗ ((▷ ∀ v, P v -∗ Φ v true) ∧ Pnr) -∗ nonblockingRecvAuAlt γ V Φ Pnr := by
  rw [isChanBag_unseal]; unfold isChanBagDef nonblockingRecvAuAlt
  iintro Hlc ⟨#Hch, #Hinv⟩ HΦ
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑nroot) $$ Hlc Hi with Hi
  unfold chanBagInv
  icases Hi with ⟨%s, Hoc0, Hi⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists s
  iframe Hoc0
  rcases s with (_ | ⟨v0, buff'⟩) | _ | v | _ | v | _ | (_ | ⟨v0, drain'⟩)
  all_goals dsimp only
  case Buffered.cons =>
    iintro Hoc
    icases BigSepL.bigSepL_cons.1 $$ Hi with ⟨HP, Hi⟩
    imod Hmask with -
    imod Hclose $$ [Hoc Hi] with -
    · inext; iexists .Buffered buff'; iframe
    imodintro
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ HP
  case SndPending =>
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc] with -
    · inext; iexists .RcvCommit; iframe
    imodintro
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ Hi
  case Closed.nil => iexfalso; iexact Hi
  case Closed.cons => iexfalso; iexact Hi
  all_goals
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc Hi] with -
    · inext; iexists _; iframe
    imodintro
    icases HΦ with ⟨-, HΦ⟩
    iexact HΦ


/-- (helper fl, C1) **A non-blocking receive on a single-producer channel** that is never closed (`R` false):
a value sent is received with its resource, the consumer's token moving past it; otherwise the not-ready
resource `Pnr` (made from the consumer's token, which it keeps). -/
theorem spsc_nb_recv_au_alt (γ : SpscNames) (ch : Loc) (P : Int → V → IProp GF) (received : List V)
    (Φ : V → Bool → IProp GF) (Pnr : IProp GF) :
    ⊢ £ 1 -∗ isSpsc γ ch P (fun _ => iprop(False)) -∗ spscConsumer γ received -∗
      ((▷ ∀ v, P received.length v -∗ spscConsumer γ (received ++ [v]) -∗ Φ v true) ∧
        (spscConsumer γ received -∗ Pnr)) -∗
      nonblockingRecvAuAlt γ.chanName V Φ Pnr := by
  unfold isSpsc nonblockingRecvAuAlt
  iintro Hlc ⟨#Hchan, #Hinv⟩ Hcons HΦ
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑nroot) $$ Hlc Hi with Hi
  icases spscInv_elim _ _ _ $$ Hi with ⟨%s, %sent, %recv, Hch, HsentI, HrecvI, %Hrel, Hm⟩
  ihave %Heq := (show spscConsumer (GF := GF) γ received ∗ dghostVar γ.spscRecvName (DFrac.own (1 : Qp).half) recv ⊢
      ⌜received = recv⌝ by unfold spscConsumer; iintro ⟨H1, H2⟩; iapply dghostVar_agree $$ H1 H2) $$ [Hcons HrecvI]
  · iframe Hcons HrecvI
  subst Heq
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists s
  iframe Hch
  cases s with
  | Buffered b =>
    cases b with
    | nil =>
      dsimp only
      iintro Hoc
      imod Hmask with -
      imod Hclose $$ [Hoc HsentI HrecvI Hm] with -
      · inext
        iapply spscInv_intro γ P _ (.Buffered []) sent received Hrel $$ Hoc HsentI HrecvI Hm
      imodintro
      icases HΦ with ⟨-, HΦ⟩
      iapply HΦ $$ Hcons
    | cons v rest =>
      dsimp only
      iintro Hoc
      unfold spscConsumer
      imod dghostVar_update_halves (received ++ [v]) _ _ _ $$ Hcons HrecvI with ⟨Hcons, HrecvI⟩
      simp only [spscInvMatch]
      icases (spsc_pop P received v rest).1 $$ Hm with ⟨HPv, Hrest⟩
      imod Hmask with -
      imod Hclose $$ [Hoc HsentI HrecvI Hrest] with -
      · inext
        iapply spscInv_intro γ P _ (.Buffered rest) sent (received ++ [v]) (by simp [Hrel, inflight])
          $$ Hoc HsentI HrecvI
        simp only [spscInvMatch]
        iexact Hrest
      imodintro
      icases HΦ with ⟨HΦ, -⟩
      iapply HΦ $$ HPv Hcons
  | SndPending v =>
    dsimp only
    iintro Hoc
    unfold spscConsumer
    imod dghostVar_update_halves (received ++ [v]) _ _ _ $$ Hcons HrecvI with ⟨Hcons, HrecvI⟩
    simp only [spscInvMatch]
    imod Hmask with -
    imod Hclose $$ [Hoc HsentI HrecvI] with -
    · inext
      iapply spscInv_intro γ P _ .RcvCommit sent (received ++ [v]) (by simpa [inflight] using Hrel)
        $$ Hoc HsentI HrecvI
      simp only [spscInvMatch]
      itrivial
    imodintro
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ Hm Hcons
  | Closed d =>
    simp only [spscInvMatch]
    cases d with
    | nil =>
      icases Hm with ⟨-, (HF | Hc2)⟩
      · iexfalso; iexact HF
      · iexfalso
        unfold spscConsumer
        iapply dghostVar_three_halves $$ Hcons HrecvI Hc2
    | cons v rest =>
      icases Hm with ⟨-, -, (HF | Hc2)⟩
      · iexfalso; iexact HF
      · iexfalso
        unfold spscConsumer
        iapply dghostVar_three_halves $$ Hcons HrecvI Hc2
  | _ =>
    dsimp only
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc HsentI HrecvI Hm] with -
    · inext
      iapply spscInv_intro γ P _ _ sent received Hrel $$ Hoc HsentI HrecvI Hm
    imodintro
    icases HΦ with ⟨-, HΦ⟩
    iapply HΦ $$ Hcons

/-- (#68 H2b, helper rxa) A single-producer channel made over a channel of capacity 1 is buffered (its names'
capacity is the channel's: both read the channel's `cap` field). -/
theorem spsc_cap_of (ch : Loc) (γ : ChanNames) (γs : SpscNames) (P : Int → V → IProp GF) (R : List V → IProp GF)
    (h : γ.chanCap = W64 1) :
    isChan ch γ V ∗ isSpsc γs ch P R ⊢ ⌜0 < sint.Z γs.chanName.chanCap⌝ := by
  unfold isSpsc
  rw [isChan_unseal]; unfold isChanDef
  iintro ⟨⟨%m1, #Hc1, -⟩, ⟨%m2, #Hc2, -⟩, -⟩
  ihave %he := typedPointsto_agree_wand _ _ _ _ _ $$ Hc1 Hc2
  ipureintro
  rw [← he, h]; decide

/-- (#68 H2b, helper rxa) **A non-blocking receive on a buffered single-producer channel, its one value sent**
(the producer's token at `[r]` in hand, nothing received yet): it is ready. Not ready would mean nothing in the
buffer (sent = received = `[]`, against the token) or an unbuffered state (against the capacity), and the
channel is never closed (`R` false; a closed one would park a third half of the sent record). -/
theorem spsc_nb_recv_au_sent (γ : SpscNames) (ch : Loc) (P : Int → V → IProp GF) (r : V)
    (Φ : V → Bool → IProp GF) (Pnr : IProp GF) (hcap : 0 < sint.Z γ.chanName.chanCap) :
    ⊢ £ 1 -∗ isSpsc γ ch P (fun _ => iprop(False)) -∗ spscConsumer γ ([] : List V) -∗ spscProducer γ [r] -∗
      (▷ ∀ v, P 0 v -∗ spscConsumer γ [v] -∗ spscProducer γ [r] -∗ Φ v true) -∗
      nonblockingRecvAuAlt γ.chanName V Φ Pnr := by
  unfold isSpsc nonblockingRecvAuAlt
  iintro Hlc ⟨#Hchan, #Hinv⟩ Hcons Hprod HΦ
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑nroot) $$ Hlc Hi with Hi
  icases spscInv_elim _ _ _ $$ Hi with ⟨%s, %sent, %recv, Hch, HsentI, HrecvI, %Hrel, Hm⟩
  ihave %Heq := (show spscConsumer (GF := GF) γ ([] : List V) ∗ dghostVar γ.spscRecvName (DFrac.own (1 : Qp).half) recv ⊢
      ⌜([] : List V) = recv⌝ by unfold spscConsumer; iintro ⟨H1, H2⟩; iapply dghostVar_agree $$ H1 H2) $$ [Hcons HrecvI]
  · iframe Hcons HrecvI
  subst Heq
  ihave %Hs := (show spscProducer (GF := GF) γ [r] ∗ dghostVar γ.spscSentName (DFrac.own (1 : Qp).half) sent ⊢
      ⌜[r] = sent⌝ by unfold spscProducer; iintro ⟨H1, H2⟩; iapply dghostVar_agree $$ H1 H2) $$ [Hprod HsentI]
  · iframe Hprod HsentI
  subst Hs
  ihave %Hcv := ownChan_cap_valid _ _ _ $$ Hch
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists s
  iframe Hch
  cases s with
  | Buffered b =>
    cases b with
    | nil => simp [inflight] at Hrel
    | cons v rest =>
      dsimp only
      iintro Hoc
      unfold spscConsumer
      imod dghostVar_update_halves [v] _ _ _ $$ Hcons HrecvI with ⟨Hcons, HrecvI⟩
      simp only [spscInvMatch]
      icases (spsc_pop P [] v rest).1 $$ Hm with ⟨HPv, Hrest⟩
      imod Hmask with -
      imod Hclose $$ [Hoc HsentI HrecvI Hrest] with -
      · inext
        iapply spscInv_intro γ P _ (.Buffered rest) [r] [v] (by simp [Hrel, inflight])
          $$ Hoc HsentI HrecvI
        simp only [spscInvMatch, List.nil_append]
        iexact Hrest
      imodintro
      iapply HΦ $$ HPv Hcons Hprod
  | Closed d =>
    simp only [spscInvMatch]
    cases d with
    | nil =>
      icases Hm with ⟨Hp2, -⟩
      iexfalso
      unfold spscProducer
      iapply dghostVar_three_halves $$ Hprod HsentI Hp2
    | cons v rest =>
      icases Hm with ⟨-, Hp2, -⟩
      iexfalso
      unfold spscProducer
      iapply dghostVar_three_halves $$ Hprod HsentI Hp2
  | _ => all_goals (simp only [ChanCapValid] at Hcv; omega)

/-- (helper rxc, step 3b) **The flusher's receive**: with `D` the select may find nothing (`Pnr`, `D` kept); with
the producer's token at an answer sent (`K r` kept beside it), it is ready (`spsc_nb_recv_au_sent`). -/
theorem spsc_nb_recv_au_flush (γ : SpscNames) (ch : Loc) (P : Int → V → IProp GF) (D : IProp GF)
    (K : V → IProp GF) (Φ : V → Bool → IProp GF) (Pnr : IProp GF) (hcap : 0 < sint.Z γ.chanName.chanCap) :
    ⊢ £ 1 -∗ isSpsc γ ch P (fun _ => iprop(False)) -∗ spscConsumer γ ([] : List V) -∗
      (D ∨ ∃ r, spscProducer γ [r] ∗ K r) -∗
      ((▷ ∀ v, P 0 v -∗ spscConsumer γ [v] -∗ (D ∨ ∃ r, spscProducer γ [r] ∗ K r) -∗ Φ v true) ∧
        (spscConsumer γ ([] : List V) -∗ D -∗ Pnr)) -∗
      nonblockingRecvAuAlt γ.chanName V Φ Pnr := by
  iintro Hlc #Hin Hcons (HD | ⟨%r, Hpr, HK⟩) HΦ
  · iapply spsc_nb_recv_au_alt γ ch P [] Φ Pnr $$ Hlc Hin Hcons
    isplit
    · icases HΦ with ⟨HΦ, -⟩
      inext
      iintro %v Hv Hc
      simp only [List.nil_append, List.length_nil]
      iapply HΦ $$ %v Hv Hc
      ileft; iexact HD
    · icases HΦ with ⟨-, HΦ⟩
      iintro Hc
      iapply HΦ $$ Hc HD
  · icases HΦ with ⟨HΦ, -⟩
    iapply spsc_nb_recv_au_sent γ ch P r Φ Pnr hcap $$ Hlc Hin Hcons Hpr
    inext
    iintro %v Hv Hc Hpr
    iapply HΦ $$ %v Hv Hc
    iright
    iexists r
    iframe Hpr HK

end bag

end HraftTrace
end EtcdGrove
end Perennial
