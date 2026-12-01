/-
Lean-first (no Rocq counterpart).

# #68 H2b: the outgoing calls' laws for the deployment (helper sr, 2026-11-30)

The transport laws of `tracer/TxDefs.lean` (`aeLaw`, `rvLaw`, `pvLaw`, `tnLaw`: each kind's `rpc.send`, `rpc.return`
and `rpc.fail` reports) for the deployment's sink over the tracer's per-node invariant (`antSCV`, `antRV`,
`TracerInv.lean`) and **the deployment's wire** `antWa` (what a request and a response carry between the
servers' tracers, through the kit transport's annotations):

* a request: an append's copy ticket (`cpAnn`) and its sender's term token; a vote request's sender's term
  token and vote fact; a TimeoutNow's fact (minted by its send); nothing for a pre-vote;
* a response: raft's response annotation (`respAnn` of the tracer's hooks, `tracerHooks`: the responder's grant,
  pre-grant or ack fact, and its term token where raft asks for one).

Proved here (no axiom, no `sorry`):
* `antV_keep`: **a report that leaves the view as it is** (sends, returns, fails), from its acceptance at
  every view (`AccOkC`), over `antV_reportKeep`;
* `ant_tnReturn`, `ant_pvReturn`: the TimeoutNow's and pre-vote's `rpc.return` (`sim_returnFree`), at any wire
  whose responses give raft's annotation (`antWa_resp`); **no hypothesis**;
* `ant_failLawsV`: the four `rpc.fail` laws over `antSCV` (helper dl's `ant_failLaws` was over `antR`);
* `ant_rvReturn`, `ant_rvSend`, `ant_pvSend`, `ant_tnSend`: the other vote, pre-vote and TimeoutNow reports,
  over raft's transport premises (helpers ev, la; helper tn: `TnSendH` replaced by the `TimeoutNow` premises, the
  sender's own request to another server, the sender observed as leader, `hk.elect.led`, the deployment's
  `Tok.leader`) and `RvRetH` (proved, `antRvRetH`);
* `ant_rvLaw`, `ant_pvLaw`, `ant_tnLaw`: the three laws whole.

**Not here** (`notes/hraft-antithesis-h2-refinement.md` §8, "Helper sr"): `aeLaw` (its return step must give
raft's `aeFail` under `noSnap`, which the kit transport's AppendEntries answer does not carry; its send step
needs the commit's record `Tok.recd`), `rxLaws` (the reply obligations), `applyLaw`, `bootLaw`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerInv
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Proto.Hooks

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open Iris Iris.BI HraftCheck HraftSim HraftCollect HraftTrace
open github_com.hashicorp.raft github_com.hashicorp.raft.proto

/-! ## The deployment's wire -/

section wire
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- (#68 H2b, helper hh) **What an append to `j` carries for its reply's report** (the sender's, at its `rpc.send`):
the sender's leadership of the request's term (its report's token, and raft's `leaderIs`), the request's previous
entry against `j`'s own leader commits (`aePrev` under `noSnap`, rb's finding 2, which `lateCommit_or_covered` reads), and
the sender is not `j`. -/
def antWaAe (γ : AntNames) (γg : gprot.GNames) (j snd : SID) (T prev : Nat) (ents : RLog) (lci : Nat) : IProp GF :=
  iprop(tokF γ (.leader (nameOf snd) (T : Int)) ∗ gprot.leaderIs γg T snd ∗ aePrev γg true j T prev ents lci ∗
    ⌜snd ≠ j⌝)

instance antWaAe_persistent γ γg j snd T prev ents lci :
    Persistent (antWaAe (GF := GF) γ γg j snd T prev ents lci) := by
  unfold antWaAe; infer_instance

/-- **What a request to `j` carries on the deployment's wire**: an append its copy ticket (`cpAnn`) and its
sender's term token (helper hj: and leadership token, and the sender not `j`: §12.2 P-2); a vote request its sender's term token and vote fact; a TimeoutNow its fact; an install
its sender's term token (never sent: no snapshot); (helper hh) a vote request its last index below `2^63` (the sender's
`rvOwn`, which the reply's report needs); (helper ho: P1/P2) a pre-vote its sender a server, not `j` (the sender's
premise: its own request, to another server). Raft's request annotations (`reqAnn`)
are made from them at the delivery. -/
def antWaReq (γ : AntNames) (γg : gprot.GNames) (j : SID) : NetMsg → IProp GF
  | .ae snd T prev pt ents lci =>
      iprop(cpAnn γ j (.ae snd T prev pt ents lci) ∗ tokF γ (.term (nameOf snd) (T : Int)) ∗ ⌜snd.length ≤ 64⌝ ∗
        antWaAe γ γg j snd T prev ents lci)
  | .rv c T li lt => iprop(tokF γ (.term (nameOf c) (T : Int)) ∗ tokF γ (.fact (voteFactOf c T li lt)) ∗
      ⌜li < 2 ^ 63⌝)
  | .pv c _ _ _ _ => iprop(gprot.isSrv γg c ∗ ⌜c ≠ j⌝)
  | .tn c => iprop(tokF γ (.fact (tnFact c j)) ∗ ⌜c.length ≤ 64⌝)
  | .is snd T _ _ => tokF γ (.term (nameOf snd) (T : Int))

/-- **What `j`'s response carries on the deployment's wire**: raft's response annotation over the tracer's
hooks (`respAnn (tracerHooks …)`, `antWa_resp`). -/
def antWaResp (γ : AntNames) (j : SID) (m : NetMsg) (ok : Bool) (rt : Nat) : IProp GF :=
  match m with
  | .rv _ _ _ _ => iprop(tokF γ (.term (nameOf j) (rt : Int)) ∗ respTok γ j m ok)
  | .pv _ T _ _ _ => iprop((⌜rt = T⌝ ∨ tokF γ (.term (nameOf j) (rt : Int))) ∗ respTok γ j m ok)
  | _ => respTok γ j m ok

/-- **The deployment's wire** (`SrvT.wa`, `LawCh.wa`): `antWaReq`, `antWaResp`, and the responders' `noSnap`. -/
def antWa (γ : AntNames) (γg : gprot.GNames) (j : SID) : ChanAnn GF :=
  ⟨antWaReq γ γg j, fun m _ ok rt => antWaResp γ j m ok rt, true, fun _ _ => iprop(True), fun _ _ => iprop(True),
    fun _ => iprop(True), True⟩

/-- (#68 H2b, helper fm) The wire carries nothing about the response channel. -/
theorem antWa_ch (γ : AntNames) (γg : gprot.GNames) (j : SID) : ∀ m γc, ⊢ (antWa (GF := GF) γ γg j).ch m γc := by
  intro m γc
  simp only [antWa]
  iintro
  itrivial

/-- (#68 H2b, helper hc: F1) The wire's error answers give nothing back. -/
theorem antWa_back (γ : AntNames) (γg : gprot.GNames) (j : SID) : ∀ m γc, ⊢ (antWa (GF := GF) γ γg j).back m γc := by
  intro m γc
  simp only [antWa]
  iintro
  itrivial

/-- The wire's response is raft's response annotation, for any hooks whose network part is the tracer's. -/
theorem antWa_resp (γ : AntNames) (γg : gprot.GNames) (hk : RaftHooks GF) (req flight : SID → NetMsg → IProp GF)
    (done : SID → NetMsg → SpscNames → Bool → Nat → IProp GF)
    {chan : SID → NetMsg → SpscNames → IProp GF} {tie tieC : SID → GName → IProp GF} (hnet : hk.net = (tracerHooks γ req flight done chan tie tieC).net)
    (j : SID) (m : NetMsg) (ok : Bool) (rt : Nat) :
    (∃ γc : SpscNames, (antWa γ γg j).resp m γc ok rt) ⊢ respAnn hk j m ok rt := by
  unfold respAnn
  rw [hnet]
  rcases m with _ | _ | _ | _ | _ <;> (simp only [antWa, antWaResp, tracerHooks]; iintro ⟨%γc, H⟩; iexact H)

end wire

/-! ## Pure facts -/

section pure
variable [GooseExts]

theorem nameV_eq (j : SID) : nameV j = nameOf j := rfl

theorem sint_nat (x : w64) (h : uint.nat x < 2 ^ 63) : sint.Z x = ((uint.nat x : Nat) : Int) := by
  word

theorem pvReqV_eq (rq : RequestPreVoteRequest) (h1 : uint.nat rq.Term' < 2 ^ 63)
    (h2 : uint.nat rq.LastLogIndex' < 2 ^ 63) (h3 : uint.nat rq.LastLogTerm' < 2 ^ 63) :
    pvReqV rq = rvReqOf (uint.nat rq.Term') (uint.nat rq.LastLogIndex') (uint.nat rq.LastLogTerm') := by
  unfold pvReqV rvReqOf
  rw [sint_nat _ h1, sint_nat _ h2, sint_nat _ h3]

theorem rvReqV_eq (rq : RequestVoteRequest) (h1 : uint.nat rq.Term' < 2 ^ 63)
    (h2 : uint.nat rq.LastLogIndex' < 2 ^ 63) (h3 : uint.nat rq.LastLogTerm' < 2 ^ 63) :
    rvReqV rq = rvReqOf (uint.nat rq.Term') (uint.nat rq.LastLogIndex') (uint.nat rq.LastLogTerm') := by
  unfold rvReqV rvReqOf
  rw [sint_nat _ h1, sint_nat _ h2, sint_nat _ h3]

theorem voteRespV_eq (t : w64) (g : Bool) (h : uint.nat t < 2 ^ 63) :
    voteRespV t g = rvRespOf (uint.nat t) g := by
  unfold voteRespV rvRespOf
  rw [sint_nat _ h]

/-- **rpc.return, unguarded** (`sim_returnFree.law`): a pre-vote's or TimeoutNow's return, a refused vote, a
failed append. -/
theorem accOk_returnFree (h : sim_returnFree.law) (cfg : HraftCheck.Config) (i : SID) (v : NodeV) (kind peer : Str)
    (req : Req) (resp : Resp)
    (hk : kind = go!"prevote" ∨ kind = go!"timeoutnow" ∨ (kind = go!"vote" ∧ ∃ rt, resp = rvRespOf rt false) ∨
      ((kind = go!"append" ∨ kind = go!"heartbeat") ∧ ∃ rt, resp = aeRespOf rt false)) :
    AccOk cfg i v (atNode (nameOf i) (evReturn kind peer req resp)) v [] [] (fun _ => True) := by
  intro S σ V hS hP hR hi hV _ _
  subst hV
  obtain ⟨S', hT, hS'⟩ := h cfg S σ V i kind peer req resp hS hP hi hk
  exact ⟨S', hT, by rw [upd_self]; exact hS', by simp⟩

/-- No ticket fits a report that is no append request's send or reply (and no snapshot's), a send included. -/
theorem cpOk_noAE {ev : Event} (hk : ev.kind ≠ go!"snapshot") (ha : ev.kind ≠ go!"append")
    (hh : ev.kind ≠ go!"heartbeat") (hr : ev.e ≠ go!"rpc.reply") : CpOk ev cpNone :=
  ⟨hk, fun _ _ => ⟨fun h => by rcases h.2.1 with h1 | h1; exact absurd h1 ha; exact absurd h1 hh,
    fun h => by cases h⟩, fun _ _ h => absurd h.1 hr⟩

theorem aStableT_true (i : SID) (v : NodeV) : AStableT i v (fun _ => True) :=
  fun _ _ _ _ _ _ => trivial

theorem aStableT_srv (i j : SID) (v : NodeV) : AStableT i v (fun σ => j ∈ σ.srvs) := by
  intro σ σ' h hg _ _
  show j ∈ σ'.srvs
  rw [hg.1]; exact h

end pure

/-! ## Sizes -/

section sizes
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **An `rpc.return` report fits** (as `repFits_fail`). -/
theorem repFits_ret (sc : SinkCtx GF) (r : Nat) (kind peer : Str) (rq : Req) (rs : Resp)
    (hn : sc.name.length ≤ 68) (hk : kind.length ≤ 16) (hp : peer.length ≤ 68)
    (hq : logN rq.entries ≤ 9 + 1072 * 64) :
    repFits (repOf sc r (evReturnV kind peer rq rs)) := by
  apply repFits_name sc r _ rfl
  have he : (go!"rpc.return" : List w8).length ≤ 16 := by decide
  have := evBoundN_rpc (evReturnV kind peer rq rs) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ he
  rw [show (evReturnV kind peer rq rs).kind = kind from rfl, show (evReturnV kind peer rq rs).peer = peer from rfl,
    show (evReturnV kind peer rq rs).req = rq from rfl, show (evReturnV kind peer rq rs).node = [] from rfl] at this
  simp only [List.length_nil] at this
  omega

/-- **An `rpc.send` report fits** (as `repFits_fail`). -/
theorem repFits_send (sc : SinkCtx GF) (r : Nat) (kind peer : Str) (rq : Req)
    (hn : sc.name.length ≤ 68) (hk : kind.length ≤ 16) (hp : peer.length ≤ 68)
    (hq : logN rq.entries ≤ 9 + 1072 * 64) :
    repFits (repOf sc r (evSendV kind peer rq)) := by
  apply repFits_name sc r _ rfl
  have he : (go!"rpc.send" : List w8).length ≤ 16 := by decide
  have := evBoundN_rpc (evSendV kind peer rq) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ he
  rw [show (evSendV kind peer rq).kind = kind from rfl, show (evSendV kind peer rq).peer = peer from rfl,
    show (evSendV kind peer rq).req = rq from rfl, show (evSendV kind peer rq).node = [] from rfl] at this
  simp only [List.length_nil] at this
  omega

theorem antSCV_name (ac : AntCtx GF) (hsz : AntSizes ac) (γa γr : SID → GName) (k : Nat) (i : SID)
    (hik : ac.ids[k]? = some i) : (antSCV ac γa γr k i).name.length ≤ 68 := by
  show (nameOf i).length ≤ 68
  have := nameOf_len i
  have := hsz.2.1 i (List.mem_of_getElem? hik)
  omega

theorem rvReqOf_entries (T li lt : Nat) : logN (rvReqOf T li lt).entries ≤ 9 + 1072 * 64 := by
  simp [rvReqOf, logN]

theorem empty_entries : logN ({} : Req).entries ≤ 9 + 1072 * 64 := by
  simp [logN]

end sizes

/-! ## A report that keeps the view -/

section keep
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- **A report that leaves the view as it is** (an `rpc.send`, `rpc.return` or `rpc.fail`), over the report
state `antRV`: its acceptance at every view (`hacc`), its stable premise, its tickets, and from the caller's
resources `P` (`hP`) a lower bound of raft's state with the premise, the token premises, the deposited ticket,
and what the caller keeps once the minted tokens are in (`Post`). -/
theorem antV_keep (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (ev : Event) (hboot : ev.e ≠ go!"boot") (toks nt : List Tok) (A : PState → Prop) (c : CpIO)
    (hacc : ∀ v, AccOkC ac.cfg i v (atNode (nameOf i) ev) v toks nt A c.1) (hst : ∀ v, AStableT i v A)
    (hcp : CpOk (atNode (nameOf i) ev) c) (P Post : IProp GF)
    (hP : P ⊢ |={⊤}=> ∃ σ1 : PState, ⌜A σ1⌝ ∗ tokSet ac.γ toks ∗ cpTkO ac.γ c.1 ∗ gprot.psLb ac.γg σ1 ∗
      (tokSet ac.γ nt -∗ cpOut ac.γ c -∗ Post))
    (r : Nat) (hfit : repFits (repOf (antSCV ac γa γr k i) (r + 1) ev)) (Q : Nat → IProp GF) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ P ∗ (∀ r' : Nat, antRV ac γa γr i r' -∗ Post ={⊤}=∗ Q r') ⊢
    emitStep (antSCV ac γa γr k i) ev r Q := by
  apply antV_reportKeep ac simLaws.sync hL hE' γa γr k i hik hk ev (fun v => v) hboot P Post ?_ r hfit Q
  intro v
  dsimp only
  iintro ⟨%hann, Hrole, #Hvt, HP⟩
  imod hP $$ HP with ⟨%σ1, %hA, #Hts, Hc, #Hlb, Hk⟩
  imodintro
  iexists toks, nt, A, c, σ1
  iframe Hts Hc Hlb
  isplitr
  · ipureintro; exact ⟨hacc v, hst v, hA, hcp, rfl⟩
  iintro Hnt Hout
  iframe Hrole Hvt
  isplitr
  · ipureintro; exact hann
  iapply Hk $$ Hnt Hout

/-- A report's step whose premises are shown under an update (`emitStep_pre` for any resource). -/
theorem emitStep_preI (sc : SinkCtx GF) (ev : Event) (r : Nat) (Q : Nat → IProp GF) (R : IProp GF) :
    (|={⊤}=> R) ∗ (R -∗ emitStep sc ev r Q) ⊢ emitStep sc ev r Q := by
  iintro ⟨Hp, Hk⟩
  iunfold emitStep
  iintro HR Hrc
  imod Hp with Hr
  ihave Hs := Hk $$ Hr
  iunfold emitStep at Hs
  iapply Hs $$ HR Hrc

/-- A lower bound of raft's state, with `j` among its servers. -/
theorem psLb_srv (γ : gprot.GNames) (j : SID) :
    gprot.Inv (GF := GF) γ ∗ gprot.isSrv γ j ⊢ |={⊤}=> ∃ σ1 : PState, ⌜j ∈ σ1.srvs⌝ ∗ gprot.psLb γ σ1 := by
  iintro ⟨#Hg, #Hj⟩
  imod gprot.isSrv_mem γ ⊤ CoPset.subseteq_top j $$ [Hg Hj] with %h
  · iframe Hg Hj
  imod gprot.psLb_get ⊤ CoPset.subseteq_top γ $$ Hg with ⟨%σ1, %hg, #Hlb⟩
  imodintro
  iexists σ1
  iframe Hlb
  ipureintro
  rw [hg.2.1]; exact h

theorem tokSet_one (γ : AntNames) (t : Tok) : tokF (GF := GF) γ t ⊢ tokSet γ [t] := by
  iintro #H
  iapply tokSet_cons
  iframe H
  iapply tokSet_nil

/-- **A report that keeps the view, accepted without premises** (`toks = nt = []`, `A = True`, no ticket). -/
theorem antV_keepFree (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (ev : Event) (hboot : ev.e ≠ go!"boot")
    (hacc : ∀ v, AccOk ac.cfg i v (atNode (nameOf i) ev) v [] [] (fun _ => True))
    (hcp : CpOk (atNode (nameOf i) ev) cpNone) (P Post : IProp GF) (hP : P ⊢ |={⊤}=> Post)
    (r : Nat) (hfit : repFits (repOf (antSCV ac γa γr k i) (r + 1) ev)) (Q : Nat → IProp GF) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ P ∗ (∀ r' : Nat, antRV ac γa γr i r' -∗ Post ={⊤}=∗ Q r') ⊢
    emitStep (antSCV ac γa γr k i) ev r Q := by
  have hP' : iprop(gprot.Inv ac.γg ∗ P) ⊢ |={⊤}=> ∃ σ1 : PState, ⌜(fun _ => True) σ1⌝ ∗ tokSet ac.γ [] ∗
      cpTkO ac.γ cpNone.1 ∗ gprot.psLb ac.γg σ1 ∗ (tokSet ac.γ [] -∗ cpOut ac.γ cpNone -∗ Post) := by
    iintro ⟨#Hg, HP⟩
    imod hP $$ HP with HPo
    imod gprot.psLb_get ⊤ CoPset.subseteq_top ac.γg $$ Hg with ⟨%σ1, -, #Hlb⟩
    imodintro
    iexists σ1
    iframe Hlb
    isplitr
    · iapply tokSet_nil
    isplitr
    · simp only [cpNone, cpTkO]; itrivial
    iintro - -
    iexact HPo
  iintro ⟨#Hinv, #Hg, #Hrd, HP, Hk⟩
  iapply antV_keep ac hL hE' γa γr k i hik hk ev hboot [] [] (fun _ => True) cpNone (fun v => (hacc v).c _)
    (fun v => aStableT_true i v) hcp iprop(gprot.Inv ac.γg ∗ P) Post hP' r hfit Q
  iframe Hinv Hg Hrd HP Hk

/-- **A report that keeps the view, with token premises** (no ticket): the premise `A` from `PA` (`hA`), the
token premises held (`tokSet toks`), and the caller's `Post` from the minted tokens and `P` (`hP`). -/
theorem antV_keepT (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (ev : Event) (hboot : ev.e ≠ go!"boot") (toks nt : List Tok) (A : PState → Prop)
    (hacc : ∀ v, AccOk ac.cfg i v (atNode (nameOf i) ev) v toks nt A) (hst : ∀ v, AStableT i v A)
    (hcp : CpOk (atNode (nameOf i) ev) cpNone) (PA P Post : IProp GF)
    (hA : PA ⊢ |={⊤}=> ∃ σ1 : PState, ⌜A σ1⌝ ∗ gprot.psLb ac.γg σ1 ∗ tokSet ac.γ toks)
    (hP : tokSet ac.γ nt ∗ P ⊢ |={⊤}=> Post)
    (r : Nat) (hfit : repFits (repOf (antSCV ac γa γr k i) (r + 1) ev)) (Q : Nat → IProp GF) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ PA ∗ P ∗
      (∀ r' : Nat, antRV ac γa γr i r' -∗ Post ={⊤}=∗ Q r') ⊢
    emitStep (antSCV ac γa γr k i) ev r Q := by
  have hP' : iprop(PA ∗ P) ⊢ |={⊤}=> ∃ σ1 : PState, ⌜A σ1⌝ ∗ tokSet ac.γ toks ∗
      cpTkO ac.γ cpNone.1 ∗ gprot.psLb ac.γg σ1 ∗ (tokSet ac.γ nt -∗ cpOut ac.γ cpNone -∗ |={⊤}=> Post) := by
    iintro ⟨HA, HP⟩
    imod hA $$ HA with ⟨%σ1, %hA1, #Hlb, #Hts⟩
    imodintro
    iexists σ1
    isplitr
    · ipureintro; exact hA1
    isplitr
    · iexact Hts
    isplitr
    · simp only [cpNone, cpTkO]; itrivial
    isplitr
    · iexact Hlb
    iintro #Hnt -
    iapply hP
    iframe Hnt HP
  iintro ⟨#Hinv, #Hg, #Hrd, HA, HP, Hk⟩
  iapply antV_keep ac hL hE' γa γr k i hik hk ev hboot toks nt A cpNone (fun v => (hacc v).c _) hst hcp
    iprop(PA ∗ P) iprop(|={⊤}=> Post) hP' r hfit Q
  iframe Hinv Hg Hrd HA HP
  iintro %r' HR HPo
  imod HPo with HPo
  iapply Hk $$ HR HPo

end keep

/-! ## The returns without premises -/

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- **A TimeoutNow's `rpc.return`** (`tnLaw`'s second part; `sim_returnFree`), at any wire. -/
theorem ant_tnReturn (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (hsz : AntSizes ac) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i) (hγ : tc.γ = ac.γg)
    (wa : SID → ChanAnn GF) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ⊢
      □ ∀ (j : SID) (c : SID),
        gprot.isSrv tc.γ j -∗ (∃ γo : SpscNames, (wa j).resp (.tn c) γo true 0) -∗ ∀ r : Nat,
        emitStep tc.sc (evReturnV go!"timeoutnow" (nameV j) {} {}) r (fun r' => tc.sc.R r') := by
  rw [hsc, hγ, antSCV_R]
  iintro #⟨Hinv, Hg, Hrd⟩ !> %j %c #Hj - %r
  iapply emitStep_pre _ _ _ _ (j.length ≤ 64)
  isplitl
  · iapply isSrv_len ac hsz j; iframe Hg Hj
  iintro %hj
  have hfit := repFits_ret (antSCV ac γa γr k i) (r + 1) go!"timeoutnow" (nameV j) {} {}
    (antSCV_name ac hsz γa γr k i hik) (by decide) (by have := nameV_len j; omega) empty_entries
  have hev : evReturnV go!"timeoutnow" (nameV j) {} {} = evReturn go!"timeoutnow" (nameOf j) {} {} := rfl
  rw [hev] at hfit ⊢
  iapply antV_keepFree ac hL hE' γa γr k i hik hk _ (by show go!"rpc.return" ≠ go!"boot"; decide)
    (fun v => accOk_returnFree simLaws.returnFree ac.cfg i v _ _ _ _ (Or.inr (Or.inl rfl)))
    (cpOk_none (by show (go!"timeoutnow" : Str) ≠ go!"snapshot"; decide)
      (by show (go!"rpc.return" : Str) ≠ go!"rpc.send"; decide)
      (by show (go!"rpc.return" : Str) ≠ go!"rpc.reply"; decide)) iprop(True) iprop(True)
    (by iintro -; imodintro; itrivial)
    r hfit
  iframe Hinv Hg Hrd
  isplitr
  · itrivial
  iintro %r' HR -
  imodintro
  iexact HR

/-- **A pre-vote's `rpc.return`** (`pvLaw`'s second part; `sim_returnFree`), at any wire whose responses give
raft's annotation (`hwr`; the deployment's, `antWa_resp`). -/
theorem ant_pvReturn (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (hsz : AntSizes ac) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i) (hγ : tc.γ = ac.γg)
    (wa : SID → ChanAnn GF) (hwr : ∀ j m ok rt, (∃ γo : SpscNames, (wa j).resp m γo ok rt) ⊢ respAnn tc.rc.hk j m ok rt) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ⊢
      □ ∀ (j : SID) (rq : RequestPreVoteRequest) (c : SID) (T li lt e : Nat) (rp : RequestPreVoteResponse),
        gprot.isSrv tc.γ j -∗ pvReq rq c T li lt -∗ pvResp tc.γ rp T -∗
        (∃ γo : SpscNames, (wa j).resp (.pv c T li lt e) γo rp.Granted' (uint.nat rp.Term')) -∗ ∀ r : Nat,
        emitStep tc.sc (evReturnV go!"prevote" (nameV j) (pvReqV rq) (voteRespV rp.Term' rp.Granted')) r
          (fun r' => iprop(tc.sc.R r' ∗ respAnn tc.rc.hk j (.pv c T li lt e) rp.Granted' (uint.nat rp.Term'))) := by
  rw [hsc, hγ, antSCV_R]
  iintro #⟨Hinv, Hg, Hrd⟩ !> %j %rq %c %T %li %lt %e %rp #Hj - - Hw %r
  iapply emitStep_pre _ _ _ _ (j.length ≤ 64)
  isplitl [Hj]
  · iapply isSrv_len ac hsz j; iframe Hg Hj
  iintro %hj
  have hfit := repFits_ret (antSCV ac γa γr k i) (r + 1) go!"prevote" (nameV j) (pvReqV rq)
    (voteRespV rp.Term' rp.Granted') (antSCV_name ac hsz γa γr k i hik) (by decide)
    (by have := nameV_len j; omega) (by simp [pvReqV, logN])
  have hev : evReturnV go!"prevote" (nameV j) (pvReqV rq) (voteRespV rp.Term' rp.Granted') =
      evReturn go!"prevote" (nameOf j) (pvReqV rq) (voteRespV rp.Term' rp.Granted') := rfl
  rw [hev] at hfit ⊢
  iapply antV_keepFree ac hL hE' γa γr k i hik hk _ (by show go!"rpc.return" ≠ go!"boot"; decide)
    (fun v => accOk_returnFree simLaws.returnFree ac.cfg i v _ _ _ _ (Or.inl rfl))
    (cpOk_none (by show (go!"prevote" : Str) ≠ go!"snapshot"; decide)
      (by show (go!"rpc.return" : Str) ≠ go!"rpc.send"; decide)
      (by show (go!"rpc.return" : Str) ≠ go!"rpc.reply"; decide)) ((∃ γo : SpscNames, (wa j).resp (.pv c T li lt e) γo rp.Granted' (uint.nat rp.Term')))
    (respAnn tc.rc.hk j (.pv c T li lt e) rp.Granted' (uint.nat rp.Term'))
    (by iintro H; imodintro; iapply hwr; iexact H) r hfit
  iframe Hinv Hg Hrd Hw
  iintro %r' HR Ha
  imodintro
  iframe HR Ha

/-! ## The fail laws over the per-node invariant -/

/-- **An `rpc.fail` report** over `antRV` (`sim_noStep.law`). -/
theorem ant_failStepV (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (kind peer : Str) (rq : Req) (hks : kind ≠ go!"snapshot") (r : Nat)
    (hfit : repFits (repOf (antSCV ac γa γr k i) (r + 1) (evFailV kind peer rq))) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ⊢
      emitStep (antSCV ac γa γr k i) (evFailV kind peer rq) r (fun r' => (antSCV ac γa γr k i).R r') := by
  iintro #⟨Hinv, Hg, Hrd⟩
  rw [antSCV_R]
  have hE : (evFailV kind peer rq).has &&& fE ≠ 0 := by
    show (fE ||| fKind ||| fPeer ||| fReq) &&& fE ≠ 0; decide
  have hK : (evFailV kind peer rq).has &&& fKind ≠ 0 := by
    show (fE ||| fKind ||| fPeer ||| fReq) &&& fKind ≠ 0; decide
  have he : (atNode (nameOf i) (evFailV kind peer rq)).e = go!"rpc.fail" := rfl
  iapply antV_keepFree ac hL hE' γa γr k i hik hk _ (by show go!"rpc.fail" ≠ go!"boot"; decide)
    (fun v => accOk_fail simLaws.noStep ac.cfg i v (evFailV kind peer rq) rfl hE rfl hK)
    (cpOk_none hks (by rw [he]; decide) (by rw [he]; decide)) iprop(True) iprop(True)
    (by iintro -; imodintro; itrivial) r hfit
  iframe Hinv Hg Hrd
  isplitr
  · itrivial
  iintro %r' HR -
  imodintro
  iexact HR

/-- **The four `rpc.fail` laws over the per-node invariant** (`antSCV`; helper dl's `ant_failLaws` over `antR`). -/
theorem ant_failLawsV (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (hsz : AntSizes ac) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i) (hγ : tc.γ = ac.γg) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ⊢
      (□ ∀ (j : SID) (rq : AppendEntriesRequest) (snd : SID)
          (T prev pt : Nat) (ents : RLog) (lci : Nat) (ss : Snap) (r : Nat),
        gprot.isSrv tc.γ j -∗ aeReq tc.γ rq snd T prev pt ents lci ss -∗
        emitStep tc.sc (evFailV (aeKindV rq) (nameV j) (aeReqV rq ents)) r (fun r' => tc.sc.R r')) ∗
      (□ ∀ (j : SID) (rq : RequestVoteRequest) (r : Nat),
        gprot.isSrv tc.γ j -∗
        emitStep tc.sc (evFailV go!"vote" (nameV j) (rvReqV rq)) r (fun r' => tc.sc.R r')) ∗
      (□ ∀ (j : SID) (rq : RequestPreVoteRequest) (r : Nat),
        gprot.isSrv tc.γ j -∗
        emitStep tc.sc (evFailV go!"prevote" (nameV j) (pvReqV rq)) r (fun r' => tc.sc.R r')) ∗
      (□ ∀ (j : SID) (r : Nat),
        gprot.isSrv tc.γ j -∗
        emitStep tc.sc (evFailV go!"timeoutnow" (nameV j) {}) r (fun r' => tc.sc.R r')) := by
  rw [hsc, hγ]
  iintro #⟨Hinv, Hg, Hrd⟩
  have hn := antSCV_name ac hsz γa γr k i hik
  have hpv : ∀ j : SID, j.length ≤ 64 → (nameV j).length ≤ 68 := fun j h => by have := nameV_len j; omega
  have hq0 : logN ([] : List HraftCheck.Entry) ≤ 9 + 1072 * 64 := by simp [logN]
  isplitr
  · iintro !> %j %rq %snd %T %prev %pt %ents %lci %ss %r #Hvj #Hrq
    iapply emitStep_pre _ _ _ _ (j.length ≤ 64 ∧ logN (HraftTrace.entsOf ents) ≤ 9 + 1072 * 64)
    isplitl
    · imod isSrv_len ac hsz j $$ [Hg Hvj] with %h1
      · iframe Hg Hvj
      imod aeReq_len ac hsz rq snd T prev pt ents lci ss $$ [Hg Hrq] with %h2
      · iframe Hg Hrq
      imodintro; ipureintro; exact ⟨h1, h2⟩
    iintro %h12
    obtain ⟨h1, h2⟩ := h12
    iapply ant_failStepV ac hL hE' γa γr k i hik hk _ _ _ (aeKindV_ne rq) r
      (repFits_fail _ _ _ _ _ hn (aeKindV_len rq) (hpv j h1) h2)
    iframe Hinv Hg Hrd
  isplitr
  · iintro !> %j %rq %r #Hvj
    iapply emitStep_pre _ _ _ _ (j.length ≤ 64)
    isplitl
    · iapply isSrv_len ac hsz j; iframe Hg Hvj
    iintro %h1
    iapply ant_failStepV ac hL hE' γa γr k i hik hk _ _ _ (by decide) r
      (repFits_fail _ _ _ _ _ hn (by decide) (hpv j h1) hq0)
    iframe Hinv Hg Hrd
  isplitr
  · iintro !> %j %rq %r #Hvj
    iapply emitStep_pre _ _ _ _ (j.length ≤ 64)
    isplitl
    · iapply isSrv_len ac hsz j; iframe Hg Hvj
    iintro %h1
    iapply ant_failStepV ac hL hE' γa γr k i hik hk _ _ _ (by decide) r
      (repFits_fail _ _ _ _ _ hn (by decide) (hpv j h1) hq0)
    iframe Hinv Hg Hrd
  · iintro !> %j %r #Hvj
    iapply emitStep_pre _ _ _ _ (j.length ≤ 64)
    isplitl
    · iapply isSrv_len ac hsz j; iframe Hg Hvj
    iintro %h1
    iapply ant_failStepV ac hL hE' γa γr k i hik hk _ _ _ (by decide) r
      (repFits_fail _ _ _ _ _ hn (by decide) (hpv j h1) hq0)
    iframe Hinv Hg Hrd

/-! ## The other vote, pre-vote and TimeoutNow reports, over hypotheses

What raft's transport contract and the role protocol (helper rp) do not export yet, as persistent hypotheses of
node `i` (each true of the Go code: raft sends its own requests, `getRPCHeader`'s `ID` and `electSelf`'s
`Candidate` are its `localID`; a term or index raft holds is below `2^63`, helper rw's item 5; a candidate's vote
request follows its election's `CurrentTerm` report, which minted its vote fact; raft's `preElectSelf` runs only
with `Config.PreVote`, the deployment's checker's flag; `leadershipTransfer` runs only in `runLeader`, after the
`role leader` report, to another server). -/

/-- **A vote request's answer**: the request the node's own (`c = i`), its fields and the answer's term below
`2^63` (helper rl: proved, `antRvRetH`: the request's from the transport's premise `rvOwn`, the answer's term from
`rvResp`'s `termOk`, gprot's `termOk_lt`). -/
def RvRetH (ac : AntCtx GF) (i : SID) : IProp GF :=
  iprop(□ ∀ (rq : RequestVoteRequest) (c j : SID) (T li lt : Nat) (rp : RequestVoteResponse),
    rvReq ac.γg rq c T li lt -∗ ⌜rvOwn i c T li lt⌝ -∗ rvResp ac.γg rp j c T -∗
    |={⊤}=> ⌜c = i ∧ T < 2 ^ 63 ∧ li < 2 ^ 63 ∧ lt < 2 ^ 63 ∧ uint.nat rp.Term' < 2 ^ 63⌝)

instance RvRetH_persistent ac i : Persistent (RvRetH (GF := GF) ac i) := by unfold RvRetH; infer_instance

/-- (helper rl) **`RvRetH` holds** (raft's protocol invariant alone). -/
theorem antRvRetH (ac : AntCtx GF) (i : SID) : gprot.Inv ac.γg ⊢ RvRetH ac i := by
  iintro #Hg
  unfold RvRetH
  iintro !> %rq %c %j %T %li %lt %rp - %Hown #Hrp
  unfold rvResp
  icases Hrp with ⟨#Hto, -⟩
  imod gprot.termOk_lt ac.γg ⊤ (fun _ _ => CoPset.mem_full) (uint.nat rp.Term') $$ [Hg Hto] with %h
  · iframe Hg Hto
  imodintro
  ipureintro
  obtain ⟨h1, h2, h3, h4⟩ := Hown
  exact ⟨h1, h2, h3, h4, by omega⟩

instance antWaResp_persistent (γ : AntNames) (j : SID) (m : NetMsg) (ok : Bool) (rt : Nat) :
    Persistent (antWaResp (GF := GF) γ j m ok rt) := by
  rcases m with _ | _ | _ | _ | _ <;> (unfold antWaResp; infer_instance)

instance antWa_resp_persistent (γ : AntNames) (γg : gprot.GNames) (j : SID) (m : NetMsg) (γc : SpscNames) (ok : Bool) (rt : Nat) :
    Persistent ((antWa (GF := GF) γ γg j).resp m γc ok rt) :=
  antWaResp_persistent γ j m ok rt

theorem antWa_rv_grant (γ : AntNames) (γg : gprot.GNames) (j c : SID) (T li lt rt : Nat) :
    (∃ γo : SpscNames, (antWa (GF := GF) γ γg j).resp (.rv c T li lt) γo true rt) ⊢ tokF γ (.fact (grantFactOf j c T)) := by
  simp only [antWa, antWaResp, respTok]
  iintro ⟨%γo, -, H⟩
  iexact H

/-- **A vote request's `rpc.send`** (`rvLaw`'s first part; `sim_sendVote`): (helper ev) raft's transport premises,
`rvOwn` (its own request, fields below `2^63`) and the election's term and vote tokens (`hk.net`: raft has them
from its term write's window given back, `winPost`, minted by the election's report). -/
theorem ant_rvSend (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (hsz : AntSizes ac) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i) (hγ : tc.γ = ac.γg)
    (req flight : SID → NetMsg → IProp GF) (done : SID → NetMsg → SpscNames → Bool → Nat → IProp GF)
    {chan : SID → NetMsg → SpscNames → IProp GF} {tie tieC : SID → GName → IProp GF}
    (hnet : tc.rc.hk.net = (tracerHooks ac.γ req flight done chan tie tieC).net) (hi : tc.i = i) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ⊢
      □ ∀ (j : SID) (rq : RequestVoteRequest) (c : SID) (T li lt : Nat) (r : Nat),
        gprot.isSrv tc.γ j -∗ rvReq tc.γ rq c T li lt -∗ ⌜rvOwn tc.i c T li lt⌝ -∗
        tc.rc.hk.net.term c T -∗ tc.rc.hk.net.vote c T li lt -∗
        emitStep tc.sc (evSendV go!"vote" (nameV j) (rvReqV rq)) r
          (fun r' => iprop(tc.sc.R r' ∗ (antWa ac.γ ac.γg j).req (.rv c T li lt))) := by
  rw [hnet]
  simp only [tracerHooks]
  rw [hsc, hγ, antSCV_R, hi]
  iintro #⟨Hinv, Hg, Hrd⟩ !> %j %rq %c %T %li %lt %r #Hj #Hrq %Hown #Htm #Hvf
  iapply emitStep_pre _ _ _ _ (j.length ≤ 64 ∧ (c = i ∧ T < 2 ^ 63 ∧ li < 2 ^ 63 ∧ lt < 2 ^ 63) ∧
    (uint.nat rq.Term' = T ∧ uint.nat rq.LastLogIndex' = li ∧ uint.nat rq.LastLogTerm' = lt))
  isplitl
  · imod isSrv_len ac hsz j $$ [Hg Hj] with %h1
    · iframe Hg Hj
    ihave #Hrq' := Hrq
    iunfold rvReq at Hrq'
    icases Hrq' with ⟨%h3, -⟩
    imodintro; ipureintro; exact ⟨h1, Hown, h3⟩
  iintro %h
  obtain ⟨h1, ⟨hci, hT, hli, hlt⟩, hT', hli', hlt'⟩ := h
  subst c
  have hfit := repFits_send (antSCV ac γa γr k i) (r + 1) go!"vote" (nameV j) (rvReqV rq)
    (antSCV_name ac hsz γa γr k i hik) (by decide) (by have := nameV_len j; omega) (by simp [rvReqV, logN])
  have hev : evSendV go!"vote" (nameV j) (rvReqV rq) = evSend go!"vote" (nameOf j) (rvReqOf T li lt) := by
    rw [rvReqV_eq rq (by omega) (by omega) (by omega), hT', hli', hlt']; rfl
  rw [hev] at hfit ⊢
  iapply antV_keepT ac hL hE' γa γr k i hik hk _ (by show go!"rpc.send" ≠ go!"boot"; decide)
    [.ready (nameOf i), .fact (voteFactOf i T li lt)] [] (fun _ => True)
    (fun v => accOk_sendVote simLaws.sendVote ac.cfg i j v T li lt) (fun v => aStableT_true i v)
    (cpOk_noAE (by show (go!"vote" : Str) ≠ go!"snapshot"; decide)
      (by show (go!"vote" : Str) ≠ go!"append"; decide) (by show (go!"vote" : Str) ≠ go!"heartbeat"; decide)
      (by show (go!"rpc.send" : Str) ≠ go!"rpc.reply"; decide))
    iprop(gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ tokF ac.γ (.fact (voteFactOf i T li lt)))
    iprop(tokF ac.γ (.fact (voteFactOf i T li lt)) ∗ tokF ac.γ (.term (nameOf i) (T : Int)))
    ((antWa ac.γ ac.γg j).req (.rv i T li lt))
    (by iintro ⟨#Hg, #Hrd, #Hvf⟩
        imod gprot.psLb_get ⊤ CoPset.subseteq_top ac.γg $$ Hg with ⟨%σ1, -, #Hlb⟩
        imodintro; iexists σ1; iframe Hlb
        iapply tokSet_cons; iframe Hrd; iapply tokSet_one; iexact Hvf)
    (by iintro ⟨-, #Hvf, #Htm⟩; imodintro; simp only [antWa, antWaReq]; iframe Htm Hvf; ipureintro; exact hli)
    r hfit
  iframe Hinv Hg Hrd Hvf Htm
  iintro %r' HR Ha
  imodintro
  iframe HR Ha

/-- **A vote request's `rpc.return`** (`rvLaw`'s second part): granted, `sim_returnVote` (the voter's grant, in
the wire's response); refused, `sim_returnFree`; over `RvRetH`, at hooks whose network part is the tracer's. -/
theorem ant_rvReturn (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (hsz : AntSizes ac) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i) (hγ : tc.γ = ac.γg)
    (req flight : SID → NetMsg → IProp GF) (done : SID → NetMsg → SpscNames → Bool → Nat → IProp GF)
    {chan : SID → NetMsg → SpscNames → IProp GF} {tie tieC : SID → GName → IProp GF}
    (hnet : tc.rc.hk.net = (tracerHooks ac.γ req flight done chan tie tieC).net) (hi : tc.i = i) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ RvRetH ac i ⊢
      □ ∀ (j : SID) (rq : RequestVoteRequest) (c : SID) (T li lt : Nat) (rp : RequestVoteResponse),
        gprot.isSrv tc.γ j -∗ rvReq tc.γ rq c T li lt -∗ ⌜rvOwn tc.i c T li lt⌝ -∗ rvResp tc.γ rp j c T -∗
        (∃ γo : SpscNames, (antWa ac.γ ac.γg j).resp (.rv c T li lt) γo rp.Granted' (uint.nat rp.Term')) -∗ ∀ r : Nat,
        emitStep tc.sc (evReturnV go!"vote" (nameV j) (rvReqV rq) (voteRespV rp.Term' rp.Granted')) r
          (fun r' => iprop(tc.sc.R r' ∗ respAnn tc.rc.hk j (.rv c T li lt) rp.Granted' (uint.nat rp.Term'))) := by
  have hwr := antWa_resp ac.γ ac.γg tc.rc.hk req flight done hnet
  rw [hsc, hγ, antSCV_R, hi]
  iintro #⟨Hinv, Hg, Hrd, HH⟩ !> %j %rq %c %T %li %lt %rp #Hj #Hrq %Hown #Hrp #Hw %r
  iapply emitStep_pre _ _ _ _ (j.length ≤ 64 ∧
    (c = i ∧ T < 2 ^ 63 ∧ li < 2 ^ 63 ∧ lt < 2 ^ 63 ∧ uint.nat rp.Term' < 2 ^ 63) ∧
    (uint.nat rq.Term' = T ∧ uint.nat rq.LastLogIndex' = li ∧ uint.nat rq.LastLogTerm' = lt))
  isplitl
  · imod isSrv_len ac hsz j $$ [Hg Hj] with %h1
    · iframe Hg Hj
    iunfold RvRetH at HH
    imod HH $$ Hrq %Hown Hrp with %h2
    ihave #Hrq' := Hrq
    iunfold rvReq at Hrq'
    icases Hrq' with ⟨%h3, -⟩
    imodintro; ipureintro; exact ⟨h1, h2, h3⟩
  iintro %h
  obtain ⟨h1, ⟨hci, hT, hli, hlt, hrt⟩, hT', hli', hlt'⟩ := h
  subst c
  have hreq : rvReqV rq = rvReqOf T li lt := by
    rw [rvReqV_eq rq (by omega) (by omega) (by omega), hT', hli', hlt']
  have hfit := repFits_ret (antSCV ac γa γr k i) (r + 1) go!"vote" (nameV j) (rvReqV rq)
    (voteRespV rp.Term' rp.Granted') (antSCV_name ac hsz γa γr k i hik) (by decide)
    (by have := nameV_len j; omega) (by simp [rvReqV, logN])
  have hev : evReturnV go!"vote" (nameV j) (rvReqV rq) (voteRespV rp.Term' rp.Granted') =
      evReturn go!"vote" (nameOf j) (rvReqOf T li lt) (rvRespOf (uint.nat rp.Term') rp.Granted') := by
    rw [hreq, voteRespV_eq rp.Term' rp.Granted' hrt]; rfl
  rw [hev] at hfit ⊢
  have hcp := cpOk_none (ev := atNode (nameOf i) (evReturn go!"vote" (nameOf j) (rvReqOf T li lt)
      (rvRespOf (uint.nat rp.Term') rp.Granted')))
    (by show (go!"vote" : Str) ≠ go!"snapshot"; decide)
    (by show (go!"rpc.return" : Str) ≠ go!"rpc.send"; decide)
    (by show (go!"rpc.return" : Str) ≠ go!"rpc.reply"; decide)
  revert hfit hcp
  cases hg : rp.Granted' <;> intro hfit hcp
  · iapply antV_keepFree ac hL hE' γa γr k i hik hk _ (by show go!"rpc.return" ≠ go!"boot"; decide)
      (fun v => accOk_returnFree simLaws.returnFree ac.cfg i v _ _ _ _
        (Or.inr (Or.inr (Or.inl ⟨rfl, _, rfl⟩)))) hcp
      ((∃ γo : SpscNames, (antWa ac.γ ac.γg j).resp (.rv i T li lt) γo false (uint.nat rp.Term')))
      (respAnn tc.rc.hk j (.rv i T li lt) false (uint.nat rp.Term'))
      (by iintro H; imodintro; iapply hwr; iexact H) r hfit
    iframe Hinv Hg Hrd Hw
    iintro %r' HR Ha
    imodintro
    iframe HR Ha
  · iapply antV_keepT ac hL hE' γa γr k i hik hk _ (by show go!"rpc.return" ≠ go!"boot"; decide)
      [.fact (grantFactOf j i T)] [] (fun σ => j ∈ σ.srvs)
      (fun v => accOk_returnVote simLaws.returnVote ac.cfg i j v T li lt (uint.nat rp.Term'))
      (fun v => aStableT_srv i j v) hcp
      iprop(gprot.Inv ac.γg ∗ gprot.isSrv ac.γg j ∗ (∃ γo : SpscNames, (antWa ac.γ ac.γg j).resp (.rv i T li lt) γo true (uint.nat rp.Term')))
      ((∃ γo : SpscNames, (antWa ac.γ ac.γg j).resp (.rv i T li lt) γo true (uint.nat rp.Term')))
      (respAnn tc.rc.hk j (.rv i T li lt) true (uint.nat rp.Term'))
      (by iintro ⟨#Hg, #Hj, #Hw⟩
          imod psLb_srv ac.γg j $$ [Hg Hj] with ⟨%σ1, %hj, #Hlb⟩
          · iframe Hg Hj
          imodintro; iexists σ1; iframe Hlb
          isplitr
          · ipureintro; exact hj
          iapply tokSet_one; iapply antWa_rv_grant; iexact Hw)
      (by iintro ⟨-, H⟩; imodintro; iapply hwr; iexact H) r hfit
    iframe Hinv Hg Hrd Hj Hw
    iintro %r' HR Ha
    imodintro
    iframe HR Ha

/-- **A pre-vote request's `rpc.send`** (`pvLaw`'s first part; `sim_sendPrevote`): (helper la) pre-vote on and the fields below `2^63` from the transport's premise `pvOwn` (raft's `rc.pvd`, the
deployment's `!preVote`). -/
theorem ant_pvSend (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (hsz : AntSizes ac) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i) (hγ : tc.γ = ac.γg)
    (hpvd : tc.rc.pvd = !ac.cfg.preVote) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ⊢
      □ ∀ (j : SID) (rq : RequestPreVoteRequest) (c : SID) (T li lt e : Nat) (r : Nat),
        gprot.isSrv tc.γ j -∗ pvReq rq c T li lt -∗ ⌜pvOwn tc.rc.pvd rq⌝ -∗ ⌜c = tc.i ∧ j ≠ tc.i⌝ -∗
        gprot.isSrv tc.γ c -∗
        emitStep tc.sc (evSendV go!"prevote" (nameV j) (pvReqV rq)) r
          (fun r' => iprop(tc.sc.R r' ∗ (antWa ac.γ ac.γg j).req (.pv c T li lt e))) := by
  rw [hsc, hγ, antSCV_R]
  iintro #⟨Hinv, Hg, Hrd⟩ !> %j %rq %c %T %li %lt %e %r #Hj #Hrq %Hown %Hcj #Hc
  iapply emitStep_pre _ _ _ _ (j.length ≤ 64)
  isplitl
  · iapply isSrv_len ac hsz j; iframe Hg Hj
  iintro %h1
  obtain ⟨hp0, h2, h3, h4⟩ := Hown
  have hpv : ac.cfg.preVote = true := by
    rw [hpvd] at hp0; cases h : ac.cfg.preVote <;> simp_all
  have hfit := repFits_send (antSCV ac γa γr k i) (r + 1) go!"prevote" (nameV j) (pvReqV rq)
    (antSCV_name ac hsz γa γr k i hik) (by decide) (by have := nameV_len j; omega) (by simp [pvReqV, logN])
  have hev : evSendV go!"prevote" (nameV j) (pvReqV rq) = evSend go!"prevote" (nameOf j)
      (rvReqOf (uint.nat rq.Term') (uint.nat rq.LastLogIndex') (uint.nat rq.LastLogTerm')) := by
    rw [pvReqV_eq rq h2 h3 h4]; rfl
  rw [hev] at hfit ⊢
  iapply antV_keepT ac hL hE' γa γr k i hik hk _ (by show go!"rpc.send" ≠ go!"boot"; decide)
    [.ready (nameOf i)] [] (fun _ => True)
    (fun v => accOk_sendPrevote simLaws.sendPrevote ac.cfg i j v _ _ _ hpv) (fun v => aStableT_true i v)
    (cpOk_noAE (by show (go!"prevote" : Str) ≠ go!"snapshot"; decide)
      (by show (go!"prevote" : Str) ≠ go!"append"; decide) (by show (go!"prevote" : Str) ≠ go!"heartbeat"; decide)
      (by show (go!"rpc.send" : Str) ≠ go!"rpc.reply"; decide))
    iprop(gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i))) iprop(gprot.isSrv ac.γg c ∗ ⌜c ≠ j⌝)
    ((antWa ac.γ ac.γg j).req (.pv c T li lt e))
    (by iintro ⟨#Hg, #Hrd⟩
        imod gprot.psLb_get ⊤ CoPset.subseteq_top ac.γg $$ Hg with ⟨%σ1, -, #Hlb⟩
        imodintro; iexists σ1; iframe Hlb
        iapply tokSet_one; iexact Hrd)
    (by iintro ⟨-, H⟩; imodintro; simp only [antWa, antWaReq]; iexact H) r hfit
  iframe Hinv Hg Hrd
  isplitr
  · iframe Hc; ipureintro; intro h; exact Hcj.2 (h ▸ Hcj.1)
  iintro %r' HR Ha
  imodintro
  iframe HR Ha

/-- **A TimeoutNow's `rpc.send`** (`tnLaw`'s first part; `sim_sendTimeoutNow`: its fact minted, which the wire
carries to the receiver): (helper tn) raft's transport premises, its own request to another server, and the
node observed as leader (`hk.elect.led`, the deployment's `Tok.leader`, minted by its `role leader` report). -/
theorem ant_tnSend (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (hsz : AntSizes ac) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i) (hγ : tc.γ = ac.γg)
    (hi : tc.i = i) (hld : ∀ T : Nat, tc.rc.hk.elect.led i T = tokF ac.γ (.leader (nameOf i) (T : Int))) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ⊢
      □ ∀ (j : SID) (rq : TimeoutNowRequest) (c : SID) (r : Nat),
        gprot.isSrv tc.γ j -∗ tnReq rq c -∗ ⌜c = tc.i ∧ j ≠ tc.i⌝ -∗ (∃ T : Nat, tc.rc.hk.elect.led tc.i T) -∗
        emitStep tc.sc (evSendV go!"timeoutnow" (nameV j) {}) r
          (fun r' => iprop(tc.sc.R r' ∗ (antWa ac.γ ac.γg j).req (.tn c))) := by
  rw [hsc, hγ, antSCV_R, hi]
  iintro #⟨Hinv, Hg, Hrd⟩ !> %j %rq %c %r #Hj #Hrq %h2 #Hld
  icases Hld with ⟨%T0, #Hl0⟩
  ihave #Hl : tokF ac.γ (.leader (nameOf i) (T0 : Int)) $$ []
  · rw [← hld T0]; iexact Hl0
  iapply emitStep_preI _ _ _ _
    iprop(⌜j.length ≤ 64 ∧ c = i ∧ j ≠ i⌝ ∗ ∃ T : Int, tokF ac.γ (.leader (nameOf i) T))
  isplitl
  · imod isSrv_len ac hsz j $$ [Hg Hj] with %h1
    · iframe Hg Hj
    imodintro
    isplitr
    · ipureintro; exact ⟨h1, h2⟩
    iexists (T0 : Int); iexact Hl
  iintro ⟨%h, %T, #Hl⟩
  obtain ⟨h1, hci, hji⟩ := h
  subst c
  have hfit := repFits_send (antSCV ac γa γr k i) (r + 1) go!"timeoutnow" (nameV j) {}
    (antSCV_name ac hsz γa γr k i hik) (by decide) (by have := nameV_len j; omega) empty_entries
  have hev : evSendV go!"timeoutnow" (nameV j) {} = evSend go!"timeoutnow" (nameOf j) {} := rfl
  rw [hev] at hfit ⊢
  iapply antV_keepT ac hL hE' γa γr k i hik hk _ (by show go!"rpc.send" ≠ go!"boot"; decide)
    [.ready (nameOf i), .leader (nameOf i) T]
    [.fact { type := go!"timeoutnow", src := nameOf i, dst := nameOf j }] (fun σ => j ∈ σ.srvs)
    (fun v => accOk_sendTimeoutNow simLaws.sendTimeoutNow ac.cfg i j v T hji) (fun v => aStableT_srv i j v)
    (cpOk_noAE (by show (go!"timeoutnow" : Str) ≠ go!"snapshot"; decide)
      (by show (go!"timeoutnow" : Str) ≠ go!"append"; decide)
      (by show (go!"timeoutnow" : Str) ≠ go!"heartbeat"; decide)
      (by show (go!"rpc.send" : Str) ≠ go!"rpc.reply"; decide))
    iprop(gprot.Inv ac.γg ∗ gprot.isSrv ac.γg j ∗ tokF ac.γ (.ready (nameOf i)) ∗ tokF ac.γ (.leader (nameOf i) T))
    iprop(True) ((antWa ac.γ ac.γg j).req (.tn i))
    (by iintro ⟨#Hg, #Hj, #Hrd, #Hl⟩
        imod psLb_srv ac.γg j $$ [Hg Hj] with ⟨%σ1, %hj, #Hlb⟩
        · iframe Hg Hj
        imodintro; iexists σ1; iframe Hlb
        isplitr
        · ipureintro; exact hj
        iapply tokSet_cons; iframe Hrd; iapply tokSet_one; iexact Hl)
    (by iintro ⟨#Hnt, -⟩; imodintro; simp only [antWa, antWaReq, tnFact]
        isplitl
        · iapply tokSet_elem _ _ _ List.mem_cons_self; iexact Hnt
        ipureintro; exact hsz.2.1 i (List.mem_of_getElem? hik)) r hfit
  iframe Hinv Hg Hj Hrd Hl
  isplitr
  · itrivial
  iintro %r' HR Ha
  imodintro
  iframe HR Ha

/-! ## The three laws whole -/

/-- **The deployment's `rvLaw`** (over the wire `antWa`): its send (raft's transport premises), return (`RvRetH`)
and fail. -/
theorem ant_rvLaw (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (hsz : AntSizes ac) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i) (hγ : tc.γ = ac.γg)
    (req flight : SID → NetMsg → IProp GF) (done : SID → NetMsg → SpscNames → Bool → Nat → IProp GF)
    {chan : SID → NetMsg → SpscNames → IProp GF} {tie tieC : SID → GName → IProp GF}
    (hnet : tc.rc.hk.net = (tracerHooks ac.γ req flight done chan tie tieC).net) (hi : tc.i = i) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ⊢
      rvLaw tc (antWa ac.γ ac.γg) := by
  iintro #⟨Hinv, Hg, Hrd⟩
  ihave #Hr := antRvRetH ac i $$ Hg
  ihave ⟨-, #Hf, -, -⟩ := ant_failLawsV ac hL hE' γa γr k i hik hk hsz tc hsc hγ $$ [Hinv Hg Hrd]
  · iframe Hinv Hg Hrd
  ihave #H1 := ant_rvSend ac hL hE' γa γr k i hik hk hsz tc hsc hγ req flight done hnet hi $$ [Hinv Hg Hrd]
  · iframe Hinv Hg Hrd
  ihave #H2 := ant_rvReturn ac hL hE' γa γr k i hik hk hsz tc hsc hγ req flight done hnet hi $$ [Hinv Hg Hrd Hr]
  · iframe Hinv Hg Hrd Hr
  unfold rvLaw
  iframe H1 H2 Hf

/-- **The deployment's `pvLaw`** (over the wire `antWa`): its send (raft's `pvOwn`), return and fail. -/
theorem ant_pvLaw (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (hsz : AntSizes ac) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i) (hγ : tc.γ = ac.γg)
    (req flight : SID → NetMsg → IProp GF) (done : SID → NetMsg → SpscNames → Bool → Nat → IProp GF)
    {chan : SID → NetMsg → SpscNames → IProp GF} {tie tieC : SID → GName → IProp GF}
    (hnet : tc.rc.hk.net = (tracerHooks ac.γ req flight done chan tie tieC).net) (hpvd : tc.rc.pvd = !ac.cfg.preVote) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ⊢ pvLaw tc (antWa ac.γ ac.γg) := by
  iintro #⟨Hinv, Hg, Hrd⟩
  ihave ⟨-, -, #Hf, -⟩ := ant_failLawsV ac hL hE' γa γr k i hik hk hsz tc hsc hγ $$ [Hinv Hg Hrd]
  · iframe Hinv Hg Hrd
  ihave #H1 := ant_pvSend ac hL hE' γa γr k i hik hk hsz tc hsc hγ hpvd $$ [Hinv Hg Hrd]
  · iframe Hinv Hg Hrd
  ihave #H2 := ant_pvReturn ac hL hE' γa γr k i hik hk hsz tc hsc hγ (antWa ac.γ ac.γg)
    (antWa_resp ac.γ ac.γg tc.rc.hk req flight done hnet) $$ [Hinv Hg Hrd]
  · iframe Hinv Hg Hrd
  unfold pvLaw
  iframe H1 H2 Hf

/-- **The deployment's `tnLaw`** (over the wire `antWa`): its send (raft's premises, the leader's `led`), return
and fail. -/
theorem ant_tnLaw (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (hsz : AntSizes ac) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i) (hγ : tc.γ = ac.γg)
    (hi : tc.i = i) (hld : ∀ T : Nat, tc.rc.hk.elect.led i T = tokF ac.γ (.leader (nameOf i) (T : Int))) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ⊢ tnLaw tc (antWa ac.γ ac.γg) := by
  iintro #⟨Hinv, Hg, Hrd⟩
  ihave ⟨-, -, -, #Hf⟩ := ant_failLawsV ac hL hE' γa γr k i hik hk hsz tc hsc hγ $$ [Hinv Hg Hrd]
  · iframe Hinv Hg Hrd
  ihave #H1 := ant_tnSend ac hL hE' γa γr k i hik hk hsz tc hsc hγ hi hld $$ [Hinv Hg Hrd]
  · iframe Hinv Hg Hrd
  ihave #H2 := ant_tnReturn ac hL hE' γa γr k i hik hk hsz tc hsc hγ (antWa ac.γ ac.γg) $$ [Hinv Hg Hrd]
  · iframe Hinv Hg Hrd
  unfold tnLaw
  iframe H1 H2 Hf

end laws

end HraftAnt
end EtcdGrove
end Perennial
