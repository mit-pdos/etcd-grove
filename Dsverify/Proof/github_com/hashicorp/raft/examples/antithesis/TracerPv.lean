/-
Lean-first (no Rocq counterpart).

# #68 H2b: a pre-vote's `rpc.send` minting the request's token (helper hn, 2026-12-01;
`notes/hraft-antithesis-h2-refinement.md` §12.6.1, row R11's P5)

* `accOk_sendPrevoteF`: the send's acceptance with the request's token minted (`sim_sendPrevoteF.law`), at a view
  satisfying `PvSendOk` (a candidate at `T - 1` with last entry `(li, lt)`, or at `T` or past it);
* `PvSendH`: **what raft must give the sending goroutine** (the hypothesis left to raft's side): against the tracer's
  view of the node (its half `viewH`, the role reported `roleG`), the view satisfies `PvSendOk` for the request's
  fields;
* `ant_pvSendF`: `ant_pvSend`'s step, over `PvSendH`, minting `tokF (.fact (pvFactOf i T li lt))` for the sender.

Not here: the wire carrying the token to the replier (`antWaReq (.pv c T)`): the kit's `NetMsg.pv c T` has no
`li lt`, so the token cannot be named by the request the replier receives (P4's `NetMsg.pv c T li lt`, raft's
side, §12.6.1); and `pvLaw`'s send premise has no `PvSendH` (raft gives none yet). Once both exist, `ant_pvLaw`'s
send is `ant_pvSendF` with `antWaReq (.pv c T li lt) := tokF (.fact (pvFactOf c T li lt)) ∗ …`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerTx
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.SendPrevote

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open Iris Iris.BI HraftCheck HraftSim HraftCollect HraftTrace
open github_com.hashicorp.raft github_com.hashicorp.raft.proto

/-- **rpc.send, a pre-vote request, with its token** (`sim_sendPrevoteF.law`): at a view satisfying `PvSendOk`,
the request's token minted. -/
theorem accOk_sendPrevoteF (h : sim_sendPrevoteF.law) (cfg : Config) (i j : SID) (v : NodeV)
    (T li lt : Nat) (hpv : cfg.preVote = true) (hv : PvSendOk v T li lt) :
    AccOk cfg i v (atNode (nameOf i) (evSend go!"prevote" (nameOf j) (rvReqOf T li lt))) v
      [.ready (nameOf i)] [.fact (pvFactOf i T li lt)] (fun _ => True) := by
  intro S σ V hS hP hR hi hV htok _
  subst hV
  obtain ⟨S', hT, hS', ht⟩ := h cfg S σ V i j T li lt hS hP hi (htok _ List.mem_cons_self) hpv hv
  refine ⟨S', hT, by rw [upd_self]; exact hS', ?_⟩
  intro t ht'
  rw [List.mem_singleton] at ht'
  subst ht'
  exact ht

section tracer
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- **What raft must give the goroutine sending node `i`'s pre-vote request of term `T` with last entry
`(li, lt)`** (§12.6.1, P5): at the send's report, against the tracer's view `v` of the node (the tracer's half of
`viewH`, the role it reported, `roleG`, both given back), `PvSendOk v T li lt`: the node is the reported candidate
at `T - 1` with that last entry, or its term is `T` or past it. -/
def PvSendH (ac : AntCtx GF) (γr : SID → GName) (i : SID) (T li lt : Nat) : IProp GF :=
  iprop(∀ v : NodeV, roleG γr i v.role -∗ viewH ac.γ i v ={⊤}=∗
    ⌜PvSendOk v T li lt⌝ ∗ roleG γr i v.role ∗ viewH ac.γ i v)

/-- **A pre-vote request's `rpc.send`, minting its token** (`ant_pvSend` over `PvSendH`, `sim_sendPrevoteF`): the
sender gets `tokF (.fact (pvFactOf i T li lt))` for the request's fields. -/
theorem ant_pvSendF (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (hsz : AntSizes ac) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i) (hγ : tc.γ = ac.γg)
    (hpvd : tc.rc.pvd = !ac.cfg.preVote) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ⊢
      □ ∀ (j : SID) (rq : RequestPreVoteRequest) (c : SID) (T li lt e : Nat) (r : Nat),
        gprot.isSrv tc.γ j -∗ pvReq rq c T li lt -∗ ⌜pvOwn tc.rc.pvd rq⌝ -∗ ⌜c = tc.i ∧ j ≠ tc.i⌝ -∗
        gprot.isSrv tc.γ c -∗
        PvSendH ac γr i T (uint.nat rq.LastLogIndex') (uint.nat rq.LastLogTerm') -∗
        emitStep tc.sc (evSendV go!"prevote" (nameV j) (pvReqV rq)) r
          (fun r' => iprop(tc.sc.R r' ∗ (antWa ac.γ ac.γg j).req (.pv c T li lt e) ∗
            tokF ac.γ (.fact (pvFactOf i T (uint.nat rq.LastLogIndex') (uint.nat rq.LastLogTerm'))))) := by
  rw [hsc, hγ, antSCV_R]
  iintro #⟨Hinv, Hg, Hrd⟩ !> %j %rq %c %T %li %lt %e %r #Hj #Hrq %Hown %Hcj #Hc HH
  iapply emitStep_pre _ _ _ _ (j.length ≤ 64 ∧ uint.nat rq.Term' = T)
  isplitr [HH]
  · imod isSrv_len ac hsz j $$ [Hg Hj] with %h1
    · iframe Hg Hj
    ihave #Hrq' := Hrq
    iunfold pvReq at Hrq'
    icases Hrq' with ⟨%h2, -⟩
    imodintro; ipureintro; exact ⟨h1, h2.1⟩
  iintro %h
  obtain ⟨h1, hT⟩ := h
  subst hT
  obtain ⟨hp0, h2, h3, h4⟩ := Hown
  have hpv : ac.cfg.preVote = true := by
    rw [hpvd] at hp0; cases h : ac.cfg.preVote <;> simp_all
  have hfit := repFits_send (antSCV ac γa γr k i) (r + 1) go!"prevote" (nameV j) (pvReqV rq)
    (antSCV_name ac hsz γa γr k i hik) (by decide) (by have := nameV_len j; omega) (by simp [pvReqV, logN])
  have hev : evSendV go!"prevote" (nameV j) (pvReqV rq) = evSend go!"prevote" (nameOf j)
      (rvReqOf (uint.nat rq.Term') (uint.nat rq.LastLogIndex') (uint.nat rq.LastLogTerm')) := by
    rw [pvReqV_eq rq h2 h3 h4]; rfl
  rw [hev] at hfit ⊢
  have hcp : CpOk (atNode (nameOf i) (evSend go!"prevote" (nameOf j)
      (rvReqOf (uint.nat rq.Term') (uint.nat rq.LastLogIndex') (uint.nat rq.LastLogTerm')))) cpNone :=
    cpOk_noAE (by show (go!"prevote" : Str) ≠ go!"snapshot"; decide)
      (by show (go!"prevote" : Str) ≠ go!"append"; decide) (by show (go!"prevote" : Str) ≠ go!"heartbeat"; decide)
      (by show (go!"rpc.send" : Str) ≠ go!"rpc.reply"; decide)
  have hC : RepAccL ac γr i (evSend go!"prevote" (nameOf j)
      (rvReqOf (uint.nat rq.Term') (uint.nat rq.LastLogIndex') (uint.nat rq.LastLogTerm'))) (fun v => v)
      iprop(gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗
        PvSendH ac γr i (uint.nat rq.Term') (uint.nat rq.LastLogIndex') (uint.nat rq.LastLogTerm'))
      (fun v => iprop(⌜v.ann = none⌝ ∗ roleG γr i v.role ∗ tokSet ac.γ (viewToks i v) ∗
        tokF ac.γ (.fact (pvFactOf i (uint.nat rq.Term') (uint.nat rq.LastLogIndex') (uint.nat rq.LastLogTerm'))))) := by
    intro v
    iintro ⟨%hann, Hrole, #Hvt, Hv, #Hg', #Hrd', HH'⟩
    iunfold PvSendH at HH'
    imod HH' $$ Hrole Hv with ⟨%hok, Hrole, Hv⟩
    imod gprot.psLb_get ⊤ CoPset.subseteq_top ac.γg $$ Hg' with ⟨%σ1, -, #Hlb⟩
    imodintro
    iexists [.ready (nameOf i)], [.fact (pvFactOf i (uint.nat rq.Term') (uint.nat rq.LastLogIndex')
      (uint.nat rq.LastLogTerm'))], (fun _ => True), cpNone, σ1
    isplitr
    · ipureintro
      exact ⟨(accOk_sendPrevoteF sim_sendPrevoteF_ok ac.cfg i j v _ _ _ hpv hok).c _, aStableT_true i v,
        trivial, hcp, rfl⟩
    isplitr
    · iapply tokSet_one; iexact Hrd'
    isplitr
    · simp only [cpNone, cpTkO]; itrivial
    iframe Hlb Hv
    iintro #Hnt -
    simp only []
    iframe Hrole Hvt
    isplitr
    · ipureintro; exact hann
    iapply tokSet_elem _ _ _ List.mem_cons_self; iexact Hnt
  iapply antV_reportKeepL ac simLaws.sync hL hE' γa γr k i hik hk _ (fun v => v)
    (by show go!"rpc.send" ≠ go!"boot"; decide) _ _ hC r hfit
  iframe Hinv Hg Hrd HH
  iintro %r' HR Ht
  imodintro
  isplitl [HR]
  · iexact HR
  isplitr
  · simp only [antWa, antWaReq]; iframe Hc; ipureintro; intro h; exact Hcj.2 (h ▸ Hcj.1)
  iexact Ht

end tracer

end HraftAnt
end EtcdGrove
end Perennial
