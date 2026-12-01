/-
Lean-first (no Rocq counterpart).

# #68 H2b: the receive path's laws (`rxLaws`) at the deployment's choices (helper he, 2026-12-01; (e) of
`notes/hraft-antithesis-h2-refinement.md` §11, over `Rx.lean`'s flight steps)

* **the deliveries** (`ant_aeRxLaw`, `ant_rvRxLaw`, `ant_pvRxLaw`, `ant_tnRxLaw`): an append's and a TimeoutNow's
  `rpc.recv` reports (`sim_recvAppend` with the request's copy ticket deposited and given back; `sim_noStep` with the
  view's `tnIn`), the view's flight pin moved to the append's fact (§12.0 D2, `vfH`); the set step (`ant_rxSet`, rows
  B1-B4, D1); the reply's obligation's **error case** (`ant_rxErr`, rows I4, J1, F1: raft's flight token and pending
  fragment back, the entry closed, the idle token and the null cell back);
* **the obligations' response cases** are the open part (`antRepLaws`: `aeRepH`, `rvRepH`, `pvRepH`, `tnRepH`), stated
  over what the delivery leaves the obligation (the idle token's half `frH`, the view's flight pin `vfH`, an append's copy
  ticket, the request's facts and its sender's name bound): the `rpc.reply` reports' acceptance from the reply freeze
  (rows I1, I2), the commit reasons, and the flight's end at the report (`ant_endRep`, D3).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Rx
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerAe
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.RxDefs

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open Iris Iris.BI HraftCheck HraftSim HraftCollect HraftTrace
open github_com.hashicorp.raft github_com.hashicorp.raft.proto

section sizes
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- An `rpc.recv` report fits (its kind, its source and its request's entries bounded). -/
theorem repFits_recv (sc : SinkCtx GF) (r : Nat) (kind src : Str) (rq : Req)
    (hn : sc.name.length ≤ 68) (hk : kind.length ≤ 16) (hp : src.length ≤ 68)
    (hq : logN rq.entries ≤ 9 + 1072 * 64) :
    repFits (repOf sc r (evRecvV kind src rq)) := by
  apply repFits_name sc r _ rfl
  have he : (go!"rpc.recv" : List w8).length ≤ 16 := by decide
  have hb : evBoundN (evRecvV kind src rq) ≤ 1065 + kind.length + src.length + logN rq.entries := by
    simp only [evBoundN, evRecvV, logN, entN, List.length_nil, List.map_nil, List.sum_nil]
    omega
  omega

end sizes

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]

theorem cpOut_recvTk (γ : AntNames) (x : CpT) : cpOut (GF := GF) γ (some x, true, none) ⊢ cpTk γ x :=
  cpOut_recv γ x

/-! ## The open part: the reply reports -/

/-- (helper he) **An append's reply report** (`aeReplyObl`'s response case), from what its delivery leaves it: the
idle token's half, (helper hj) a quarter of the view's flight pin at the request's fact (the other quarter is the open
entry's, `vfP`, which `ant_endRep` gives back), its copy ticket, the request's facts, (helper hh) the wire's facts for
the reply (`antWaAe`: the sender's leadership, `aePrev`, the sender not the receiver). -/
def aeRepH (ac : AntCtx GF) (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : IProp GF :=
  iprop(□ ∀ (rq : AppendEntriesRequest) (snd : SID) (T prev pt : Nat) (ents : RLog) (lci : Nat) (ss : Snap)
      (γi γo : SpscNames) (id : Nat),
    ⌜snd.length ≤ 64⌝ -∗ aeReq tc.γ rq snd T prev pt ents lci ss -∗ frH ac.γ tc.i -∗
    vfQ ac.γ tc.i (some (aeFact snd tc.i T prev pt ents lci)) -∗
    cpTk ac.γ (tc.i, aeFact snd tc.i T prev pt ents lci, id) -∗ antWaAe ac.γ ac.γg tc.i snd T prev ents lci -∗
    aeReplyResp tc wa rq snd T prev pt ents lci ss γi γo)

/-- (helper he) **A vote request's reply report** (`rvReplyObl`'s response case). -/
def rvRepH (ac : AntCtx GF) (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : IProp GF :=
  iprop(□ ∀ (rq : RequestVoteRequest) (c0 : SID) (T li lt : Nat) (γi γo : SpscNames),
    ⌜li < 2 ^ 63⌝ -∗ rvReq tc.γ rq c0 T li lt -∗ frH ac.γ tc.i -∗ (∃ f : Option Fact, vfH ac.γ tc.i f) -∗
    rvReplyResp tc wa rq c0 T li lt γi γo)

/-- (helper he) **A pre-vote's reply report** (`pvReplyObl`). -/
def pvRepH (ac : AntCtx GF) (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : IProp GF :=
  iprop(□ ∀ (rq : RequestPreVoteRequest) (c0 : SID) (T li lt e : Nat) (γi γo : SpscNames),
    pvReq rq c0 T li lt -∗ (wa tc.i).req (.pv c0 T li lt e) -∗ frH ac.γ tc.i -∗ (∃ f : Option Fact, vfH ac.γ tc.i f) -∗
    pvReplyObl tc wa rq c0 T li lt e γi γo)

/-- (helper he) **A TimeoutNow's reply report** (`tnReplyObl`). (#68 H2b, helper hy: §12.8.b, race S2 (b2)) Its two
reports, the receive and the reply, from the wire's request annotation (the TimeoutNow's fact, its sender's name
bounded), which the delivery keeps for it. -/
def tnRepH (ac : AntCtx GF) (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : IProp GF :=
  iprop(□ ∀ (rq : TimeoutNowRequest) (c0 : SID) (γi γo : SpscNames),
    tokF ac.γ (.fact (tnFact c0 tc.i)) -∗ ⌜c0.length ≤ 64⌝ -∗ tnReq rq c0 -∗ frH ac.γ tc.i -∗
    (∃ f : Option Fact, vfH ac.γ tc.i f) -∗ tnReplyObl tc wa c0 γi γo)

/-- (helper he) **The reply reports** (the open part of `rxLaws`; the TimeoutNow's is proved, `ant_tnRep`, but for
`TnRoleH`). -/
def antRepLaws (ac : AntCtx GF) (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : IProp GF :=
  iprop(aeRepH ac tc wa ∗ rvRepH ac tc wa ∗ pvRepH ac tc wa)

/-- (helper he) **The TimeoutNow reply's role** (§12.3, §12.0 S, raft item X2; the open premise of
`accOk_replyTimeoutNow`): at the report of its answer to a TimeoutNow (the answer's record `antDone`, the cell at its
channel), the reporter finds its view's `tnIn` only with the role reported `candidate`. -/
def TnRoleH (ac : AntCtx GF) (γr : SID → GName) (i : SID) : IProp GF :=
  iprop(□ ∀ (v : NodeV) (c0 : SID) (γi : SpscNames),
    antDone ac.γ i (.tn c0) γi true 0 -∗ cellH ac.γ i (some γi) -∗ viewH ac.γ i v -∗ roleG γr i v.role -∗
      |={⊤}=> ⌜v.tnIn = true → v.role = candidate⌝ ∗ cellH ac.γ i (some γi) ∗ viewH ac.γ i v ∗ roleG γr i v.role)

instance aeRepH_persistent ac tc wa : Persistent (aeRepH (GF := GF) ac tc wa) := by unfold aeRepH; infer_instance
instance rvRepH_persistent ac tc wa : Persistent (rvRepH (GF := GF) ac tc wa) := by unfold rvRepH; infer_instance
instance pvRepH_persistent ac tc wa : Persistent (pvRepH (GF := GF) ac tc wa) := by unfold pvRepH; infer_instance
instance tnRepH_persistent ac tc wa : Persistent (tnRepH (GF := GF) ac tc wa) := by unfold tnRepH; infer_instance
instance antRepLaws_persistent ac tc wa : Persistent (antRepLaws (GF := GF) ac tc wa) := by
  unfold antRepLaws; infer_instance
instance TnRoleH_persistent ac γr i : Persistent (TnRoleH (GF := GF) ac γr i) := by unfold TnRoleH; infer_instance

/-! ## The hypotheses on the tracer's context -/

/-- (helper he) **The deployment's tracer context at server `i`** (`k + 1`), as the receive path's laws read it. -/
structure RxHyp (ac : AntCtx GF) (γa γr : SID → GName) (k : Nat) (i : SID) (tc : TracerCtx GF) : Prop where
  hL : LinkSync ac
  hE' : ac.linkMask ⊆ ⊤ \ ↑antN
  hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa
  hik : ac.ids[k]? = some i
  hk : k + 1 < 2 ^ 64
  hsz : AntSizes ac
  hsc : tc.sc = antSCV ac γa γr k i
  hγ : tc.γ = ac.γg
  hi : tc.i = i
  hcell : tc.cellR = cellH ac.γ i
  hfR : tc.flightR = fun _ => iprop(frH ac.γ i ∗ ∃ f : Option Fact, vfH ac.γ i f)
  hterm : ∀ j t, tc.rc.hk.net.term j t = tokF ac.γ (.term (nameOf j) (t : Int))
  hvote : ∀ c T li lt, tc.rc.hk.net.vote c T li lt = tokF ac.γ (.fact (voteFactOf c T li lt))
  hreq : ∀ j m, tc.rc.hk.net.req j m = iprop(True)
  hfl : tc.rc.hk.net.flight = fun j m => ftH ac.γ j (some m)
  hchan : ∃ γd : SID → RoleD, tc.rc.hk.net.chan = antChan ac γd
  htn : ∀ j, tc.rc.hk.net.tn j = iprop(∃ c, tokF ac.γ (.fact (tnFact c j)))
  hdone : tc.rc.hk.net.done = fun j m γc ok rt => iprop(<pers> antDone ac.γ j m γc ok rt)

variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-! ## The set step and the error case -/

/-- (helper he, rows B1-B4) **The set step** (`rxSet`) of the request `m`, from the rest of raft's annotations of it
(`reqAnn` but the flight token, which the step mints). -/
theorem ant_rxSetG (ac : AntCtx GF) (γa γr : SID → GName) (k : Nat) (i : SID) (tc : TracerCtx GF)
    (H : RxHyp ac γa γr k i tc) (γd : SID → RoleD) (hch : tc.rc.hk.net.chan = antChan ac γd) (m : NetMsg)
    (γc : SpscNames) :
    antInv ac ∗ vfP ac.γ i m ∗ (ftH ac.γ i (some m) -∗ reqAnn tc.rc.hk tc.i m) ∗ chX γd i m ⊢ rxSet tc m γc := by
  iintro ⟨#Hinv, Hvp, HR, #Hcx⟩
  unfold rxSet
  rw [H.hcell, hch]
  iintro Hcn Hsc
  imod ant_setFlight ac γa H.hlk i (List.mem_of_getElem? H.hik) m γc $$ [Hcn Hsc Hvp] with ⟨Hsc, Hcs, Hft, Hfr⟩
  · iframe Hinv Hcn Hsc Hvp
  imodintro
  iframe Hsc Hcs
  isplitl [HR Hft]
  · iapply HR $$ Hft
  rw [H.hi]
  unfold antChan
  iframe Hfr Hinv Hcx

/-- `ant_rxSetG` at a request other than a TimeoutNow (its channel carries nothing more). -/
theorem ant_rxSet (ac : AntCtx GF) (γa γr : SID → GName) (k : Nat) (i : SID) (tc : TracerCtx GF)
    (H : RxHyp ac γa γr k i tc) (m : NetMsg) (γc : SpscNames) (hm : ∀ c, m ≠ .tn c := by intro c h; cases h) :
    antInv ac ∗ vfP ac.γ i m ∗ (ftH ac.γ i (some m) -∗ reqAnn tc.rc.hk tc.i m) ⊢ rxSet tc m γc := by
  obtain ⟨γd, hch⟩ := H.hchan
  iintro ⟨#Hinv, Hvp, HR⟩
  iapply ant_rxSetG ac γa γr k i tc H γd hch m γc
  iframe Hinv Hvp HR
  rcases m with _ | _ | _ | c | _
  all_goals first | exact absurd rfl (hm c) | (simp only [chX]; itrivial)

/-- (helper he, rows I4, J1, F1) **A reply obligation's error case**: raft's error answer gives back its flight token
and the pending fragment; the flight ends (`ant_endErr`), the idle token (with the view's flight pin, unchanged: the
binding keeps the request pending) and the null cell back. -/
theorem ant_rxErr (ac : AntCtx GF) (γa γr : SID → GName) (k : Nat) (i : SID) (tc : TracerCtx GF)
    (H : RxHyp ac γa γr k i tc) (m : NetMsg) (γi : SpscNames) :
    antInv ac ∗ frH ac.γ i ∗ (vfP ac.γ i m -∗ ∃ f : Option Fact, vfH ac.γ i f) ⊢
      ((raftAnn tc.rc.hk tc.i).back m γi -∗ tc.cellR (some γi) -∗ chanUsed γi ={⊤}=∗
        tc.flightR null ∗ tc.cellR none) := by
  iintro ⟨#Hinv, Hfh, Hvf⟩ Hb Hcs Hu
  rw [show (raftAnn tc.rc.hk tc.i).back m γi = iprop(tc.rc.hk.net.flight tc.i m ∗ tc.rc.hk.net.chan tc.i m γi)
    from rfl, H.hfl, H.hchan.choose_spec, H.hi]
  dsimp only
  unfold antChan
  icases Hb with ⟨Hft, Hfr, -⟩
  rw [H.hcell, H.hfR]
  dsimp only
  imod ant_endErr ac γa H.hlk i (List.mem_of_getElem? H.hik) m γi $$ [Hft Hfr Hcs Hu] with ⟨Hcn, Hvp⟩
  · iframe Hinv Hft Hfr Hcs Hu
  ihave Hvf := Hvf $$ Hvp
  imodintro
  iframe Hfh Hvf Hcn

/-! ## The deliveries -/

/-- (helper he) **An append's delivery** (`aeRxLaw`): its `rpc.recv` report (`sim_recvAppend`, the copy ticket deposited
and given back), the view's flight pin moved to the request's fact, the set step and the reply's obligation (its error
case `ant_rxErr`, its response case the open `aeRepH`). -/
theorem ant_aeRxLaw (ac : AntCtx GF) (γa γr : SID → GName) (k : Nat) (i : SID) (tc : TracerCtx GF)
    (H : RxHyp ac γa γr k i tc) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ aeRepH ac tc (antWa ac.γ ac.γg) ⊢
      aeRxLaw tc (antWa ac.γ ac.γg) := by
  iintro #⟨Hinv, Hg, Hrd, Hrep⟩
  unfold aeRxLaw
  iintro !> %rq %snd %T %prev %pt %ents %lci %ss %r %γc %γo Hfr #Hrq Hwq
  rw [H.hi] at *
  simp only [antWa, antWaReq]
  icases Hwq with ⟨Hcp, #Htm, %hsl, #Hwae⟩
  ihave #Hwae' := Hwae
  iunfold antWaAe at Hwae'
  icases Hwae' with ⟨#Hlt, -, -, %hne⟩
  ihave ⟨%id, Htk⟩ := cpAnn_ae ac.γ snd i T prev pt ents lci $$ Hcp
  simp only [cpTkO]
  rw [H.hfR]
  icases Hfr with ⟨Hfh, %f0, Hvf⟩
  rw [H.hsc]
  ihave #Hrq0 : aeReq ac.γg rq snd T prev pt ents lci ss $$ []
  · rw [← H.hγ]; iexact Hrq
  iapply emitStep_preI _ _ _ _
    iprop(⌜logN (HraftTrace.entsOf ents) ≤ 9 + 1072 * 64 ∧ gprot.AeBnd T prev pt ents lci ∧
      (uint.nat rq.Term' = T ∧ uint.nat rq.PrevLogEntry' = prev ∧ uint.nat rq.PrevLogTerm' = pt ∧
        uint.nat rq.LeaderCommitIndex' = lci)⌝)
  isplitl []
  · imod aeReq_len ac H.hsz rq snd T prev pt ents lci ss $$ [Hg Hrq0] with %h2
    · iframe Hg Hrq0
    ihave #Hrq' := Hrq0
    iunfold aeReq at Hrq'
    icases Hrq' with ⟨%h4, -, -, -, #Hv, -⟩
    imod gprot.aeValid_get ac.γg ⊤ CoPset.subseteq_top T prev pt ents lci $$ [Hg Hv] with ⟨%σ1, %hσ, -⟩
    · iframe Hg Hv
    imodintro; ipureintro; exact ⟨h2, hσ.2.2, h4⟩
  iintro %hfacts
  obtain ⟨h2, hb, hf⟩ := hfacts
  have hfit := repFits_recv (antSCV ac γa γr k i) (r + 1) go!"append" (nameV snd) (aeReqV rq ents)
    (antSCV_name ac H.hsz γa γr k i H.hik) (by decide) (by have := nameV_len snd; omega) h2
  have hev : evRecvV go!"append" (nameV snd) (aeReqV rq ents) =
      evRecv go!"append" (nameOf snd) (aeReqOf T prev pt ents lci) := by
    rw [aeReqV_eq rq ents T prev pt lci hf hb]; rfl
  rw [hev] at hfit ⊢
  have hC : RepAcc ac γr i (evRecv go!"append" (nameOf snd) (aeReqOf T prev pt ents lci))
      (fun v => { v with flight := some (aeFact snd i T prev pt ents lci) })
      iprop(cpTk ac.γ (i, aeFact snd i T prev pt ents lci, id) ∗ gprot.Inv ac.γg)
      (fun v => iprop(⌜v.ann = none⌝ ∗ roleG γr i v.role ∗ tokSet ac.γ (viewToks i v) ∗
        cpTk ac.γ (i, aeFact snd i T prev pt ents lci, id))) := by
    intro v
    iintro ⟨%hann, Hrole, #Hvt, Htk, #Hg⟩
    imod gprot.psLb_get ⊤ CoPset.subseteq_top ac.γg $$ Hg with ⟨%σ1, -, #Hlb⟩
    imodintro
    iexists [], [], (fun _ => True), ((some (i, aeFact snd i T prev pt ents lci, id), true, none) : CpIO), σ1
    isplitr
    · ipureintro
      exact ⟨accOkC_recvAppendDep simLaws.recvAppend ac.cfg i snd v T prev pt ents lci id, aStableT_true i v,
        trivial, cpOk_recv _ _ _ _ _ _ _ _, rfl⟩
    isplitr
    · unfold tokSet; iintro !> %t %ht; simp at ht
    isplitl [Htk]
    · simp only [cpTkO]; iexact Htk
    iframe Hlb
    iintro - Hout
    dsimp only
    isplitr
    · ipureintro; exact hann
    isplitl [Hrole]
    · iexact Hrole
    isplitr
    · iexact Hvt
    iapply cpOut_recvTk ac.γ (i, aeFact snd i T prev pt ents lci, id) $$ Hout
  iapply antV_report ac simLaws.sync H.hL H.hE' γa γr k i H.hik H.hk _ _ (by show go!"rpc.recv" ≠ go!"boot"; decide)
    _ _ hC r hfit
  iframe Hinv Hg Hrd Htk
  iintro %r' %v %x - - Hidle Hrs Harm Happ %ht1 Hvf' Hxv ⟨%hann, Hrole, #Hvt, Htk⟩
  unfold vfH
  imod ghostVar_update_halves (some (aeFact snd i T prev pt ents lci)) (ac.γ.vf i) _ _ $$ Hvf' Hvf
    with ⟨Hvf', Hvf⟩
  -- (helper hj, P-1) the deliverer's half split: a quarter to the set step (the open entry's `vfP`), one kept
  ihave ⟨Hq1, Hq2⟩ := (ghostVar_split_half (ac.γ.vf i) (1 : Qp).half (some (aeFact snd i T prev pt ents lci))).1 $$ Hvf
  imodintro
  rw [antSCV_R]
  isplitl [Hidle Hrs Harm Happ Hrole Hvf' Hxv]
  · iunfold antRV
    iexists { v with flight := some (aeFact snd i T prev pt ents lci) }
    iframe Hidle Hrs Harm Hrole Happ
    isplitr
    · ipureintro; exact hann
    isplitr
    · ipureintro; exact ht1
    isplitr
    · iapply (show tokSet (GF := GF) ac.γ (viewToks i v) ⊢
        tokSet ac.γ (viewToks i { v with flight := some (aeFact snd i T prev pt ents lci) }) from .rfl)
      iexact Hvt
    dsimp only
    unfold vfH
    iframe Hvf' Hxv
  isplitl [Hq1]
  · iapply ant_rxSet ac γa γr k i tc H (.ae snd T prev pt ents lci) γc
    iframe Hinv
    isplitl [Hq1]
    · simp only [vfP, vfQ]
      iframe Hq1 Hlt
      ipureintro; exact hne
    iintro Hft
    rw [H.hi]
    simp only [reqAnn]
    rw [H.hterm, H.hreq, H.hfl]
    iframe Htm Hft
  unfold aeReplyObl
  isplit
  · iapply ant_rxErr ac γa γr k i tc H (.ae snd T prev pt ents lci) γc
    iframe Hinv Hfh
    simp only [vfP, vfQ]
    iintro ⟨Hq1, -, -⟩
    ihave Hvf := (ghostVar_split_half (ac.γ.vf i) (1 : Qp).half (some (aeFact snd i T prev pt ents lci))).2 $$ [Hq1 Hq2]
    · iframe Hq1 Hq2
    iexists _; unfold vfH; iexact Hvf
  · iunfold aeRepH at Hrep
    rw [H.hi]
    iapply Hrep $$ %rq %snd %T %prev %pt %ents %lci %ss %γc %γo %id [] Hrq Hfh [Hq2] Htk Hwae
    · ipureintro; exact hsl
    · unfold vfQ; iexact Hq2

/-- (helper he) **A vote request's delivery** (`rvRxLaw`, not reported): the set step and the reply's obligation. -/
theorem ant_rvRxLaw (ac : AntCtx GF) (γa γr : SID → GName) (k : Nat) (i : SID) (tc : TracerCtx GF)
    (H : RxHyp ac γa γr k i tc) :
    antInv ac ∗ rvRepH ac tc (antWa ac.γ ac.γg) ⊢ rvRxLaw tc (antWa ac.γ ac.γg) := by
  iintro #⟨Hinv, Hrep⟩
  unfold rvRxLaw
  iintro !> %rq %c0 %T %li %lt %γc %γo Hfr #Hrq Hwq
  simp only [antWa, antWaReq]
  icases Hwq with ⟨#Htm, #Hvt, %hli⟩
  rw [H.hfR]
  icases Hfr with ⟨Hfh, Hvf⟩
  imodintro
  isplitr
  · iapply ant_rxSet ac γa γr k i tc H (.rv c0 T li lt) γc
    iframe Hinv
    isplitr; · simp only [vfP]; itrivial
    iintro Hft
    rw [H.hi]
    simp only [reqAnn]
    rw [H.hterm, H.hvote, H.hreq, H.hfl]
    iframe Htm Hvt Hft
  unfold rvReplyObl
  isplit
  · iapply ant_rxErr ac γa γr k i tc H (.rv c0 T li lt) γc
    iframe Hinv Hfh
    iintro -; iexact Hvf
  · iunfold rvRepH at Hrep
    rw [H.hi]
    iapply Hrep $$ %rq %c0 %T %li %lt %γc %γo [] Hrq Hfh Hvf
    ipureintro; exact hli

/-- (helper he) **A pre-vote's delivery** (`pvRxLaw`, not reported). -/
theorem ant_pvRxLaw (ac : AntCtx GF) (γa γr : SID → GName) (k : Nat) (i : SID) (tc : TracerCtx GF)
    (H : RxHyp ac γa γr k i tc) :
    antInv ac ∗ pvRepH ac tc (antWa ac.γ ac.γg) ⊢ pvRxLaw tc (antWa ac.γ ac.γg) := by
  iintro #⟨Hinv, Hrep⟩
  unfold pvRxLaw
  iintro !> %rq %c0 %T %li %lt %e %γc %γo Hfr #Hrq Hwq
  rw [H.hfR]
  icases Hfr with ⟨Hfh, Hvf⟩
  imodintro
  isplitr
  · iapply ant_rxSet ac γa γr k i tc H (.pv c0 T li lt e) γc
    iframe Hinv
    isplitr; · simp only [vfP]; itrivial
    iintro Hft
    rw [H.hi]
    simp only [reqAnn]
    rw [H.hreq, H.hfl]
    iframe Hft
  iunfold pvRepH at Hrep
  rw [H.hi]
  iapply Hrep $$ %rq %c0 %T %li %lt %e %γc %γo Hrq Hwq Hfh Hvf

/-- (helper he) **A TimeoutNow's delivery** (`tnRxLaw`): (#68 H2b, helper hy: §12.8.b) no report (the receive is
reported with the reply, `ant_tnRep`); the set step and the reply's obligation (`tnRepH`), given the wire's fact. -/
theorem ant_tnRxLaw (ac : AntCtx GF) (γa γr : SID → GName) (k : Nat) (i : SID) (tc : TracerCtx GF)
    (H : RxHyp ac γa γr k i tc) (γd : SID → RoleD) (hch : tc.rc.hk.net.chan = antChan ac γd) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ tnRepH ac tc (antWa ac.γ ac.γg) ∗
      □ syncStep tc (synW2 (γd i)) ⊢
      tnRxLaw tc (antWa ac.γ ac.γg) := by
  iintro #⟨Hinv, -, -, Hrep, Hsq⟩
  unfold tnRxLaw
  iexists synW2 (γd i)
  isplitr; · iexact Hsq
  -- (#68 H2b, helper ia: §12.8.f G2) the deliverer's sync closed a window: its mark goes with the channel (`chX`)
  iintro !> %rq %c0 %γc %γo #Hs2 Hfr #Hrq Hwq
  rw [H.hi] at *
  simp only [antWa, antWaReq]
  icases Hwq with ⟨#Htf, %hcl⟩
  rw [H.hfR]
  icases Hfr with ⟨Hfh, Hvf⟩
  imodintro
  isplitr
  · iapply ant_rxSetG ac γa γr k i tc H γd hch (.tn c0) γc
    iframe Hinv
    isplitr; · simp only [vfP]; itrivial
    isplitr
    rotate_left
    · simp only [chX]; iexact Hs2
    iintro Hft
    rw [H.hi]
    simp only [reqAnn]
    rw [H.htn, H.hreq, H.hfl]
    iframe Hft
    iexists c0; iexact Htf
  iunfold tnRepH at Hrep
  rw [H.hi]
  iapply Hrep $$ %rq %c0 %γc %γo Htf [] Hrq Hfh Hvf
  ipureintro; exact hcl

/-- A TimeoutNow reply's report fits. -/
theorem repFits_replyTN (sc : SinkCtx GF) (r : Nat) (src : Str) (hn : sc.name.length ≤ 68) (hp : src.length ≤ 68) :
    repFits (repOf sc r (evReplyTNV src)) := by
  apply repFits_name sc r _ rfl
  have he : (go!"rpc.reply" : List w8).length ≤ 16 := by decide
  have hk : (go!"timeoutnow" : List w8).length ≤ 16 := by decide
  have hb : evBoundN (evReplyTNV src) ≤ 1065 + 16 + src.length + 9 := by
    simp only [evBoundN, evReplyTNV, logN, entN, List.length_nil, List.map_nil, List.sum_nil]
    omega
  omega

/-- A TimeoutNow reply carries no ticket. -/
theorem cpOk_replyTN (n src : Str) : CpOk (atNode n (evReplyTN src)) cpNone := by
  refine ⟨by show (go!"timeoutnow" : Str) ≠ go!"snapshot"; decide, fun j m => ⟨fun h => ?_, fun h => by cases h⟩,
    fun j m h => ?_⟩
  · exact absurd h.1 (by show (go!"rpc.reply" : Str) ≠ go!"rpc.send"; decide)
  · exact absurd h.2.1 (by show (go!"timeoutnow" : Str) ≠ go!"append"; decide)

/-- (#68 H2b, helper ia: notes §12.8.f T-3) **The TimeoutNow reply's role** (`TnRoleH`, the open premise of
`accOk_replyTimeoutNow`; until helper ia `AntOpenAt.rxTn`): at its report the answer's record (`antDone` at a
TimeoutNow) and the cell at its channel say the open entry is the TimeoutNow, answered or sent, so the slot's half of the
answered TimeoutNow is not `none`, and the role invariant's `TnRel` says the role reported is `candidate` (kept from the
answer, T-1, by every report since: T-4..T-11). -/
theorem ant_tnRoleH (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (i : SID)
    (hi : i ∈ ac.ids) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) :
    antInv ac ∗ inv roleRN (roleSI ac.γ ac.γg γr γo γd rc i) ⊢ TnRoleH ac γr i := by
  iintro #⟨Hinv, Hsi⟩
  unfold TnRoleH
  iintro !> %v %c0 %γi #Hd Hcs Hv Hrole
  imod ant_slotAcc ac γa hlk ⊤ (by simp) i hi $$ Hinv with ⟨%m0, Hq0, Hsl, Hcl⟩
  iunfold srvSlot at Hsl
  icases Hsl with ⟨%a, %Md, %kc, %F, %FD, %EE, %o, Ha, Hdep, HMd, Hmd, HF, HFD, Hc, Hfrt, HE, Hx, %hok⟩
  ihave ⟨%ho, Hc, Hcs⟩ := cellH_agree ac.γ i o (some γi) $$ [Hc Hcs]
  · iframe Hc Hcs
  subst ho
  iunfold antDone at Hd
  icases Hd with ⟨%im, -, #Hfd⟩
  icombine Hfd HFD gives %hy
  obtain ⟨e, he, hem, hp⟩ := hok.fdm γi _ hy
  iunfold slotX at Hx
  icases Hx with ⟨%f, %RP, Hf, Hfb, Hrp, Hrpm, Hvo, Hta, %hx⟩
  have hta : taOf EE (some γi) ≠ none := by
    rw [taOf_open he]
    simp only at hem
    rw [hem]
    rcases hs : e.st with _ | _ | _
    · exact absurd hs hp
    · simp [taOfM]
    · simp [taOfM]
  imod roleSI_taRole ac.γ ac.γg γr γo γd rc i _ roleRN_top _ hta v.role $$ [Hta Hrole] with ⟨Hta, Hrole, %hrc⟩
  · iframe Hsi Hta Hrole
  imod Hcl $$ Hq0 [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hf Hfb Hrp Hrpm Hvo Hta] with -
  · unfold srvSlot
    iexists a, Md, kc, F, FD, EE, some γi
    iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE
    isplitl [Hf Hfb Hrp Hrpm Hvo Hta]
    · unfold slotX
      iexists f, RP
      iframe Hf Hfb Hrp Hrpm Hvo Hta
      ipureintro; exact hx
    ipureintro; exact hok
  imodintro
  iframe Hcs Hv Hrole
  ipureintro; intro _; exact hrc

/-- (#68 H2b, helper ib: §12.8.f M-3, §12.8.h) **The TimeoutNow's receive, on the role invariant's side**: the open
entry is the TimeoutNow on `γi`, answered or sent (its record and the cell), so the slot's half of the answered
TimeoutNow is `some (b, γi)`; the reply's obligation deposits its idle token with the slot's (`roleSI_tnRcv`), the mirror
moves to `tnIn = true` and the received TimeoutNow's half comes out at `some γi`. -/
theorem ant_tnRcvG (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (i : SID)
    (hi : i ∈ ac.ids) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (c0 : SID) (γi : SpscNames)
    (im : gprot.Img) (xm tm : Bool) :
    antInv ac ∗ inv roleRN (roleSI ac.γ ac.γg γr γo γd rc i) ∗
      γi ↪[ac.γ.fd i]□ ((NetMsg.tn c0, true, 0, im) : NetMsg × Bool × Nat × gprot.Img) ∗ cellH ac.γ i (some γi) ∗
      frH ac.γ i ∗ xvH ac.γ i (xm, tm) ⊢
      |={⊤}=> cellH ac.γ i (some γi) ∗ ghostVar (ac.γ.rd i) (1 : Qp).half (some γi) ∗ xvH ac.γ i (xm, true) := by
  iintro ⟨#Hinv, #Hsi, #Hfd, Hcs, Hfh, Hm⟩
  imod ant_slotAcc ac γa hlk ⊤ (by simp) i hi $$ Hinv with ⟨%m0, Hq0, Hsl, Hcl⟩
  iunfold srvSlot at Hsl
  icases Hsl with ⟨%a, %Md, %kc, %F, %FD, %EE, %o, Ha, Hdep, HMd, Hmd, HF, HFD, Hc, Hfrt, HE, Hx, %hok⟩
  ihave ⟨%ho, Hc, Hcs⟩ := cellH_agree ac.γ i o (some γi) $$ [Hc Hcs]
  · iframe Hc Hcs
  subst ho
  icombine Hfd HFD gives %hy
  obtain ⟨e, he, hem, hp⟩ := hok.fdm γi _ hy
  iunfold slotX at Hx
  icases Hx with ⟨%f, %RP, Hf, Hfb, Hrp, Hrpm, Hvo, Hta, %hx⟩
  have hta : ∃ b, taOf EE (some γi) = some (b, γi) := by
    rw [taOf_open he]
    simp only at hem
    rw [hem]
    rcases hs : e.st with _ | _ | _
    · exact absurd hs hp
    · exact ⟨false, by simp [taOfM]⟩
    · exact ⟨true, by simp [taOfM]⟩
  obtain ⟨b, hb⟩ := hta
  rw [hb]
  imod roleSI_tnRcv ac.γ ac.γg γr γo γd rc i _ roleRN_top b γi xm tm $$ [Hta Hfrt Hfh Hm] with ⟨Hta, Hfrt, Hrd, Hm⟩
  · iframe Hsi Hta Hfrt Hfh Hm
  imod Hcl $$ Hq0 [Ha Hdep HMd Hmd HF HFD Hc Hfrt HE Hf Hfb Hrp Hrpm Hvo Hta] with -
  · unfold srvSlot
    iexists a, Md, kc, F, FD, EE, some γi
    iframe Ha Hdep HMd Hmd HF HFD Hc Hfrt HE
    isplitl [Hf Hfb Hrp Hrpm Hvo Hta]
    · unfold slotX
      iexists f, RP
      rw [hb]
      iframe Hf Hfb Hrp Hrpm Hvo Hta
      ipureintro; exact hx
    ipureintro; exact hok
  imodintro
  iframe Hcs Hrd Hm

/-- (helper he) **A TimeoutNow's reply report** (`tnRepH`), but for the role it needs (`TnRoleH`): (#68 H2b, helper hy:
§12.8.b) the receive's report (`sim_noStep`, the view's `tnIn`), then the reply's (`sim_replyTimeoutNow`, the view's
`xfer` and `tnIn`), then the flight's end at it (`ant_endRep`, no record kept). -/
theorem ant_tnRep (ac : AntCtx GF) (γa γr : SID → GName) (k : Nat) (i : SID) (tc : TracerCtx GF)
    (H : RxHyp ac γa γr k i tc) (γoR : GName) (γd : RoleD) (rc : RCtx GF) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI ac.γ ac.γg γr γoR γd rc i) ⊢
      tnRepH ac tc (antWa ac.γ ac.γg) := by
  iintro #⟨Hinv, Hg, Hrd, Hsi⟩
  -- (#68 H2b, helper ia: §12.8.f T-3) the reply's role, from the role invariant
  ihave #Htr := ant_tnRoleH ac γa H.hlk i (List.mem_of_getElem? H.hik) γr γoR γd rc $$ [Hinv Hsi]
  · iframe Hinv Hsi
  unfold tnRepH tnReplyObl
  rw [H.hi, H.hdone, H.hcell, H.hfR, H.hsc]
  dsimp only
  iintro !> %rq %c0 %γi %γo #Htf %hcl #Hrq Hfh Hvf #Hd Hcs Hu %r0
  iunfold antDone at Hd
  icases Hd with ⟨%im, %hfr, #Hfd⟩
  -- (#68 H2b, helper hy: §12.8.b, race S2 (b2)) the receive first (`sim_noStep`, the view's `tnIn`)
  have hfit0 := repFits_recv (antSCV ac γa γr k i) (r0 + 1) go!"timeoutnow" (nameV c0) {}
    (antSCV_name ac H.hsz γa γr k i H.hik) (by decide) (by have := nameV_len c0; omega) empty_entries
  have hev0 : evRecvV go!"timeoutnow" (nameV c0) {} = evRecv go!"timeoutnow" (nameOf c0) {} := rfl
  rw [hev0] at hfit0 ⊢
  have hC0 : RepAcc ac γr i (evRecv go!"timeoutnow" (nameOf c0) {}) (fun v => { v with tnIn := true })
      iprop(tokF ac.γ (.fact (tnFact c0 i)) ∗ gprot.Inv ac.γg)
      (fun v => iprop(⌜({ v with tnIn := true } : NodeV).ann = none⌝ ∗
        roleG γr i ({ v with tnIn := true } : NodeV).role ∗
        tokSet ac.γ (viewToks i ({ v with tnIn := true } : NodeV)) ∗ iprop(True))) := by
    intro v
    iintro ⟨%hann, Hrole, #Hvt, #Htf, #Hg⟩
    imod gprot.psLb_get ⊤ CoPset.subseteq_top ac.γg $$ Hg with ⟨%σ1, -, #Hlb⟩
    imodintro
    iexists [.fact (tnFact c0 i)], [], (fun _ => True), cpNone, σ1
    isplitr
    · ipureintro
      exact ⟨(accOk_recvTimeoutNow simLaws.noStep ac.cfg i c0 v).c _, aStableT_true i v, trivial,
        cpOk_none (by show (go!"timeoutnow" : Str) ≠ go!"snapshot"; decide)
          (by show (go!"rpc.recv" : Str) ≠ go!"rpc.send"; decide)
          (by show (go!"rpc.recv" : Str) ≠ go!"rpc.reply"; decide), rfl⟩
    isplitr
    · iapply tokSet_one; iexact Htf
    isplitr
    · simp only [cpNone, cpTkO]; itrivial
    iframe Hlb
    iintro - -
    dsimp only
    isplitr
    · ipureintro; exact hann
    isplitl [Hrole]
    · iexact Hrole
    isplitr
    · iapply (show tokSet (GF := GF) ac.γ (viewToks i v) ⊢ tokSet ac.γ (viewToks i { v with tnIn := true }) from .rfl)
      iexact Hvt
    itrivial
  iapply antV_reportKeepX ac simLaws.sync H.hL H.hE' γa γr k i H.hik H.hk _ _
    (by show go!"rpc.recv" ≠ go!"boot"; decide) _ iprop(True) hC0 r0 hfit0
  iframe Hinv Hg Hrd Htf
  -- (#68 H2b, helper ib: §12.8.f M-3) the mirror follows `tnIn`; the obligation's idle token deposited, the received
  -- TimeoutNow's half taken (`ant_tnRcvG`)
  iintro %r1 %v1 Hb1 Hxv1 -
  imod ant_tnRcvG ac γa H.hlk i (List.mem_of_getElem? H.hik) γr γoR γd rc c0 γi im v1.xfer v1.tnIn
    $$ [Hcs Hfh Hxv1] with ⟨Hcs, Hrdk, Hxv1⟩
  · iframe Hinv Hsi Hfd Hcs Hfh Hxv1
  ihave HR := Hb1 $$ Hxv1
  imodintro
  rw [antSCV_R]
  iframe HR
  -- then the reply
  iintro %r
  have hfit := repFits_replyTN (antSCV ac γa γr k i) (r + 1) (nameV c0) (antSCV_name ac H.hsz γa γr k i H.hik)
    (by have := nameV_len c0; omega)
  have hev : evReplyTNV (nameV c0) = evReplyTN (nameOf c0) := rfl
  rw [hev] at hfit ⊢
  have hC : RepAccL ac γr i (evReplyTN (nameOf c0)) (fun v => { v with xfer := v.xfer || v.tnIn, tnIn := false })
      iprop(cellH ac.γ i (some γi) ∗ gprot.Inv ac.γg ∗ TnRoleH ac γr i ∗
        γi ↪[ac.γ.fd i]□ ((NetMsg.tn c0, true, 0, im) : NetMsg × Bool × Nat × gprot.Img) ∗ tokF ac.γ (.ready (nameOf i)))
      (fun v => iprop(⌜({ v with xfer := v.xfer || v.tnIn, tnIn := false } : NodeV).ann = none⌝ ∗
        roleG γr i ({ v with xfer := v.xfer || v.tnIn, tnIn := false } : NodeV).role ∗
        tokSet ac.γ (viewToks i ({ v with xfer := v.xfer || v.tnIn, tnIn := false } : NodeV)) ∗
        cellH ac.γ i (some γi))) := by
    intro v
    iintro ⟨%hann, Hrole, #Hvt, Hv, Hcs, #Hg, #Htr, #Hfd, #Hrd⟩
    iunfold TnRoleH at Htr
    imod Htr $$ %v %c0 %γi [] Hcs Hv Hrole with ⟨%hc, Hcs, Hv, Hrole⟩
    · unfold antDone; iexists im; iframe Hfd; ipureintro; exact hfr
    imod gprot.psLb_get ⊤ CoPset.subseteq_top ac.γg $$ Hg with ⟨%σ1, -, #Hlb⟩
    imodintro
    iexists [.ready (nameOf i)], [], (fun _ => True), cpNone, σ1
    isplitr
    · ipureintro
      exact ⟨(accOk_replyTimeoutNow simLaws.replyTimeoutNow ac.cfg i v (nameOf c0) hc).c _, aStableT_true i v,
        trivial, cpOk_replyTN _ _, rfl⟩
    isplitr
    · iapply tokSet_one; iexact Hrd
    isplitr
    · simp only [cpNone, cpTkO]; itrivial
    iframe Hlb Hv
    iintro - -
    dsimp only
    isplitr
    · ipureintro; exact hann
    isplitl [Hrole]
    · iexact Hrole
    isplitr
    · iapply (show tokSet (GF := GF) ac.γ (viewToks i v) ⊢
        tokSet ac.γ (viewToks i { v with xfer := v.xfer || v.tnIn, tnIn := false }) from .rfl)
      iexact Hvt
    iexact Hcs
  iapply antV_reportKeepLX ac simLaws.sync H.hL H.hE' γa γr k i H.hik H.hk _ _
    (by show go!"rpc.reply" ≠ go!"boot"; decide) _ (cellH ac.γ i (some γi)) hC r hfit
  iframe Hinv Hg Hrd Hcs Htr Hfd
  iintro %r' %v Hb Hxv Hcs
  -- (#68 H2b, helper ib: §12.8.f M-5) the mirror follows the reply (`xfer := xfer || tnIn`, `tnIn := false`)
  imod roleSI_xmMerge ac.γ ac.γg γr γoR γd rc i ⊤ (fun _ _ => CoPset.mem_full) v.xfer v.tnIn $$ [Hxv] with Hxv
  · iframe Hsi Hxv
  -- (helper ia: §12.8.f T-3) the flight's end: the answered TimeoutNow ends with it; (helper ib: M-6) its receive and
  -- reply reported (the received TimeoutNow's half, the mirror at `tnIn = false`), the obligation's idle token back
  imod ant_endRepG ac γa H.hlk i (List.mem_of_getElem? H.hik) γi (.tn c0, true, 0, im) (0, none)
    (fun h => by obtain ⟨-, _, _, _, _, _, _, h⟩ := h; cases h)
    iprop(frH ac.γ i ∗ xvH ac.γ i (v.xfer || v.tnIn, false)) $$ [Hcs Hu Hrdk Hxv] with ⟨Hcn, -, -, Hfh, Hxv⟩
  · iframe Hinv Hfd Hcs Hu
    isplitr; · simp only [repB]; itrivial
    ileft
    iintro %a Hta
    iapply roleSI_taEnd ac.γ ac.γg γr γoR γd rc i _ roleRN_top a γi (v.xfer || v.tnIn)
    iframe Hsi Hta Hrdk Hxv
  ihave HR := Hb $$ Hxv
  imodintro
  try rw [antSCV_R]
  iframe HR Hfh Hvf Hcn
  simp only [antWa, antWaResp, respTok]
  itrivial

/-- (helper he) **The receive path's laws** (`rxLaws`) from the reply reports (`antRepLaws`). -/
theorem ant_rxLaws (ac : AntCtx GF) (γa γr : SID → GName) (k : Nat) (i : SID) (tc : TracerCtx GF)
    (H : RxHyp ac γa γr k i tc) (γo : GName) (γd : SID → RoleD) (hch : tc.rc.hk.net.chan = antChan ac γd)
    (rc : RCtx GF) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ antRepLaws ac tc (antWa ac.γ ac.γg) ∗
      inv roleRN (roleSI ac.γ ac.γg γr γo (γd i) rc i) ∗ □ syncStep tc (synW2 (γd i)) ⊢
      rxLaws tc (antWa ac.γ ac.γg) := by
  iintro #⟨Hinv, Hg, Hrd, Hrep, Hsi, Hsq⟩
  unfold antRepLaws
  icases Hrep with ⟨#Hae, #Hrv, #Hpv⟩
  ihave #Htn := ant_tnRep ac γa γr k i tc H γo (γd i) rc $$ [Hinv Hg Hrd Hsi]
  · iframe Hinv Hg Hrd Hsi
  unfold rxLaws
  isplitr
  · iapply ant_aeRxLaw ac γa γr k i tc H; iframe Hinv Hg Hrd Hae
  isplitr
  · iapply ant_rvRxLaw ac γa γr k i tc H; iframe Hinv Hrv
  isplitr
  · iapply ant_pvRxLaw ac γa γr k i tc H; iframe Hinv Hpv
  iapply ant_tnRxLaw ac γa γr k i tc H γd hch; iframe Hinv Hg Hrd Htn Hsq

end laws

end HraftAnt
end EtcdGrove
end Perennial
