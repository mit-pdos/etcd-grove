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
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerLead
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

/-- **What the goroutine sending node `i`'s pre-vote request of term `T` with last entry `(li, lt)`, of the epoch `e`,
knows at the send's report** (§12.6.1 P5; helper hu: §12.6.2 S3): against the tracer's view `v` of the node (idle; the
tracer's half of `viewH`, the role it reported, `roleG`, both given back), `PvSendOk v T li lt` (the node is the
reported candidate at `T - 1` with that last entry, or its term is `T` or past it), or the epoch is closed. -/
def PvSendH (ac : AntCtx GF) (γr : SID → GName) (i : SID) (T li lt e : Nat) : IProp GF :=
  iprop(∀ v : NodeV, ⌜v.ann = none⌝ -∗ roleG γr i v.role -∗ viewH ac.γ i v ={⊤}=∗
    (⌜PvSendOk v T li lt⌝ ∨ deadA ac.γ i e) ∗ roleG γr i v.role ∗ viewH ac.γ i v)

/-- (helper hu: §12.6.2 S3) **`PvSendH` from the sync's result** (`seenA ∨ deadA`) and the epoch's record: within the
live epoch `e` and seen, the role reported is `candidate` (`PvRel`) and the node's stores are `EpOk` against the
record (`ant_epRead`); else the epoch is closed. -/
theorem pvSendH_of (ac : AntCtx GF) (γr : SID → GName) (γo : GName) (γd : RoleD) (rc : RCtx GF) (k : Nat) (i : SID)
    (hik : ac.ids[k]? = some i) (e T li lt : Nat) :
    inv roleRN (roleSI ac.γ ac.γg γr γo γd rc i) ∗ antInv ac ∗ (seenA ac.γ i e ∨ deadA ac.γ i e) ∗
      pvRdA ac.γ i e T li lt ⊢ PvSendH ac γr i T li lt e := by
  iintro ⟨#Hsi, #Hinv, #HQ, #Hrd⟩
  unfold PvSendH
  iintro %v %hann Hg Hv
  icases HQ with (#Hseen | #Hd)
  rotate_left
  · imodintro; iframe Hg Hv; iright; iexact Hd
  imod inv_acc_timeless (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsi with ⟨HS, Hclose⟩
  iunfold roleSI at HS
  icases HS with ⟨%r, %opn, %pin, %pk, %lt0, %kc, %M, %m, %p, %pt, %sy, Hr, Ho, HM, Hw, Hmi, Hp, Hsa, Hsr, #Hc1,
    Hpv, Htn, %hM⟩
  ihave ⟨%hgr, Hg, Hr⟩ := roleGQ_agree γr i v.role r $$ [Hg Hr]
  · iframe
  iunfold pvPart at Hpv
  icases Hpv with ⟨%c, %cl, %R, %sn, %x, Hc, Hcl, HR, Hsn, Hx, %hrel⟩
  obtain ⟨hrel, hxr⟩ := hrel
  unfold pvRdA seenA deadA
  ihave %hl := ghost_map_lookup $$ HR Hrd
  ihave %hsv := monoNatLbOwn_valid _ _ _ _ $$ Hsn Hseen
  ihave #Hlb := monoNatLbOwn_get _ _ _ $$ Hcl
  have hle := hrel.1 e _ hl
  -- the answer: live and seen, `PvSendOk` (the node's stores against the record); else closed
  ihave Hans : (|={⊤ \ ↑roleRN}=> ghostVar (ac.γ.pv i) (1 : Qp).half.half c ∗ viewH ac.γ i v ∗
      (⌜PvSendOk v T li lt⌝ ∨ monoNatLbOwn (ac.γ.pcl i) (e + 1))) $$ [Hc Hv]
  · rcases c with _ | ⟨e', T', li', lt'⟩
    · have := (hrel.2.1 rfl).1 e _ hl
      imodintro
      iframe Hc Hv
      iright; iapply monoNatLbOwn_le (e + 1) (by omega) $$ Hlb
    · obtain ⟨he', hl', hm', hsn', hseen⟩ := hrel.2.2 e' T' li' lt' rfl
      by_cases hee : e = e'
      · subst hee
        rw [hl] at hl'
        simp only [Option.some.injEq, Prod.mk.injEq] at hl'
        obtain ⟨rfl, rfl, rfl⟩ := hl'
        have hrc : r = candidate := (hseen (by omega)).1
        imod ant_epRead ac k i hik (⊤ \ ↑roleRN) (by unfold antN roleRN; solve_ndisj) v _ $$ [Hinv Hv Hc]
          with ⟨Hv, Hc, %hok⟩
        · iframe Hinv Hv Hc
        imodintro
        iframe Hc Hv
        ileft; ipureintro
        have hcur : v.cur = v.dur := NodeV.cur_none hann
        unfold PvSendOk
        rw [hcur]
        rcases hok e T li lt rfl with h | ⟨h1, h2, h3⟩
        · right; exact h
        · left; exact ⟨by rw [hgr, hrc], h1, h2, h3⟩
      · imodintro
        iframe Hc Hv
        iright; iapply monoNatLbOwn_le (e + 1) (by omega) $$ Hlb
  imod Hans with ⟨Hc, Hv, Hans⟩
  imod Hclose $$ [Hr Ho HM Hw Hmi Hp Hsa Hsr Hc Hcl HR Hsn Hx Htn] with -
  · unfold roleSI pvPart
    iexists r, opn, pin, pk, lt0, kc, M, m, p, pt, sy
    iframe Hr Ho HM Hw Hmi Hp Hsa Hsr
    isplitr
    · iexact Hc1
    isplitl [Hc Hcl HR Hsn Hx]
    · iexists c, cl, R, sn, x; iframe; ipureintro; exact ⟨hrel, hxr⟩
    isplitl [Htn]; · iexact Htn
    ipureintro; exact hM
  imodintro
  iframe Hg Hv Hans

/-- **A pre-vote request's `rpc.send`** (`pvLaw`'s send; helper hu: §12.6.2 S3): over `PvSendH`, `sim_sendPrevoteF`
minting the request's token at a `PvSendOk` view, `sim_sendPrevote` otherwise (the epoch closed); the wire carries the
token or the closed epoch. -/
theorem ant_pvSendF (ac : AntCtx GF) (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN)
    (γa γr : SID → GName) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (hk : k + 1 < 2 ^ 64)
    (hsz : AntSizes ac) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i) (hγ : tc.γ = ac.γg)
    (hpvd : tc.rc.pvd = !ac.cfg.preVote) (hi : tc.i = i) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ⊢
      □ ∀ (j : SID) (rq : RequestPreVoteRequest) (c : SID) (T li lt e : Nat) (r : Nat),
        gprot.isSrv tc.γ j -∗ pvReq rq c T li lt -∗ ⌜pvOwn tc.rc.pvd rq⌝ -∗ ⌜c = tc.i ∧ j ≠ tc.i⌝ -∗
        gprot.isSrv tc.γ c -∗ PvSendH ac γr i T li lt e -∗
        emitStep tc.sc (evSendV go!"prevote" (nameV j) (pvReqV rq)) r
          (fun r' => iprop(tc.sc.R r' ∗ (antWa ac.γ ac.γg j).req (.pv c T li lt e))) := by
  rw [hsc, hγ, antSCV_R]
  iintro #⟨Hinv, Hg, Hrd⟩ !> %j %rq %c %T %li %lt %e %r #Hj #Hrq %Hown %Hcj #Hc HH
  iapply emitStep_pre _ _ _ _ (j.length ≤ 64 ∧ uint.nat rq.Term' = T ∧ uint.nat rq.LastLogIndex' = li ∧
    uint.nat rq.LastLogTerm' = lt)
  isplitr [HH]
  · imod isSrv_len ac hsz j $$ [Hg Hj] with %h1
    · iframe Hg Hj
    ihave #Hrq' := Hrq
    iunfold pvReq at Hrq'
    icases Hrq' with ⟨%h2, -⟩
    imodintro; ipureintro; exact ⟨h1, h2.1, h2.2.1, h2.2.2⟩
  iintro %h
  obtain ⟨h1, hT, hli, hlt⟩ := h
  subst hT hli hlt
  have hci : c = i := Hcj.1.trans hi
  subst hci
  obtain ⟨hp0, h2, h3, h4⟩ := Hown
  have hpv : ac.cfg.preVote = true := by
    rw [hpvd] at hp0; cases h : ac.cfg.preVote <;> simp_all
  have hfit := repFits_send (antSCV ac γa γr k c) (r + 1) go!"prevote" (nameV j) (pvReqV rq)
    (antSCV_name ac hsz γa γr k c hik) (by decide) (by have := nameV_len j; omega) (by simp [pvReqV, logN])
  have hev : evSendV go!"prevote" (nameV j) (pvReqV rq) = evSend go!"prevote" (nameOf j)
      (rvReqOf (uint.nat rq.Term') (uint.nat rq.LastLogIndex') (uint.nat rq.LastLogTerm')) := by
    rw [pvReqV_eq rq h2 h3 h4]; rfl
  rw [hev] at hfit ⊢
  have hcp : CpOk (atNode (nameOf c) (evSend go!"prevote" (nameOf j)
      (rvReqOf (uint.nat rq.Term') (uint.nat rq.LastLogIndex') (uint.nat rq.LastLogTerm')))) cpNone :=
    cpOk_noAE (by show (go!"prevote" : Str) ≠ go!"snapshot"; decide)
      (by show (go!"prevote" : Str) ≠ go!"append"; decide) (by show (go!"prevote" : Str) ≠ go!"heartbeat"; decide)
      (by show (go!"rpc.send" : Str) ≠ go!"rpc.reply"; decide)
  have hC : RepAccL ac γr c (evSend go!"prevote" (nameOf j)
      (rvReqOf (uint.nat rq.Term') (uint.nat rq.LastLogIndex') (uint.nat rq.LastLogTerm'))) (fun v => v)
      iprop(gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf c)) ∗
        PvSendH ac γr c (uint.nat rq.Term') (uint.nat rq.LastLogIndex') (uint.nat rq.LastLogTerm') e)
      (fun v => iprop(⌜v.ann = none⌝ ∗ roleG γr c v.role ∗ tokSet ac.γ (viewToks c v) ∗
        (tokF ac.γ (.fact (pvFactOf c (uint.nat rq.Term') (uint.nat rq.LastLogIndex') (uint.nat rq.LastLogTerm'))) ∨
          deadA ac.γ c e))) := by
    intro v
    iintro ⟨%hann, Hrole, #Hvt, Hv, #Hg', #Hrd', HH'⟩
    iunfold PvSendH at HH'
    imod HH' $$ %v %hann Hrole Hv with ⟨Hok, Hrole, Hv⟩
    imod gprot.psLb_get ⊤ CoPset.subseteq_top ac.γg $$ Hg' with ⟨%σ1, -, #Hlb⟩
    icases Hok with (%hok | #Hd)
    · imodintro
      iexists [.ready (nameOf c)], [.fact (pvFactOf c (uint.nat rq.Term') (uint.nat rq.LastLogIndex')
        (uint.nat rq.LastLogTerm'))], (fun _ => True), cpNone, σ1
      isplitr
      · ipureintro
        exact ⟨(accOk_sendPrevoteF sim_sendPrevoteF_ok ac.cfg c j v _ _ _ hpv hok).c _, aStableT_true c v,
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
      ileft
      iapply tokSet_elem _ _ _ List.mem_cons_self; iexact Hnt
    · imodintro
      iexists [.ready (nameOf c)], [], (fun _ => True), cpNone, σ1
      isplitr
      · ipureintro
        exact ⟨(accOk_sendPrevote simLaws.sendPrevote ac.cfg c j v _ _ _ hpv).c _, aStableT_true c v, trivial, hcp,
          rfl⟩
      isplitr
      · iapply tokSet_one; iexact Hrd'
      isplitr
      · simp only [cpNone, cpTkO]; itrivial
      iframe Hlb Hv
      iintro - -
      simp only []
      iframe Hrole Hvt
      isplitr
      · ipureintro; exact hann
      iright; iexact Hd
  iapply antV_reportKeepL ac simLaws.sync hL hE' γa γr k c hik hk _ (fun v => v)
    (by show go!"rpc.send" ≠ go!"boot"; decide) _ _ hC r hfit
  iframe Hinv Hg Hrd HH
  iintro %r' HR Ht
  imodintro
  isplitl [HR]
  · iexact HR
  simp only [antWa, antWaReq]
  iframe Hc Ht
  ipureintro; exact ⟨fun h => Hcj.2 (by rw [hi]; exact h.symm), h2, h3, h4⟩

/-- (helper hu: §12.6.2 S1) **A pre-vote's sync** (`ant_syncGenE` at the request's epoch): the role reported
`candidate` within the live epoch (`seenA`), or the epoch closed. -/
theorem ant_pvSync [sem : go.Semantics] [rsem : github_com.hashicorp.raft.Assumptions] (ac : AntCtx GF)
    (hs : sim_sync.law) (hL : LinkSync ac)
    (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (γa γr : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hfx : ac.γg.cfgFixed = true) (γo : GName) (γd : RoleD) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (hk : k + 1 < 2 ^ 64) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i)
    (hrR : tc.roleR = antRoleR ac.γ ac.γg γr γo i) (hcell : tc.cellR = cellH ac.γ i)
    (hel : ElAt tc.rc i ac.γ ac.γg γd) (hi : tc.i = i)
    (hresp : tc.rc.hk.net.resp = fun j m ok _ => respTok ac.γ j m ok) (hsz : AntSizes ac) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI ac.γ ac.γg γr γo γd tc.rc i) ∗
      inv antCrN (srvCrashTok tc.rc) ∗ srvDurInvRaw ac.γg tc.rc i ⊢
      □ ∀ (e T li lt : Nat), tc.rc.hk.elect.pvRd tc.i e T li lt -∗
        syncStep tc iprop(seenA ac.γ i e ∨ deadA ac.γ i e) := by
  iintro #⟨Hinv, Hg, Hrd, Hsi, Hcr, Hdi⟩ !> %e %T %li %lt #Hprd
  rw [hi, hel.rd]
  iapply ant_syncGenE ac hs hL hE' γa γr hlk hfx γo γd k i hik hk tc hsc hrR hcell hel hi hresp hsz
    (pvRdA ac.γ i e T li lt) _ (fun _ => pvRdA ac.γ i e T li lt) (some (e, T, li, lt))
    (fun st => by iintro ⟨#H, Hc⟩; iframe H Hc)
    (fun st opn pin lt0 role _ hr => by
      iintro ⟨#Hsi', -, #Hrd', #Hpk, Hq, Hx⟩
      dsimp only [pkOut]
      icases Hpk with (%hc | #Hd)
      · subst hc
        rw [roleNameV_stCandidate] at hr
        subst hr
        imod roleSI_seen ac.γ ac.γg γr γo γd tc.rc i opn pin lt0 e T li lt $$ [Hsi' Hx Hq Hrd'] with ⟨Hx, Hq, #HQ⟩
        · iframe Hsi' Hx Hq Hrd'
        imodintro
        iframe Hq HQ
        iexists _, _; iexact Hx
      · imodintro
        iframe Hq
        isplitl [Hx]
        · iexists _, _; iexact Hx
        iright; iexact Hd)
  iframe Hinv Hg Hrd Hsi Hcr Hdi Hprd
  dsimp only [pvRdO]; iexact Hprd

/-- **The deployment's `pvLaw`** (over the wire `antWa`; helper hu: §12.6.2): the sync's result `seenA ∨ deadA` of
the request's epoch, its send (`ant_pvSendF` over `pvSendH_of`), return and fail. -/
theorem ant_pvLawE [sem : go.Semantics] [rsem : github_com.hashicorp.raft.Assumptions]
    [tsem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions] (ac : AntCtx GF)
    (hL : LinkSync ac) (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (γa γr : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hfx : ac.γg.cfgFixed = true) (γo : GName) (γd : RoleD) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (hk : k + 1 < 2 ^ 64) (hsz : AntSizes ac) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i)
    (hγ : tc.γ = ac.γg) (hrR : tc.roleR = antRoleR ac.γ ac.γg γr γo i) (hcell : tc.cellR = cellH ac.γ i)
    (hel : ElAt tc.rc i ac.γ ac.γg γd) (hi : tc.i = i) (hresp : tc.rc.hk.net.resp = fun j m ok _ => respTok ac.γ j m ok)
    (req flight : SID → NetMsg → IProp GF) (done : SID → NetMsg → SpscNames → Bool → Nat → IProp GF)
    {chan : SID → NetMsg → SpscNames → IProp GF} {tie tieC : SID → GName → IProp GF}
    (hnet : tc.rc.hk.net = (tracerHooks ac.γ req flight done chan tie tieC).net) (hpvd : tc.rc.pvd = !ac.cfg.preVote) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI ac.γ ac.γg γr γo γd tc.rc i) ∗
      inv antCrN (srvCrashTok tc.rc) ∗ srvDurInvRaw ac.γg tc.rc i ⊢ pvLaw tc (antWa ac.γ ac.γg) := by
  iintro #⟨Hinv, Hg, Hrd, Hsi, Hcr, Hdi⟩
  ihave ⟨-, -, #Hf, -⟩ := ant_failLawsV ac hL hE' γa γr k i hik hk hsz tc hsc hγ $$ [Hinv Hg Hrd]
  · iframe Hinv Hg Hrd
  ihave #Hy := ant_pvSync ac simLaws.sync hL hE' γa γr hlk hfx γo γd k i hik hk tc hsc hrR hcell hel hi hresp hsz
    $$ [Hinv Hg Hrd Hsi Hcr Hdi]
  · iframe Hinv Hg Hrd Hsi Hcr Hdi
  ihave #H1 := ant_pvSendF ac hL hE' γa γr k i hik hk hsz tc hsc hγ hpvd hi $$ [Hinv Hg Hrd]
  · iframe Hinv Hg Hrd
  ihave #H2 := ant_pvReturn ac hL hE' γa γr k i hik hk hsz tc hsc hγ (antWa ac.γ ac.γg)
    (antWa_resp ac.γ ac.γg tc.rc.hk req flight done hnet) $$ [Hinv Hg Hrd]
  · iframe Hinv Hg Hrd
  unfold pvLaw
  iexists (fun e => iprop(seenA ac.γ i e ∨ deadA ac.γ i e))
  isplitr
  · iexact Hy
  isplitr
  · iintro !> %j %rq %c %T %li %lt %e %r #Hj #Hrq %Hown %Hcj #Hc #Hprd #HQ
    have hci : c = i := Hcj.1.trans hi
    subst hci
    rw [hel.rd]
    ihave #HQ' : iprop(seenA ac.γ c e ∨ deadA ac.γ c e) $$ []
    · iexact HQ
    iapply H1 $$ %j %rq %c %T %li %lt %e %r Hj Hrq %Hown %Hcj Hc
    iapply pvSendH_of ac γr γo γd tc.rc k c hik e T li lt
    iframe Hsi Hinv HQ' Hprd
  iframe H2 Hf

end tracer

end HraftAnt
end EtcdGrove
end Perennial
