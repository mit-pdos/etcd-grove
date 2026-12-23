/-
Lean-first (no Rocq counterpart). #33 parity B2, driver group E (the synchronous `node.drain`): pieces
of `drainSyncB2.stmt`'s proof (`DrainB2Sync.lean`) that do not depend on the vote-before-enter design
(the Sim's restated `antSim_readyS_in`, lead decision, round 27): the silent branch's view step
(`view_silentB2`, `view_quietPB2`'s over `AntSim.antSim_silentD_in`).
-/
module

public import Proof.AbstractBullets
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2Sync
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2Quiet
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.QuietD
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.ReadyS
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2Common
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.RangeRo
public import Proof.ReceiptTactics
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__announce
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__emit
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__parts
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__reportCause
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__saveDisk
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__stateEv
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__storeSave
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.withByRole

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -11% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- `roleProto` names the leader only for `StateLeader`. -/
theorem roleProto_leader {t : w64} (h : roleProto t = .leader) : t = StateLeader := by
  unfold roleProto at h
  by_cases h1 : t = StateCandidate
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : t = StateLeader
  · exact h2
  rw [if_neg h2] at h; cases h

/-- **A sync `ready` report's B2 step** (`antSim_readyS_in.stmt` in `report_updB2`'s shape): at a
reported `Ready` that is not a `-parallel` leader's (`ReachIn` over the lower bounds, `ReadyOutP`),
raft's facts grown by the `Ready`'s but its vote (`ReadyFactsNV`) and the disk's vote certified
(`DurVoteIn`); the view the `Ready`'s (`afterReady`). -/
theorem readySHstepD {R : AntSim.RunCfg} {dec : CCDec}
    {Adm : List EntryM → CCState → Prop} (msk : AntSim.SimMask) (hmsk : msk ≤ AntSim.mskB2)
    (j : Fin R.N) (v : AntSim.NodeView) (r₁ : RState) (rd : AntSim.ReadyD)
    (net₀ : List Msg) (xnet₀ : List XMsg)
    (hinm : ∀ S V net xnet, AntSim.AntSimD R dec S V net xnet → AntSim.InMask msk R net xnet)
    (hasync : R.md.async = false) (hbat : R.drv.batch = false)
    (hreach : AntSim.ReachIn msk R dec Adm net₀ xnet₀ j v r₁) (hout : AntSim.ReadyOutP R j v r₁ rd)
    (hnp : ¬ (R.drv.parallel = true ∧ rd.role = .leader)) (hsnap : rd.snap = none)
    (hrep : AntSim.Reported v rd) (htold : AntSim.Told v) (hterm : AntSim.TermRoom v)
    (hmems : v.mems = []) (hparts : v.parts = []) (hlt : AntSim.LogTermsLe r₁.p) :
    ∀ (evs : List AntCheck.Event) (S : AntCheck.State) (V : Fin R.N → AntSim.NodeView)
      (net : List Msg) (xnet : List XMsg) (G0 G : AntSim.RaftFacts),
      AntSim.SimPreD R dec S V net xnet evs G0 → (∀ i : Fin R.N, (V i).r.full ∈ G0.logs) →
      (FactsLe R G0 G ∧ AntSim.RaftLaws G ∧ AntSim.ReadyFactsNV G (AntSim.nodeId j) r₁ ∧
        AntSim.DurVoteIn G (AntSim.nodeId j) v.dur) →
      V j = v → net₀ <+: net → xnet₀ <+: xnet →
      AntSim.SimStepD R dec evs G
          (AntSim.evReady (AntSim.nodeId j) v.byE (AntSim.roleStr rd.pre rd.role) rd.term rd.vote
            rd.commit rd.ents)
          (AntSim.setV V j (v.afterReady r₁ rd)) (net ++ []) (xnet ++ []) ∧
        AntSim.RaftLaws G ∧
        ∀ i : Fin R.N, (AntSim.setV V j (v.afterReady r₁ rd) i).r.full ∈ G.logs := by
  intro evs S V net xnet G0 G hpre hlogs ⟨hle, hL, hrf, hdv⟩ hVj hn hx
  subst hVj
  have hpre' : AntSim.SimPreD R dec S V net xnet evs G :=
    ⟨hpre.1, hpre.2.1, hL, globalOk_mono hpre.2.2.2 hle⟩
  refine ⟨?_, hL, setV_logs hlogs hle.2.2.2.1 hrf.1⟩
  simp only [List.append_nil]
  exact AntSim.antSim_readyS_in msk hmsk R dec S V net xnet evs G j r₁ rd Adm (hinm S V net xnet hpre.2.1)
    hpre' hasync hbat hmems hparts (hreach.mono hn hx) hout hnp hsnap hrep htold hrf hdv hterm hlt

/-- `ReadyFacts` from its vote-free part and the disk's vote, at a `Ready` of the disk's term and vote. -/
theorem readyFacts_of_nv {G : AntSim.RaftFacts} {id : w64} {r : RState} {d : AntSim.DurW}
    (h : AntSim.ReadyFactsNV G id r) (hv : AntSim.DurVoteIn G id d) (ht : r.p.term = d.term)
    (hvo : r.p.vote = d.vote) : AntSim.ReadyFacts G id r := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, fun h0 => ?_⟩
  rw [hvo] at h0
  rw [ht, hvo]
  exact hv h0

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]

/-- **The transfer messages' `XPendOk`** from their early certificates (`RawNode.Ready.form`'s
`HearlyX`, `drainPreB2`'s): `xPend_of_msgs` over the transfer messages only. -/
theorem xPend_of_early {R : AntSim.RunCfg} (γr : RaftNames) (md : RnMode) (id : w64) (p : PState)
    (ms : List QMsg)
    (hok : ∀ q ∈ ms, ∀ x, xmsgOf q.st = some x → XReadyOk γr md id p x)
    (hacks : ∀ a : w64, (γr.reAcks !! a).isSome → ∃ j : Fin R.N, a = AntSim.nodeId j)
    (hwins : ∀ a : w64, (γr.reWins !! a).isSome → ∃ j : Fin R.N, a = AntSim.nodeId j) :
    ([∗list] q ∈ ms, ⌜(xmsgOf q.st).isSome⌝ -∗ isRaftMsg (GF := GF) γr id q.st) ⊢
      ⌜∀ x ∈ ms.filterMap (fun q => xmsgOf q.st), AntSim.XPendOk R.N id p x⌝ := by
  induction ms with
  | nil => iintro -; ipureintro; intro x hx; simp at hx
  | cons q ms ih =>
    iintro ⟨Hq, Hms⟩
    ihave %Hr := ih (fun q' hq' => hok q' (List.mem_cons_of_mem _ hq')) $$ Hms
    cases hq : xmsgOf q.st with
    | none =>
      ipureintro
      intro x hx
      rw [List.filterMap_cons, hq] at hx
      exact Hr x hx
    | some y =>
      ihave #Hq' := Hq $$ %(by simp)
      ihave %Hc := isRaftMsg_xdst γr id q.st $$ Hq'
      ipureintro
      intro x hx
      rw [List.filterMap_cons, hq] at hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · have hxo := hok q List.mem_cons_self x hq
        have hd := xdst_server (R := R) hq Hc hacks hwins hxo.2.2.1
        exact xPendOk_of hxo (fun _ => hd) (fun _ => hd)
      · exact Hr x hx'

/-- **A sync `Ready`'s facts without its vote** (`readyExt_b1`'s, raft's vote certified only at the
`Ready`'s enter): the `Ready`'s state's facts but its vote (`ReadyFactsNV`, read from the node's
`rawNode` laws), and the vote of the durable state `S` (`rawNode_vote`), the disk's `dw`
(`DurVoteIn`). -/
theorem readyExtNV (h_wf : rawNode_wf.law (GF := GF) (hG := hG))
    (h_recs : rawNode_logRecs.law (GF := GF) (hG := hG))
    (h_ld : rawNode_leader.law (GF := GF) (hG := hG))
    (h_vote : rawNode_vote.law (GF := GF) (hG := hG))
    (h_cm : rawNode_commit.law (GF := GF) (hG := hG))
    (h_cmd : rawNode_committed.law (GF := GF) (hG := hG))
    (h_inv : rawNode_commitInv.law (GF := GF) (hG := hG))
    (γ : AntNames) (j : Fin γ.R.N) (md : RnMode) (hsn : md.snapshots = false)
    (hcc : md.confChanges = false) (hfw : md.forwarding = false) (has : md.async = false)
    (rn : Loc) (rs : RNState) (r : RState) (qs : List Msg) (ip : Nat) (S : RaftState)
    (dw : AntSim.DurW) (hfp : r.fp = []) (hS : S.term = dw.term ∧ S.vote = dw.vote)
    (hboot : γ.raft.raftNames.reBoot = AntSim.bootLog γ.R)
    (hns : (↑(raftN γ.raft.raftNames) : CoPset) ⊆ ⊤ \ ↑antN) :
    rawNode (GF := GF) γ.raft.raftNames md rn (AntSim.nodeId j) rs r qs ip ∗
        ownDurGhost γ.raft.raftNames (AntSim.nodeId j) S ⊢
      |={⊤}=> □ factsExt γ (fun G0 G => FactsLe γ.R G0 G ∧ AntSim.RaftLaws G ∧
          AntSim.ReadyFactsNV G (AntSim.nodeId j) r ∧ AntSim.DurVoteIn G (AntSim.nodeId j) dw) ∗
        rawNode γ.raft.raftNames md rn (AntSim.nodeId j) rs r qs ip ∗
        ownDurGhost γ.raft.raftNames (AntSim.nodeId j) S := by
  iintro ⟨Hrn, HD⟩
  iapply fupd_mask_mono (E1 := ↑(raftN γ.raft.raftNames)) CoPset.subseteq_top
  ihave ⟨%Hwf, Hrn⟩ := h_wf md hsn hcc has _ rn _ rs r qs ip $$ Hrn
  ihave ⟨#HrL, Hrn⟩ := h_recs md hsn hcc has _ rn _ rs r qs ip $$ Hrn
  ihave ⟨#Hld, Hrn⟩ := h_ld md hsn hcc has _ rn _ rs r qs ip $$ Hrn
  ihave ⟨#Hcm, Hrn⟩ := h_cm md hsn hcc has _ rn _ rs r qs ip $$ Hrn
  ihave ⟨#Hinv, Hrn⟩ := h_inv md hsn hcc has _ rn _ rs r qs ip $$ Hrn
  imod h_cmd md hsn hcc has _ rn _ rs r qs ip $$ Hrn with ⟨#Hcd, Hrn⟩
  imod h_vote _ _ S $$ HD with ⟨#Hv, HD⟩
  obtain ⟨hwf, hcle, -⟩ := Hwf
  have hcle' : uint.Z r.p.commit ≤ (r.p.log.length : Int) := by
    unfold plogLastIndexZ at hcle; rw [base0_index] at hcle; omega
  let r' : RState := { r with p := { r.p with vote := W64 0 } }
  ihave #Hs : readySrcB1 (GF := GF) γ.R γ.raft.raftNames (AntSim.nodeId j) r'.p r'.p.vote $$ []
  · iunfold readySrcB1
    iframe Hinv HrL Hcm Hcd Hld
    isplitl
    · imodintro
      iintro %h0
      exact absurd rfl h0
    · ipureintro; exact ⟨hwf, hcle', hboot⟩
  ihave #Hv' : □ (⌜dw.vote ≠ W64 0⌝ -∗ isVote γ.raft.raftNames (AntSim.nodeId j) dw.term dw.vote) $$ []
  · rw [← hS.1, ← hS.2]; iexact Hv
  imodintro
  iframe Hrn HD
  imodintro
  ihave #Hext := readyExt_src γ (AntSim.nodeId j) r' hfp hns $$ Hs
  iunfold factsExt
  iintro %G0 %hL0 #HF0
  ihave ⟨%G1, #HF1, %H1⟩ := raftFacts_optVote γ.R γ.raft.raftNames G0 (AntSim.nodeId j) dw.term dw.vote
    hL0 $$ [HF0 Hv']
  · iframe HF0 Hv'
  iunfold factsExt at Hext
  imod Hext $$ %G1 %H1.1 HF1 with ⟨%G2, #HF2, %H2⟩
  imodintro
  iexists G2
  iframe HF2
  ipureintro
  obtain ⟨hle2, hL2, hrf⟩ := H2
  exact ⟨H1.2.1.trans hle2, hL2, ⟨hrf.1, hrf.2.1, hrf.2.2.1, hrf.2.2.2.1, hrf.2.2.2.2.1⟩,
    fun hv => hle2.2.2.1 _ (H1.2.2 hv)⟩

/-- **A synchronous `Ready` the harness does not report, in the run's invariant**
(`antSim_silentD_in`; not a `-parallel` leader's): at a view with no `mem` record and no split write,
reached from the sent lists' lower bounds, the view moves to the drain phase (`drainOf`); raft's facts
grow to the `Ready`'s (`factsExt`). -/
theorem view_silentB2 (h_vu : view_update.law (GF := GF)) (msk : AntSim.SimMask)
    (hmsk : msk ≤ AntSim.mskB2) (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (q : Qp)
    (v : AntSim.NodeView) (r₁ : RState) (rd : AntSim.ReadyD) (net₀ : List Msg) (xnet₀ : List XMsg)
    {Adm : List EntryM → CCState → Prop}
    (hinm : ∀ S V net xnet, AntSim.AntSimD γ.R γ.dec S V net xnet → AntSim.InMask msk γ.R net xnet)
    (has : γ.R.md.async = false) (hbt : γ.R.drv.batch = false)
    (hm : v.mems = []) (hparts : v.parts = [])
    (hreach : AntSim.ReachIn msk γ.R γ.dec Adm net₀ xnet₀ j v r₁)
    (hout : AntSim.ReadyOutP γ.R j v r₁ rd) (hnp : ¬ (γ.R.drv.parallel = true ∧ rd.role = .leader))
    (hsnap : rd.snap = none)
    (hrep : ¬ AntSim.Reported v rd) (ht : r₁.p.term = v.dur.term) (hvo : r₁.p.vote = v.dur.vote) :
    antClusterB2 (GF := GF) c γ ∗ sentLb γ.toAntNames net₀ ∗ xsentLb γ.toAntNames xnet₀ ∗
        □ factsExt γ.toAntNames (fun G0 G => FactsLe γ.R G0 G ∧ AntSim.RaftLaws G ∧
          AntSim.ReadyFactsNV G (AntSim.nodeId j) r₁ ∧ AntSim.DurVoteIn G (AntSim.nodeId j) v.dur) ∗
        viewFrag γ.toAntNames j v ∗ runLive γ q ⊢
      |={⊤}=> viewFrag γ.toAntNames j (v.drainOf r₁ rd) ∗ runLive γ q := by
  iintro ⟨#Hc, #Hlb, #Hxlb, #Hext, Hv, Hl⟩
  ihave #Hc' := Hc
  iunfold antClusterB2 at Hc'
  icases Hc' with ⟨%cfg, %r, %ns, %stop, -, -, -, -, -, -, -, -, -, -, -, #Hinv, %Hrf, -⟩
  iunfold sentLb at Hlb
  iunfold xsentLb at Hxlb
  iinv Hinv with >Hi Hclose
  iunfold antInvB2 at Hi
  icases Hi with (Hi | Hover)
  · iunfold antOpenB2 at Hi
    icases Hi with ⟨%evs, %S, %V, %net, %xnet, %G0, Hstr, Hviews, Hnet, Hxnet, %Hpure, #HF0⟩
    iunfold factsExt at Hext
    imod Hext $$ %G0 %Hpure.2.1 HF0 with ⟨%G, #HF, %HQ⟩
    ihave %Hpre := mono_list_auth_lb_valid (GF := GF) γ.sent 1 net net₀ $$ Hnet Hlb
    ihave %Hxpre := mono_list_auth_lb_valid (GF := GF) γ.xsent 1 xnet xnet₀ $$ Hxnet Hxlb
    imod h_vu (⊤ \ ↑antN) γ.toAntNames j V v (v.drainOf r₁ rd) $$ [Hv Hviews] with
      ⟨%HVj, Hv, Hviews⟩
    · iframe Hv Hviews
    obtain ⟨⟨hP, hA, hB, hCB, hC⟩, -, hG0, hlogs⟩ := Hpure
    obtain ⟨hle, hL, hNV, hDV⟩ := HQ
    have hRF := readyFacts_of_nv hNV hDV ht hvo
    have hin := hinm S V net xnet hA
    subst HVj
    have hA' := AntSim.antSim_silentD_in msk hmsk γ.R γ.dec S V net xnet G j r₁ rd Adm hin hA hL
      (globalOk_mono hG0 hle) has hbt hm hparts (hreach.mono Hpre.2 Hxpre.2) hout hnp hsnap
      hrep hRF
    imod Hclose $$ [Hstr Hviews Hnet Hxnet] with -
    · inext
      iunfold antInvB2
      ileft
      iunfold antOpenB2
      iexists evs, S, AntSim.setV V j ((V j).drainOf r₁ rd), net, xnet, G
      iframe Hstr Hviews Hnet Hxnet HF
      ipureintro
      refine ⟨⟨hP, hA', hB, hCB, hC⟩, hL, AntSim.globalOkV_congr (globalOk_mono hG0 hle) (AntSim.diskVote_setV rfl rfl), ?_⟩
      intro i
      unfold AntSim.setV
      split
      · exact hRF.1
      · exact hle.2.2.2.1 _ (hlogs i)
    imodintro
    iframe Hv Hl
  · iexfalso
    iapply runLive_excl γ q
    iframe Hl Hover

set_option maxHeartbeats 8000000 in
attribute [-instance] pure_wp_slice_for_range in
/-- **`drainSyncB2.stmt`** (`drain`'s `else if write || role != n.role { … }` under B2). -/
theorem drainSyncB2
    (h_vu : view_update.law (GF := GF))
    (h_wf : rawNode_wf.law (GF := GF) (hG := hG))
    (h_recs : rawNode_logRecs.law (GF := GF) (hG := hG))
    (h_ld : rawNode_leader.law (GF := GF) (hG := hG))
    (h_vote : rawNode_vote.law (GF := GF) (hG := hG))
    (h_cm : rawNode_commit.law (GF := GF) (hG := hG))
    (h_cmd : rawNode_committed.law (GF := GF) (hG := hG))
    (h_inv : rawNode_commitInv.law (GF := GF) (hG := hG))
    (h_ttc : rawNode_term_tc.law (GF := GF) (hG := hG))
    (h_tlp : rnTermLB_persistent.law (GF := GF) (hG := hG))
    (h_app : rawNode_appended.law (GF := GF) (hG := hG))
    (h_lt : rawNode_logTerms.law (GF := GF) (hG := hG))
    (wp_reportCause : node.reportCause.specB2 (GF := GF) (hG := hG))
    (wp_stateEv : node.stateEv.specB2 (GF := GF) (hG := hG))
    (wp_withByRole : withByRole.spec (GF := GF) (hG := hG))
    (wp_emit : node.emit.specB2 (GF := GF) (hG := hG))
    (wp_announce : node.announce.specB2 (GF := GF) (hG := hG))
    (wp_saveDisk : node.saveDisk.specB2 (GF := GF) (hG := hG))
    (wp_storeSave : node.storeSave.spec (GF := GF) (hG := hG))
    (wp_parts : node.parts.specB2 (GF := GF) (hG := hG)) :
    drainSyncB2.stmt (GF := GF) (hG := hG) := by
  intro _ np bp rdp hsp wrp rlp c n γ j I x g net₀ xnet₀ hsl hp wr b q Φ has hbt hspl hnpl hhp1 hhp2
    hhne hwr hbr
  haveI := h_tlp γ.raft I.rs.tc
  iintro ⟨#Hpkg, #Hc, #Hn, %Hb2, Hnp, Hbp, Hrdp, Hhsp, Hwrp, Hrlp, Hpre, Hexit, Htok, HΦ⟩
  ihave #Hc' := Hc
  iunfold antClusterB2 at Hc'
  icases Hc' with ⟨%cfg, %r, %ns, %stop, -, -, %Hmode, -, -, -, -, -, -, -, -, -, -, -, -, -, %Hγ, -⟩
  iunfold drainPreB2 at Hpre
  icases Hpre with ⟨Hrn, Hraw, Hrest, Hgv, Hdur, Henter, #Hhard, #Hents, Hrout, #Hce, Hrs, #Hrsr,
    Hmsgs, Hcap, Hown, -, #HearlyX, %Hpure⟩
  iunfold loopRestB2 at Hrest
  icases Hrest with ⟨%d, %ms, %cl, %csl, %role, %applied, %fuse, %dk, %si, %hn, #Hd, Hms, Hrole, Hhs,
    Hcause, Happl, Hconf, Hkill, Hv, Hdisk, %Hvn, Hstor, %Hsto, #Htlb, Hbud, %Hhold, Hmem, #Hhsro,
    %Hpv, #Hcs, #Hrq, %Hc0, #Hlb, #Hxlb, Hco⟩
  iunfold nodeExitB2 at Hexit
  icases Hexit with ⟨Hl, Hadd⟩
  obtain ⟨hROm, hfull, hok⟩ := Hpure.2
  have hreach := Hpure.1
  ihave %Hxp := xPend_of_early (R := γ.R) γ.raft.raftNames γ.R.md (AntSim.nodeId j) I.r.p I.ms
    (fun q hq x hx => (hok.2.2.2.2.2.2.2.1 q hq x hx).1) Hγ.1 Hγ.2.1 $$ HearlyX
  obtain ⟨hRO, hmok⟩ := hROm Hxp
  rw [has] at hreach
  simp only [Bool.false_eq_true, ↓reduceIte] at hreach
  have hinm := inMask_b2_run (dec := γ.dec) Hmode.2 Hb2 has hspl
  obtain ⟨hasR, hbtR⟩ := rMd_sync_b2 Hmode.2 has hbt
  obtain ⟨hn0, hdk0, hparts0⟩ := Hpv.2.2.2.2 has
  icases nodeMemB2_mems_nil γ j n I.v x g _ _ _ has hbt $$ Hmem with ⟨%Hmems0, Hmem⟩
  imod drain_peekRecsB2 h_vu AntSim.mskB2 c γ j q I.v net₀ xnet₀ hinm $$ [$Hc $Hlb $Hxlb $Hv $Hl]
    with ⟨%Hpk, #Hvrec, %Hvidx, Hv, Hl⟩
  obtain ⟨S₀, netS, xnetS, hn0', hx0', hin0, hnet0, hok0⟩ := Hpk
  obtain ⟨hs, hcc, hfw⟩ := rMd_flags_b2 Hmode.2 Hb2
  have hreach0 := hreach.mono hn0' hx0'
  have hdurv : I.v.dur = AntSim.durOf I.v.r := by
    have hdf : AntSim.DiskFold I.v := hok0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have := hdf hparts0; rw [Hmems0] at this; exact this
  have hout := hok.2.2.2.2.1
  have hS : I.rs.dur.term = I.v.dur.term ∧ I.rs.dur.vote = I.v.dur.vote := by
    have h1 := Hhold.1.2.2.2.1
    have h2 := Hhold.1.2.2.2.2.1
    simp only [diskContents] at h1 h2
    rw [hdk0] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  obtain ⟨hsn0, -, -⟩ := AntSim.InMask.b2 mskB2_refl hin0
  have hfp : (rAccepted I.r).fp = [] :=
    (AntSim.reach_fpD mskB2_refl hin0 hbtR hok0 hreach0).trans ((AntSim.nodeOkD_factsS hok0).2.1 hsn0).2.1
  imod readyExtNV h_wf h_recs h_ld h_vote h_cm h_cmd h_inv γ.toAntNames j γ.R.md hs hcc hfw hasR I.rn
    I.rs₁ (rAccepted I.r) I.qs I.ip I.rs.dur I.v.dur hfp hS Hγ.2.2.2.1 Hγ.2.2.2.2.1 $$ [$Hraw $Hdur]
    with ⟨#Hext, Hraw, Hdur⟩
  icases h_ttc γ.R.md hs hcc hasR _ _ _ _ _ _ _ $$ Hraw with ⟨%Httc, Hraw⟩
  icases h_lt γ.R.md hs hcc hasR _ _ _ _ _ _ _ $$ Hraw with ⟨%Hlt, Hraw⟩
  have hlt : AntSim.LogTermsLe I.r.p := Hlt
  ihave #Hents' := entsROz_entsRO _ _ _ $$ Hents
  ihave %Heslen := entsPts_len _ _ _ $$ Hents'
  obtain ⟨rdD, hrdD⟩ : ∃ y, y = readyDOf I.r (roleAfter I.rs.role I.ss) I.es I.ce I.ms I.qs I.sts :=
    ⟨_, rfl⟩
  rw [← hrdD] at hRO
  imod drain_peekShapeB2 h_vu AntSim.mskB2 mskB2_refl c γ j q I.v I.r rdD net₀ xnet₀ hinm hasR hbtR
    Hmems0 hparts0 hreach hRO Hvn.1.1 (fun m h => (Hvn.1.2 m h).1) $$ [$Hc $Hlb $Hxlb $Hv $Hl]
    with ⟨%Hshape, Hv, Hl⟩
  imod commit_peekB2 h_vu AntSim.mskB2 mskB2_refl c γ j q I.v I.r net₀ xnet₀ hinm Hmems0 hparts0 hreach
    $$ [$Hc $Hlb $Hxlb $Hv $Hl] with ⟨%hcm, Hv, Hl⟩
  have hesMem : ∀ e ∈ I.es, e ∈ I.r.full := by
    intro e he
    obtain ⟨e0, he0⟩ : ∃ e0, I.es.head? = some e0 := by
      cases hes : I.es with
      | nil => rw [hes] at he; cases he
      | cons a _ => exact ⟨a, rfl⟩
    have h1 := (hRO.2.2.2.2.2.2.1 e0 (by rw [hrdD]; exact he0)).1
    rw [h1]; exact List.mem_append_right _ (by rw [hrdD]; exact he)
  have hesNorm : AllNormal I.es := fun e he => Hshape.1 e (hesMem e he)
  -- the report's facts
  have hrole0 : role = AntSim.roleS I.v := Hpv.2.1
  have hRepIff : (HsNew I.h ∨ ¬ I.es = [] ∨ roleStr (roleAfter I.rs.role I.ss) ≠ role) ↔
      AntSim.Reported I.v rdD := by
    rw [hrdD, hrole0]
    exact reported_iff hok.1 hout.2.1 hhne hout.1.1 rfl
  have hrdT : rdD.term = I.r.p.term ∧ rdD.vote = I.r.p.vote ∧ rdD.commit = I.r.p.commit ∧
      rdD.ents = I.es ∧ rdD.snap = none := by
    subst hrdD; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hrs : AntSim.roleStr rdD.pre rdD.role = roleStr (roleAfter I.rs.role I.ss) := by
    rw [hrdD]; exact readyDOf_roleStr hout.1.1
  have hnpR : ¬ (γ.R.drv.parallel = true ∧ rdD.role = .leader) := by
    rintro ⟨h1, h2⟩
    apply hnpl
    have hpm := Hmode.2.2.2.2.2.2
    rw [hpm] at h1
    refine ⟨h1, roleProto_leader ?_⟩
    rw [hout.1.1, ← h2, hrdD]; rfl
  have hsn := hok.2.2.2.2.2.2.2.2.2.2.2.1
  have htcb : uint.Z I.rs.tc < 2 ^ 61 := hok.2.2.2.2.2.2.2.2.2.2.1
  have htc' : uint.Z I.r.p.term < 2 ^ 61 := by
    have : uint.Z I.r.p.term ≤ uint.Z I.rs.tc := Httc
    omega
  have hesMemP : ∀ e ∈ I.es, e ∈ I.r.p.log := fun e he => hfull ▸ hesMem e he
  have hesN : ∀ e ∈ I.es, uint.Z e.Term' < 2 ^ 61 ∧ uint.Z e.Index' < 2 ^ 61 :=
    fun e he => hsn.2.2.2.2 e (hesMemP e he)
  have hH : phsNext I.rs.phs I.h = HardStateM.mk I.r.p.term I.r.p.vote I.r.p.commit := hout.2.1
  ihave #HhsH : hsRO (GF := GF) hp (HardStateM.mk I.r.p.term I.r.p.vote I.r.p.commit) $$ []
  · by_cases hE : HsNew I.h
    · rw [hhp1 hE, ← hH, phsNext_ne _ _ hE]
      ihave #Hhard' := Hhard
      iunfold hsOptC at Hhard'
      icases Hhard' with (%Hh0 | #Hhro)
      · exfalso; apply hE; rw [Hh0.2]; simp
      · iapply hsROC_hsRO _ _ $$ Hhro
    · rw [hhp2 hE, ← hH, phsNext_empty _ _ (Classical.not_not.mp hE), hok.1.1, ← hn0]
      iexact Hhsro
  haveI := h_tlp γ.raft I.rs₁.tc
  ihave #Htlb1 : rnTermLB (GF := GF) γ.raft I.rs₁.tc $$ []
  · iExactEq Htlb; rfl
  haveI := h_tlp γ.raft I.rs₂.tc
  ihave #Htlb2 : rnTermLB (GF := GF) γ.raft I.rs₂.tc $$ []
  · iExactEq Htlb; rfl
  ihave #Hext' : □ factsExt (GF := GF) γ.toAntNames (fun G0 G => FactsLe γ.R G0 G ∧ AntSim.RaftLaws G ∧
      AntSim.ReadyFactsNV G (AntSim.nodeId j) I.r ∧ AntSim.DurVoteIn G (AntSim.nodeId j) I.v.dur) $$ []
  · imodintro; iExactEq Hext; rfl
  icases entsRO_open_p _ _ $$ Hents' with ⟨%els, #Hsl, #Hbig⟩
  have hce0 : I.v.ce = [] := reachIn_ce hreach
  have hRst : γ.mode.Restarts' = false → fuse = W64 0 := Hvn.2.2
  have hvdt : I.v.ps.term = I.v.dur.term := by rw [hdurv]; rfl
  unfold github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node.drain.syncBodyE
  cases b
  · -- silent: nothing reported, the enter fired, the view the drain's
    have hb0 : ¬ (wr = true ∨ roleStr (roleAfter I.rs.role I.ss) ≠ AntSim.roleS I.v) := fun h => by
      have := hbr.2 h; cases this
    simp only [not_or, Classical.not_not] at hb0
    obtain ⟨hw0, hrl⟩ := hb0
    have hW : ¬ (HsNew I.h ∨ I.es ≠ []) := fun h => hw0 (hwr.2 h)
    simp only [not_or, Classical.not_not] at hW
    obtain ⟨hE, hes⟩ := hW
    have hnr : ¬ AntSim.Reported I.v rdD := fun h' => by
      rcases hRepIff.2 h' with h1 | h1 | h1
      · exact hE h1
      · exact h1 hes
      · rw [hrole0] at h1; exact h1 hrl
    have hph0 : HardStateM.mk I.r.p.term I.r.p.vote I.r.p.commit =
        HardStateM.mk I.v.dur.term I.v.dur.vote I.v.dur.commit := by
      rw [← hH, phsNext_empty _ _ (Classical.not_not.mp hE), hok.1.1]
    injection hph0 with ht0 hv0 hc0'
    have hoh0 : (none : Option HardStateM).getD (HardStateM.mk I.v.dur.term I.v.dur.vote I.v.dur.commit) =
        phsNext I.rs.phs I.h := by
      rw [Option.getD_none, phsNext_empty _ _ (Classical.not_not.mp hE), hok.1.1]
    have hsv0 : SaveOk I.v.dur I.es := by rw [hes]; intro e he; cases he
    have hHold0 := DrainIterB1.holds_saveW γ.toAntNames j I none hok (hdk0 ▸ Hhold.1) hoh0 hsv0 hcm Httc
    rw [hes] at hHold0
    iapply (wp_ncfupd _ _ (by rfl))
    unfold ncfupd
    iintro Hnc
    iunfold readyEnterB2 at Henter
    imod Henter $$ %⊤ %(1 : Qp) %CoPset.subseteq_top Hnc [$Hdur $Hgv] with
      ⟨Hnc, Hdur, Hgv, Hfree, Hdf, #Hmok⟩
    ihave Hrcpt : appendReceipt (GF := GF) I.rs₁.storage I.rs₁.unpersisted [] $$ []
    · iunfold appendReceipt; ileft; ipureintro; exact hes
    imod h_app γ.R.md hs hcc hasR γ.raft.raftNames I.rn (AntSim.nodeId j) I.rs₁ (rAccepted I.r) I.qs
      I.ip [] rfl (fun hh => absurd rfl hh) $$ Hraw Hrcpt with Hraw
    imod view_silentB2 h_vu AntSim.mskB2 mskB2_refl c γ j q I.v I.r rdD net₀ xnet₀ hinm hasR hbtR
      Hmems0 hparts0 hreach hRO hnpR hrdT.2.2.2.2 hnr ht0 hv0 $$ [$Hc $Hlb $Hxlb $Hext' $Hv $Hl]
      with ⟨Hv, Hl⟩
    imodintro
    iframe Hnc
    wp_auto
    have hnil : I.es = [] → I.r.full = I.v.dur.log := fun hes' =>
      hRO.2.2.2.2.2.1 hrdT.2.2.2.2 (by rw [hrdT.2.2.2.1]; exact hes')
    have hfv : I.r.full = I.v.r.full := (hnil hes).trans (by rw [hdurv]; rfl)
    ihave Hmem : nodeMemB2 γ j n (I.v.drainOf I.r rdD) x g I.rs₂.phs I.rs₂.dur I.rs₂.dur false none
        $$ [Hmem]
    · iapply (nodeMemB2_view (GF := GF) γ j n I.v (I.v.drainOf I.r rdD) x g I.rs.phs I.rs₂.phs I.rs.dur
        I.rs.dur I.rs₂.dur I.rs₂.dur false none has hbt (fun _ => ⟨Hmems0, rfl⟩))
      iexact Hmem
    ihave Hmsgs : drainMsgsB1 (GF := GF) γ.toAntNames j I $$ [Hmsgs Hcap Hown]
    · iunfold drainMsgsB1
      iframe Hmsgs Hcap Hown Hmok
      ipureintro; exact hmok
    subst hdk0 hn0 hrdD
    have hrv := drainView_silent (I := I) (id := AntSim.nodeId j) hok.1 hce0 hout hfv Hvn.1 hE hes
    ispecialize HΦ $$ %(I.v.drainOf I.r (readyDOf I.r (roleAfter I.rs.role I.ss) I.es I.ce I.ms I.qs
      I.sts)) %net₀ %xnet₀
    iapply HΦ
    iunfold nodeExitB2
    iframe Hnp Hbp Hrdp Hhsp Hwrp Hrlp Hl Hadd Htok
    ileft
    iframe Hmsgs
    isplitl
    · iunfold drainMidB2
      iexists x, g, hsl
      iframe Hrn Hgv Hdur Hfree Hdf Hce Hrs Hrsr
      isplitl [Hraw]
      · iExactEq Hraw; rfl
      isplitl
      · iunfold loopRestB2
        iexists d, ms, cl, csl, role, applied, fuse, I.v.dur, si,
          HardStateM.mk I.v.dur.term I.v.dur.vote I.v.dur.commit
        iframe Hd Hms Hrole Hhs Hcause Happl Hconf Hkill Hv Hdisk Hbud Htlb2 Hcs Hlb Hxlb Hstor Hhsro
        isplitr
        · ipureintro; exact ⟨hrv.2, .inl rfl, hRst⟩
        isplitr
        · ipureintro; exact Hsto
        isplitr
        · ipureintro; exact hHold0
        isplitl [Hmem]
        · iexact Hmem
        isplitr
        · ipureintro
          refine ⟨Hpv.1, ?_, Hpv.2.2.1, hok.2.1, fun _ => ⟨rfl, rfl, hparts0⟩⟩
          rw [hrole0, ← hrl]
          exact (roleS_drainOf (v := I.v) (qs := I.qs) (sts := I.sts) hout).symm
        isplitr
        · iExactEq Hrq; rfl
        isplitr
        · ipureintro; exact Hc0
        iExactEq Hco; rfl
      ipureintro
      exact ⟨rfl, rfl, rfl, rfl, rfl, rsViewB2_of hrv.1, hok⟩
    ipureintro
    exact ⟨rfl, rfl⟩
  · -- reported: `reportCause`, the write (`parts`, `announce`, `saveDisk`, `storeSave`) or `emit`
    have hrep : HsNew I.h ∨ ¬ I.es = [] ∨ roleStr (roleAfter I.rs.role I.ss) ≠ role := by
      rcases hbr.1 rfl with h | h
      · rcases hwr.1 h with h' | h'
        · exact .inl h'
        · exact .inr (.inl h')
      · rw [hrole0]; exact .inr (.inr h)
    have hrepS : AntSim.Reported I.v rdD := hRepIff.1 hrep
    have hterm0 : uint.Z I.v.ps.term + 1 < 2 ^ 64 := by
      have h1 : uint.Z I.rs.dur.term ≤ uint.Z I.rs.tc := Hhold.2
      rw [hvdt, ← hS.1]; omega
    have hev : AntSim.evReady (AntSim.nodeId j) I.v.byE (AntSim.roleStr rdD.pre rdD.role) rdD.term
        rdD.vote rdD.commit rdD.ents = AntSim.evReady (AntSim.nodeId j) I.v.byE
          (roleStr (roleAfter I.rs.role I.ss)) I.r.p.term I.r.p.vote I.r.p.commit I.es := by
      rw [hrs, hrdT.1, hrdT.2.1, hrdT.2.2.1, hrdT.2.2.2.1]
    have hsev := stateEv_ready (AntSim.nodeId j) I.v.byE (roleStr (roleAfter I.rs.role I.ss))
      (HardStateM.mk I.r.p.term I.r.p.vote I.r.p.commit) I.es (by simpa using htc')
      (by simpa using hsn.2.2.2.1) hesN
    subst hdk0 hn0
    wp_auto
    wp_apply +noauto (parCauseRep h_vu wp_reportCause c γ n j q I.v net₀ xnet₀ cl fuse hbtR hinm)
      $$ [$Hpkg $Hc $Hn $Hkill $Hcause $Hco $Hlb $Hxlb $Hv $Hl]
      as %d1 %f1 %b1 %net₁ %xnet₁ ⟨Hkill, Hcause, Hv, Hl, Hpc, %Hrc⟩
    -- the report's step (`antSim_readyS_in`), once alive
    have hstepOf : d1 = false → ∀ (evs : List AntCheck.Event) (S : AntCheck.State)
        (V : Fin γ.R.N → AntSim.NodeView) (net : List Msg) (xnet : List XMsg) (G0 G : AntSim.RaftFacts),
        AntSim.SimPreD γ.R γ.dec S V net xnet evs G0 → (∀ i : Fin γ.R.N, (V i).r.full ∈ G0.logs) →
        (FactsLe γ.R G0 G ∧ AntSim.RaftLaws G ∧ AntSim.ReadyFactsNV G (AntSim.nodeId j) I.r ∧
          AntSim.DurVoteIn G (AntSim.nodeId j) I.v.dur) →
        V j = { I.v with told := b1 } → net₁ <+: net → xnet₁ <+: xnet →
        AntSim.SimStepD γ.R γ.dec evs G
            (AntSim.evReady (AntSim.nodeId j) I.v.byE (roleStr (roleAfter I.rs.role I.ss)) I.r.p.term
              I.r.p.vote I.r.p.commit I.es)
            (AntSim.setV V j ({ I.v with told := b1 }.afterReady I.r rdD)) (net ++ []) (xnet ++ []) ∧
          AntSim.RaftLaws G ∧
          ∀ i : Fin γ.R.N, (AntSim.setV V j ({ I.v with told := b1 }.afterReady I.r rdD) i).r.full ∈
            G.logs := by
      intro hd1
      have h := readySHstepD AntSim.mskB2 mskB2_refl j ({ I.v with told := b1 } : AntSim.NodeView) I.r rdD
        net₁ xnet₁ hinm hasR hbtR (reachIn_told_b2 b1 (hreach.mono Hrc.2.2.1 Hrc.2.2.2)) hRO hnpR
        hrdT.2.2.2.2 hrepS (fun h => Hrc.2.1 hd1 h) hterm0 Hmems0 hparts0 hlt
      rw [show ({ I.v with told := b1 } : AntSim.NodeView).byE = I.v.byE from rfl, hev] at h
      exact h
    cases hwv : wr <;> rw [hwv] at hwr
    · -- nothing to write: `emit` (the role changed)
      have hW : ¬ (HsNew I.h ∨ I.es ≠ []) := fun h => Bool.noConfusion (hwr.2 h)
      simp only [not_or, Classical.not_not] at hW
      obtain ⟨hE, hes⟩ := hW
      have hph0 : HardStateM.mk I.r.p.term I.r.p.vote I.r.p.commit =
          HardStateM.mk I.v.dur.term I.v.dur.vote I.v.dur.commit := by
        rw [← hH, phsNext_empty _ _ (Classical.not_not.mp hE), hok.1.1]
      have hnil : I.es = [] → I.r.full = I.v.dur.log := fun hes' =>
        hRO.2.2.2.2.2.1 hrdT.2.2.2.2 (by rw [hrdT.2.2.2.1]; exact hes')
      have hdur0 : AntSim.durOf (AntSim.accepted I.r) = I.v.dur := by
        have h2 : I.r.full = I.v.dur.log := hnil hes
        injection hph0 with e1 e2 e3
        show (⟨I.r.p.term, I.r.p.vote, I.r.p.commit, I.r.full⟩ : AntSim.DurW) =
          ⟨I.v.dur.term, I.v.dur.vote, I.v.dur.commit, I.v.dur.log⟩
        rw [e1, e2, e3, h2]
      have hoh0 : (none : Option HardStateM).getD (HardStateM.mk I.v.dur.term I.v.dur.vote I.v.dur.commit) =
          phsNext I.rs.phs I.h := by
        rw [Option.getD_none, phsNext_empty _ _ (Classical.not_not.mp hE), hok.1.1]
      have hsv0 : SaveOk I.v.dur I.es := by rw [hes]; intro e he; cases he
      have hHold0 := DrainIterB1.holds_saveW γ.toAntNames j I none hok Hhold.1 hoh0 hsv0 hcm Httc
      rw [hes] at hHold0
      have hvn0 : ViewNormal ({ I.v with told := b1 } : AntSim.NodeView) := viewNormal_congr Hvn.1 rfl rfl
      ihave Hnil : (slice.nil ↦*{DFrac.own 1} ([] : List Loc) : IProp GF) $$ []
      · iapply ownSlice_nil
      ihave Hbnil : ([∗list] p;e ∈ ([] : List Loc);([] : List EntryM), entRO (GF := GF) p e) $$ []
      · iapply BigSepL2.bigSepL2_nil.2; iempintro
      wp_take_receipt as Hr1
      wp_apply +noauto wp_stateEv c γ n j go!"ready" hp (HardStateM.mk I.r.p.term I.r.p.vote I.r.p.commit)
        slice.nil (DFrac.own 1) [] [] (fun e he => nomatch he) $$ [$Hpkg $Hc $Hn $HhsH $Hnil $Hbnil]
        as %pe ⟨-, -, Hev, -⟩
      wp_take_receipt as Hr2
      wp_apply wp_withByRole pe _ I.v.byE (roleStr (roleAfter I.rs.role I.ss)) $$ [$Hpkg $Hev] as Hev
      by_cases hrec : (emitStep d1 f1).1 = true
      · -- recorded: alive
        have hd1 := emitStep_rec_alive hrec
        subst hd1
        have hd3 := emitStep_rec hrec
        icases (parCauseB2_alive γ j _ null net₁ xnet₁).1 $$ Hpc with ⟨Hco1, #Hlb1, #Hxlb1⟩
        ihave Hrc3 : ⧗ (AntSim.evReady (AntSim.nodeId j) I.v.byE (roleStr (roleAfter I.rs.role I.ss))
            I.r.p.term I.r.p.vote I.r.p.commit I.es).weight $$ [Hr1 Hr2]
        · rw [evReady_weight_b1, hes]
          iapply (receipt_add (GF := GF) 1 1).2
          iframe Hr1 Hr2
        ihave Hpre2 : (if (emitStep false f1).1 then reports γ.strm
            [atNode (AntSim.nameOf (AntSim.nodeId j))
              (withByRoleM (stateEvM go!"ready" (HardStateM.mk I.r.p.term I.r.p.vote I.r.p.commit) [])
                I.v.byE (roleStr (roleAfter I.rs.role I.ss)))]
            (parRepQ γ j q ({ I.v with told := b1 }.afterReady I.r rdD) net₁ xnet₁) else emp)
            $$ [Hv Hl Hrc3]
        · iapply ite_true_intro hrec
          rw [← hes, hsev]
          iapply report_updB2 h_vu c γ j q ({ I.v with told := b1 } : AntSim.NodeView)
            ({ I.v with told := b1 }.afterReady I.r rdD)
            (AntSim.evReady (AntSim.nodeId j) I.v.byE (roleStr (roleAfter I.rs.role I.ss)) I.r.p.term
              I.r.p.vote I.r.p.commit I.es) net₁ [] xnet₁ [] _ _ (evReady_numsOk_b1 hsn htc' hesMemP)
            (evReady_chgOk_b1 _ _ _ _ _ _ _) (hstepOf rfl)
          iframe Hc Hlb1 Hxlb1 Hext' Hrc3 Hv Hl
          iintro H
          iunfold parRepQ
          iexact H
        wp_apply +noauto wp_emit c γ n j pe _ _ false f1 $$ [$Hpkg $Hc $Hn $Hkill $Hev $Hpre2]
          as %b' ⟨Hkill, %Hb', HQ⟩
        subst Hb'
        ihave HQ := ite_true_ent hrec $$ HQ
        iunfold parRepQ at HQ
        icases HQ with ⟨Hv, Hl, %net₂, %xnet₂, #Hlb2, #Hxlb2, %Hn2⟩
        rw [hd3]
        iapply (wp_ncfupd _ _ (by rfl))
        unfold ncfupd
        iintro Hnc
        iunfold readyEnterB2 at Henter
        imod Henter $$ %⊤ %(1 : Qp) %CoPset.subseteq_top Hnc [$Hdur $Hgv] with
          ⟨Hnc, Hdur, Hgv, Hfree, Hdf, #Hmok⟩
        ihave Hrcpt : appendReceipt (GF := GF) I.rs₁.storage I.rs₁.unpersisted [] $$ []
        · iunfold appendReceipt; ileft; ipureintro; exact hes
        imod h_app γ.R.md hs hcc hasR γ.raft.raftNames I.rn (AntSim.nodeId j) I.rs₁ (rAccepted I.r)
          I.qs I.ip [] rfl (fun hh => absurd rfl hh) $$ Hraw Hrcpt with Hraw
        imodintro
        iframe Hnc
        wp_auto
        ihave Hmem : nodeMemB2 γ j n ({ I.v with told := b1 }.afterReady I.r rdD) x g I.rs₂.phs I.rs₂.dur
            I.rs₂.dur false none $$ [Hmem]
        · iapply (nodeMemB2_view (GF := GF) γ j n I.v ({ I.v with told := b1 }.afterReady I.r rdD) x g
            I.rs.phs I.rs₂.phs I.rs.dur I.rs.dur I.rs₂.dur I.rs₂.dur false none has hbt
            (fun _ => ⟨Hmems0, rfl⟩))
          iexact Hmem
        ihave Hmsgs : drainMsgsB1 (GF := GF) γ.toAntNames j I $$ [Hmsgs Hcap Hown]
        · iunfold drainMsgsB1
          iframe Hmsgs Hcap Hown Hmok
          ipureintro; exact hmok
        have hf1 : γ.mode.Restarts' = false → (emitStep false f1).2.2 = W64 0 := fun hr => by
          have h0 := (Hrc.1 (hRst hr)).2
          rw [emitStep_zero f1 (by rw [h0]; rfl)]; exact h0
        have hrv := drainView_rep (I := I) (id := AntSim.nodeId j) b1 hok.1 hce0 hout hfull Hvn.1 Hshape.1
        rw [← hrdD] at hrv
        have hV1d : ({ I.v with told := b1 }.afterReady I.r rdD).dur = I.v.dur := hdur0
        ispecialize HΦ $$ %({ I.v with told := b1 }.afterReady I.r rdD) %net₂ %xnet₂
        iapply HΦ
        iunfold nodeExitB2
        iframe Hnp Hbp Hrdp Hhsp Hwrp Hrlp Hl Hadd Htok
        ileft
        iframe Hmsgs
        isplitl
        · iunfold drainMidB2
          iexists x, g, hsl
          iframe Hrn Hgv Hdur Hfree Hdf Hce Hrs Hrsr
          isplitl [Hraw]
          · iExactEq Hraw; rfl
          isplitl
          · iunfold loopRestB2
            iexists d, ms, null, csl, roleStr (roleAfter I.rs.role I.ss), applied, (emitStep false f1).2.2,
              I.v.dur, si, HardStateM.mk I.v.dur.term I.v.dur.vote I.v.dur.commit
            iframe Hd Hms Hrole Hhs Hcause Happl Hconf Hkill Hv Hdisk Hbud Htlb2 Hcs Hlb2 Hxlb2 Hstor Hhsro
            isplitr
            · ipureintro; exact ⟨hrv.2, .inl hV1d.symm, hf1⟩
            isplitr
            · ipureintro; exact Hsto
            isplitr
            · ipureintro; exact hHold0
            isplitl [Hmem]
            · iexact Hmem
            isplitr
            · ipureintro
              refine ⟨Hpv.1, ?_, Hpv.2.2.1, hok.2.1, fun _ => ⟨by rw [hV1d], hV1d.symm, hparts0⟩⟩
              rw [hrdD]
              exact (roleS_drainOf (v := { I.v with told := b1 }) (qs := I.qs) (sts := I.sts) hout).symm
            isplitr
            · iExactEq Hrq; rfl
            isplitr
            · ipureintro; exact Hc0
            iExactEq Hco1; rfl
          ipureintro
          subst hrdD
          exact ⟨rfl, rfl, rfl, rfl, rfl, rsViewB2_of hrv.1, hok⟩
        ipureintro
        rw [hrdD]
        exact ⟨rfl, rfl⟩
      · -- killed (or dead): nothing recorded
        have hrec' : (emitStep d1 f1).1 = false := by simpa using hrec
        have hd3 := emitStep_norec_dead hrec'
        ihave Hpre2 : (if (emitStep d1 f1).1 then reports γ.strm
            [atNode (AntSim.nameOf (AntSim.nodeId j))
              (withByRoleM (stateEvM go!"ready" (HardStateM.mk I.r.p.term I.r.p.vote I.r.p.commit) [])
                I.v.byE (roleStr (roleAfter I.rs.role I.ss)))] (emp : IProp GF) else emp) $$ []
        · iapply ite_false_intro hrec'; iempintro
        wp_apply +noauto wp_emit c γ n j pe _ _ d1 f1 $$ [$Hpkg $Hc $Hn $Hkill $Hev $Hpre2]
          as %b' ⟨Hkill, -, -⟩
        rw [hd3]
        have hre : γ.mode.Restarts' = true := by
          cases hr : γ.mode.Restarts'
          · exfalso
            obtain ⟨h1, h2⟩ := Hrc.1 (hRst hr)
            rw [h1, emitStep_zero f1 (by rw [h2]; rfl)] at hrec'
            cases hrec'
          · rfl
        iapply (wp_ncfupd _ _ (by rfl))
        unfold ncfupd
        iintro Hnc
        iunfold readyEnterB2 at Henter
        imod Henter $$ %⊤ %(1 : Qp) %CoPset.subseteq_top Hnc [$Hdur $Hgv] with
          ⟨Hnc, Hdur, Hgv, Hfree, Hdf, #Hmok⟩
        ihave Hrcpt : appendReceipt (GF := GF) I.rs₁.storage I.rs₁.unpersisted [] $$ []
        · iunfold appendReceipt; ileft; ipureintro; exact hes
        imod h_app γ.R.md hs hcc hasR γ.raft.raftNames I.rn (AntSim.nodeId j) I.rs₁ (rAccepted I.r)
          I.qs I.ip [] rfl (fun hh => absurd rfl hh) $$ Hraw Hrcpt with Hraw
        imodintro
        iframe Hnc
        wp_auto
        ispecialize HΦ $$ %({ I.v with told := b1 } : AntSim.NodeView) %net₀ %xnet₀
        iapply HΦ
        iunfold nodeExitB2
        iframe Hnp Hbp Hrdp Hhsp Hwrp Hrlp Hl Hadd Htok
        iright
        isplitl
        · have hdi := nodeOwnB2HD_dead_intro (GF := GF) c γ j n ({ I.v with told := b1 } : AntSim.NodeView) d
            I.rn ms hsl null csl (roleStr (roleAfter I.rs.role I.ss)) applied (emitStep d1 f1).2.2 I.v.dur si
            { I.rs₁ with unpersisted := [] } I.qs I.ip (rAccepted I.r) x g I.rs₂.dur
            (HardStateM.mk I.v.dur.term I.v.dur.vote I.v.dur.commit) hvn0 (.inl rfl) hre Hsto hHold0
          iapply hdi
          iframe Hd Hrn Hms Hrole Hhs Hcause Happl Hconf Hkill Hv Hdisk Hraw Hgv Hdur Htlb1 Hbud Hstor
          isplitl [Hmem]
          · iapply (nodeMemB2_view (GF := GF) γ j n I.v ({ I.v with told := b1 } : AntSim.NodeView) x g
              I.rs.phs I.rs₁.phs I.rs.dur I.rs.dur I.rs₁.dur I.rs₂.dur true none has hbt
              (fun h => Bool.noConfusion h))
            iapply nodeMemB2_kill
            iexact Hmem
          iexact Hhsro
        ipureintro; rfl
    · -- the write: one part (`Split = 0`)
      have hW : HsNew I.h ∨ I.es ≠ [] := hwr.1 rfl
      iunfold nodeStor at Hstor
      icases Hstor with ⟨Hbr, %γs, #Hlock, Hmeta, #Hbridge, %Hsz⟩
      ihave #Hbridge' : antStorBridge (GF := GF) I.rs.storage γs $$ []
      · rw [Hsto]; iexact Hbridge
      ihave Happ : appendRight (GF := GF) I.rs.storage I.es $$ [Hrout]
      · iunfold readyOut at Hrout; iexact Hrout
      have hLI : AntSim.LogIdx I.r.full := hRO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hhead : ∀ e0 ∈ I.es.head?, I.r.full = I.v.dur.log.take (uint.nat e0.Index' - 1) ++ I.es := by
        intro e0 he0
        have := (hRO.2.2.2.2.2.2.1 e0 (by rw [hrdT.2.2.2.1]; exact he0)).1
        rw [hrdT.2.2.2.1] at this; exact this
      have hnil : I.es = [] → I.r.full = I.v.dur.log := fun hes' =>
        hRO.2.2.2.2.2.1 hrdT.2.2.2.2 (by rw [hrdT.2.2.2.1]; exact hes')
      have hsaveOk : SaveOk I.v.dur I.es := saveOk_ready hLI hhead
      icases parStorPre I.rs.storage γs I.es I.r.full hLI (ready_drop hLI hhead)
        (fun e he => (hesN e he).2) $$ [$Hbridge' $Happ] with ⟨%k, %old, %Hk, %Hidx, %Hkb, Hspre⟩
      ihave #HentsZ : entsPtsZ (GF := GF) γs.sz I.rd.Entries' DFrac.discard I.es $$ []
      · rw [Hsz]; iexact Hents
      ihave %Hhpne : ⌜HsNew I.h → hp ≠ hsl⌝ $$ []
      · iintro %hE %Heq
        rw [hhp1 hE] at Heq
        ihave #Hhard' := Hhard
        iunfold hsOptC at Hhard'
        icases Hhard' with (%Hh0 | #Hhro)
        · exfalso; apply hE; rw [Hh0.2]; simp
        · ihave #Hhr : hsRO (GF := GF) hsl I.h $$ []
          · rw [← Heq]; iapply hsROC_hsRO _ _ $$ Hhro
          ihave %Hag := hsRO_agree hsl _ I.h $$ [$Hhsro $Hhr]
          exfalso
          apply hhne hE
          rw [hok.1.1]; exact Hag.symm
      ihave ⟨%oh, %Hoh1, #Hoh⟩ : ∃ oh : Option HardStateM,
          ⌜oh.getD (HardStateM.mk I.v.dur.term I.v.dur.vote I.v.dur.commit) =
            HardStateM.mk I.r.p.term I.r.p.vote I.r.p.commit⌝ ∗
          hsOptRO (GF := GF) (if hp = hsl then null else hp) oh $$ []
      · by_cases hE : HsNew I.h
        · iexists some (HardStateM.mk I.r.p.term I.r.p.vote I.r.p.commit)
          rw [if_neg (Hhpne hE)]
          ihave %Hnn : ⌜hp ≠ null⌝ $$ []
          · ihave #HhsH' := HhsH
            iunfold hsRO at HhsH'
            icases HhsH' with ⟨%pt, %pv, %pc, %uf, %Hnn, -⟩
            ipureintro; exact Hnn
          isplitr
          · ipureintro; rfl
          iunfold hsOptRO; iright; iexists _; iframe HhsH; ipureintro; exact ⟨Hnn, rfl⟩
        · iexists none
          rw [if_pos (hhp2 hE)]
          isplitr
          · ipureintro
            rw [Option.getD_none, ← hH, phsNext_empty _ _ (Classical.not_not.mp hE), hok.1.1]
          iunfold hsOptRO; ileft; ipureintro; exact ⟨rfl, rfl⟩
      have hsw : saveW I.v.dur oh I.es = AntSim.durOf (AntSim.accepted I.r) :=
        saveW_ready _ oh I.es _ I.r.full Hoh1 hnil hhead
      have hHold := DrainIterB1.holds_saveW γ.toAntNames j I oh hok Hhold.1 (Hoh1.trans hH.symm)
        hsaveOk hcm Httc
      have hrv := drainView_rep (I := I) (id := AntSim.nodeId j) b1 hok.1 hce0 hout hfull Hvn.1 Hshape.1
      rw [← hrdD] at hrv
      have hvn0 : ViewNormal ({ I.v with told := b1 } : AntSim.NodeView) := viewNormal_congr Hvn.1 rfl rfl
      wp_auto
      wp_apply wp_parts c γ n j hp hsl I.rd.Entries' (HardStateM.mk I.r.p.term I.r.p.vote I.r.p.commit)
        (HardStateM.mk I.v.dur.term I.v.dur.vote I.v.dur.commit) $$ [$Hpkg $Hc $Hn $Hhs $HhsH $Hhsro]
        as %out %ps ⟨Hhs, Hout, %Hps0, -, -⟩
      · ipureintro; exact .inl hspl
      have hps := Hps0 hspl
      subst hps
      wp_apply (wp_slice_range_ro (V := H.part) _ out _ (DFrac.own 1) _
        (fun i => iprop(∃ xp : H.part, p_ptr ↦ xp ∗ np ↦ n ∗ bp ↦ I.v.byE ∗
          rlp ↦ roleStr (roleAfter I.rs.role I.ss) ∗
          n.[github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node, go!"store"] ↦ ms ∗
          if i = 0 then
            killOwn n d1 f1 ∗
            n.[github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node, go!"hs"] ↦ hsl ∗
            diskOwn d I.v.dur ∗ memStorMeta ms γs (HardStateM.mk I.v.dur.term I.v.dur.vote I.v.dur.commit) ∗
            (if I.es = [] then emp else memLog γs k (DFrac.own 1) old ∗ memEnd γs (k + old.length)) ∗
            viewFrag γ.toAntNames j ({ I.v with told := b1 } : AntSim.NodeView) ∗ runLive γ q ∗ parCauseB2 γ j d1 ({ I.v with told := b1 } : AntSim.NodeView) null net₁ xnet₁
          else
            ∃ (dd : Bool) (ff : w64) (vv : AntSim.NodeView) (net' : List Msg) (xnet' : List XMsg),
            killOwn n dd ff ∗
            n.[github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node, go!"hs"] ↦ hp ∗
            diskOwn d (if dd then I.v.dur else saveW I.v.dur oh I.es) ∗
            memStorMeta ms γs (oh.getD (HardStateM.mk I.v.dur.term I.v.dur.vote I.v.dur.commit)) ∗
            (if I.es = [] then emp else memLog γs k (DFrac.own 1) I.es ∗ memEnd γs (k + I.es.length)) ∗
            viewFrag γ.toAntNames j vv ∗ runLive γ q ∗ sentLb γ.toAntNames net' ∗
            xsentLb γ.toAntNames xnet' ∗ (⌜dd = true⌝ ∨ causeOwn γ.toAntNames j ({ I.v with told := b1 } : AntSim.NodeView) null) ∗
            ⌜(dd = false → vv = ({ I.v with told := b1 }.afterReady I.r rdD)) ∧ (dd = true → vv = ({ I.v with told := b1 } : AntSim.NodeView) ∨ vv = ({ I.v with told := b1 }.afterReady I.r rdD)) ∧
              (fuse = W64 0 → dd = false ∧ ff = W64 0) ∧ net₀ <+: net' ∧ xnet₀ <+: xnet'⌝)))
        $$ Hout [p Hnp Hbp Hrlp Hms Hkill Hhs Hdisk Hmeta Hspre Hv Hl Hpc]
      · iexists _
        simp only [↓reduceIte]
        iframe
      · imodintro
        iintro %i %xv %hx HP Hs
        have hi0 : i = 0 := by
          have := (List.getElem?_eq_some_iff.1 hx).1; simp at this; omega
        subst hi0
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        simp only [Nat.zero_add, Nat.one_ne_zero, ↓reduceIte]
        icases HP with ⟨%x0, p, Hnp, Hbp, Hrlp, Hms, Hk, Hhs, Hdisk, Hmeta, Hspre, Hv, Hl, Hpc⟩
        wp_take_receipt as Hr1
        wp_apply +noauto wp_stateEv c γ n j go!"ready" hp (HardStateM.mk I.r.p.term I.r.p.vote I.r.p.commit)
          I.rd.Entries' DFrac.discard els I.es hesNorm $$ [$Hpkg $Hc $Hn $HhsH $Hsl $Hbig]
          as %pe ⟨-, -, Hev, Hr3⟩
        wp_take_receipt as Hr2
        wp_apply wp_withByRole pe _ I.v.byE (roleStr (roleAfter I.rs.role I.ss)) $$ [$Hpkg $Hev] as Hev
        ihave ⟨Hpre2, Hres⟩ : (if (emitStep d1 f1).1 then reports γ.strm
            [atNode (AntSim.nameOf (AntSim.nodeId j))
              (withByRoleM (stateEvM go!"ready" (HardStateM.mk I.r.p.term I.r.p.vote I.r.p.commit) I.es)
                I.v.byE (roleStr (roleAfter I.rs.role I.ss)))]
            (parRepQ γ j q ({ I.v with told := b1 }.afterReady I.r rdD) net₁ xnet₁) else emp) ∗
            (if (emitStep d1 f1).1 then causeOwn γ.toAntNames j ({ I.v with told := b1 } : AntSim.NodeView) null
              else viewFrag γ.toAntNames j ({ I.v with told := b1 } : AntSim.NodeView) ∗ runLive γ q) $$ [Hv Hl Hpc Hr1 Hr2 Hr3]
        · by_cases he : (emitStep d1 f1).1 = true
          · have hd1 := emitStep_rec_alive he
            subst hd1
            icases (parCauseB2_alive γ j _ null net₁ xnet₁).1 $$ Hpc with ⟨Hco1, #Hlb1, #Hxlb1⟩
            rw [he]
            simp only [↓reduceIte]
            iframe Hco1
            ihave Hrc3 : ⧗ (AntSim.evReady (AntSim.nodeId j) I.v.byE (roleStr (roleAfter I.rs.role I.ss))
                I.r.p.term I.r.p.vote I.r.p.commit I.es).weight $$ [Hr1 Hr2 Hr3]
            · rw [evReady_weight_b1]
              iapply (receipt_add (GF := GF) (I.es.length + 1) 1).2
              iframe Hr2
              iapply (receipt_add (GF := GF) I.es.length 1).2
              iframe Hr3 Hr1
            rw [hsev]
            iapply report_updB2 h_vu c γ j q ({ I.v with told := b1 } : AntSim.NodeView) ({ I.v with told := b1 }.afterReady I.r rdD)
              (AntSim.evReady (AntSim.nodeId j) I.v.byE (roleStr (roleAfter I.rs.role I.ss)) I.r.p.term
                I.r.p.vote I.r.p.commit I.es) net₁ [] xnet₁ [] _ _ (evReady_numsOk_b1 hsn htc' hesMemP)
              (evReady_chgOk_b1 _ _ _ _ _ _ _) (hstepOf rfl)
            iframe Hc Hlb1 Hxlb1 Hext' Hrc3 Hv Hl
            iintro H
            iunfold parRepQ
            iexact H
          · have he' : (emitStep d1 f1).1 = false := by simpa using he
            rw [he']
            simp only [Bool.false_eq_true, ↓reduceIte]
            iframe Hv Hl
        wp_apply +noauto wp_announce c γ n j pe _ _ d1 f1 $$ [$Hpkg $Hc $Hn $Hk $Hev $Hpre2]
          as %ba %dead1 %fuse1 ⟨Hk, %Hann, HQ⟩
        ihave Hst : iprop(∃ (vv : AntSim.NodeView) (net' : List Msg) (xnet' : List XMsg),
            viewFrag γ.toAntNames j vv ∗ runLive γ q ∗ sentLb γ.toAntNames net' ∗
            xsentLb γ.toAntNames xnet' ∗ (⌜dead1 = true⌝ ∨ causeOwn γ.toAntNames j ({ I.v with told := b1 } : AntSim.NodeView) null) ∗
            ⌜(dead1 = false → vv = ({ I.v with told := b1 }.afterReady I.r rdD)) ∧ (dead1 = true → vv = ({ I.v with told := b1 } : AntSim.NodeView) ∨ vv = ({ I.v with told := b1 }.afterReady I.r rdD)) ∧
              (fuse = W64 0 → dead1 = false ∧ fuse1 = W64 0) ∧ net₀ <+: net' ∧ xnet₀ <+: xnet'⌝)
            $$ [HQ Hres]
        · by_cases he : (emitStep d1 f1).1 = true
          · have hd1 := emitStep_rec_alive he
            ihave HQ := ite_true_ent he $$ HQ
            ihave Hco1 := ite_true_ent he $$ Hres
            iunfold parRepQ at HQ
            icases HQ with ⟨Hv, Hl, %net', %xnet', #Hlb', #Hxlb', %Hp⟩
            iexists ({ I.v with told := b1 }.afterReady I.r rdD), net', xnet'
            iframe Hv Hl Hlb' Hxlb'
            isplitl [Hco1]
            · iright; iexact Hco1
            ipureintro
            refine ⟨fun _ => rfl, fun _ => .inr rfl, fun h0 => ?_, Hrc.2.2.1.trans Hp.1,
              Hrc.2.2.2.trans Hp.2.2.1⟩
            obtain ⟨-, h2⟩ := Hrc.1 h0
            subst hd1
            rw [emitStep_zero f1 (by rw [h2]; rfl)] at Hann
            rcases Hann.2 with ⟨h, -⟩ | ⟨-, ⟨h3, h4⟩ | ⟨h3, -, -⟩⟩
            · cases h
            · exact ⟨h3, h4.trans h2⟩
            · exfalso
              have h5 : f1 = W64 1 := h3
              rw [h2] at h5; exact absurd h5 (by decide)
          · have he' : (emitStep d1 f1).1 = false := by simpa using he
            ihave Hres := ite_false_ent he' $$ Hres
            icases Hres with ⟨Hv, Hl⟩
            have hd1 : dead1 = true := by
              rcases Hann.2 with ⟨-, h, -⟩ | ⟨h, -⟩
              · rw [h]; exact emitStep_norec_dead he'
              · rw [he'] at h; cases h
            iexists ({ I.v with told := b1 } : AntSim.NodeView), net₀, xnet₀
            iframe Hv Hl Hlb Hxlb
            isplitr
            · ileft; ipureintro; exact hd1
            ipureintro
            refine ⟨fun (h : dead1 = false) => absurd (hd1.symm.trans h) (by decide), fun _ => .inl rfl,
              fun h0 => ?_, List.prefix_refl _, List.prefix_refl _⟩
            exfalso
            obtain ⟨h1, h2⟩ := Hrc.1 h0
            rw [h1, emitStep_zero f1 (by rw [h2]; rfl)] at he'
            cases he'
        icases Hst with ⟨%vv, %net', %xnet', Hv, Hl, #Hlb', #Hxlb', Hco, %Hvv⟩
        wp_auto
        wp_apply +noauto wp_saveDisk c γ n j d I.v.dur _ oh I.rd.Entries' els I.es dead1 fuse1 hsaveOk
          $$ [$Hpkg $Hc $Hn $Hd $Hk $Hdisk $Hoh $Hsl $Hbig] as ⟨Hk, Hdisk⟩
        wp_auto
        wp_apply wp_storeSave n ms γs (HardStateM.mk I.v.dur.term I.v.dur.vote I.v.dur.commit) _ oh k old
          I.es I.rd.Entries' DFrac.discard Hidx Hkb
          $$ [$Hpkg $Hms $Hlock $Hmeta $Hoh $Hspre $HentsZ] as ⟨Hms, Hmeta, -, Hpost⟩
        iframe Hs
        isplitr
        · ipureintro; rfl
        iexists _
        iframe p Hnp Hbp Hrlp Hms
        iexists dead1, fuse1, vv, net', xnet'
        iframe Hk Hhs Hdisk Hmeta Hpost Hv Hl Hlb' Hxlb' Hco
        ipureintro; exact Hvv
      · iintro HP Hs
        simp only [List.length_singleton, Nat.one_ne_zero, ↓reduceIte]
        icases HP with ⟨%x0, p, Hnp, Hbp, Hrlp, Hms, %dead1, %fuse1, %vv, %net', %xnet', Hk, Hhs, Hdisk,
          Hmeta, Hpost, Hv, Hl, #Hlb', #Hxlb', Hco, %Hvv⟩
        cases hd : dead1
        · -- alive: the disk written, the enter fired
          have hvv := Hvv.1 hd
          subst hvv
          ihave Hdisk : diskOwn (GF := GF) d (saveW I.v.dur oh I.es) $$ [Hdisk]
          · iExactEq Hdisk; rfl
          icases Hco with (%Hf | Hco1)
          · cases Hf
          have hf1 : γ.mode.Restarts' = false → fuse1 = W64 0 := fun hr => (Hvv.2.2.1 (hRst hr)).2
          iapply (wp_ncfupd _ _ (by rfl))
          unfold ncfupd
          iintro Hnc
          iunfold readyEnterB2 at Henter
          imod Henter $$ %⊤ %(1 : Qp) %CoPset.subseteq_top Hnc [$Hdur $Hgv] with
            ⟨Hnc, Hdur, Hgv, Hfree, Hdf, #Hmok⟩
          ihave Hrcpt := append_postB1 I.rs.storage γs I.es k Hk $$ [$Hbridge' $Hpost]
          ihave Hrcpt : appendReceipt (GF := GF) I.rs₁.storage I.rs₁.unpersisted [] $$ [Hrcpt]
          · iExactEq Hrcpt; rfl
          imod h_app γ.R.md hs hcc hasR γ.raft.raftNames I.rn (AntSim.nodeId j) I.rs₁ (rAccepted I.r)
            I.qs I.ip [] rfl (fun hh => absurd rfl hh) $$ Hraw Hrcpt with Hraw
          imodintro
          iframe Hnc
          wp_auto
          ihave Hmem : nodeMemB2 γ j n ({ I.v with told := b1 }.afterReady I.r rdD) x g I.rs₂.phs I.rs₂.dur I.rs₂.dur false none $$ [Hmem]
          · iapply (nodeMemB2_view (GF := GF) γ j n I.v ({ I.v with told := b1 }.afterReady I.r rdD) x g I.rs.phs I.rs₂.phs I.rs.dur I.rs.dur
              I.rs₂.dur I.rs₂.dur false none has hbt (fun _ => ⟨Hmems0, rfl⟩))
            iexact Hmem
          ihave Hmsgs : drainMsgsB1 (GF := GF) γ.toAntNames j I $$ [Hmsgs Hcap Hown]
          · iunfold drainMsgsB1
            iframe Hmsgs Hcap Hown Hmok
            ipureintro; exact hmok
          ispecialize HΦ $$ %({ I.v with told := b1 }.afterReady I.r rdD) %net' %xnet'
          iapply HΦ
          iunfold nodeExitB2
          iframe Hnp Hbp Hrdp Hhsp Hwrp Hrlp Hl Hadd Htok
          ileft
          iframe Hmsgs
          isplitl
          · iunfold drainMidB2
            iexists x, g, hp
            iframe Hrn Hgv Hdur Hfree Hdf Hce Hrs Hrsr
            isplitl [Hraw]
            · iExactEq Hraw; rfl
            isplitl
            · iunfold loopRestB2
              iexists d, ms, null, csl, roleStr (roleAfter I.rs.role I.ss), applied, fuse1,
                saveW I.v.dur oh I.es, si, oh.getD (HardStateM.mk I.v.dur.term I.v.dur.vote I.v.dur.commit)
              iframe Hd Hms Hrole Hhs Hcause Happl Hconf Hk Hv Hdisk Hbud Htlb2 Hcs Hlb' Hxlb'
              isplitr
              · ipureintro; exact ⟨hrv.2, .inl hsw, hf1⟩
              isplitl [Hbr Hmeta]
              · iunfold nodeStor
                iframe Hbr
                iexists γs
                iframe Hlock Hmeta Hbridge
                ipureintro; exact Hsz
              isplitr
              · ipureintro; exact Hsto
              isplitr
              · ipureintro; exact hHold
              isplitl [Hmem]
              · iexact Hmem
              isplitr
              · rw [Hoh1]; iexact HhsH
              isplitr
              · ipureintro
                refine ⟨Hpv.1, ?_, Hpv.2.2.1, hok.2.1, fun _ => ⟨by rw [Hoh1]; rfl, hsw, hparts0⟩⟩
                rw [hrdD]
                exact (roleS_drainOf (v := { I.v with told := b1 }) (qs := I.qs) (sts := I.sts) hout).symm
              isplitr
              · iExactEq Hrq; rfl
              isplitr
              · ipureintro; exact Hc0
              iExactEq Hco1; rfl
            ipureintro
            subst hrdD
            exact ⟨rfl, rfl, rfl, rfl, rfl, rsViewB2_of hrv.1, hok⟩
          ipureintro
          rw [hrdD]
          exact ⟨rfl, rfl⟩
        · -- dead: the disk not written, the enter not fired
          wp_auto
          ihave Hdisk : diskOwn (GF := GF) d I.v.dur $$ [Hdisk]
          · iExactEq Hdisk; rfl
          have hre : γ.mode.Restarts' = true := by
            cases hr : γ.mode.Restarts'
            · have := (Hvv.2.2.1 (hRst hr)).1; rw [hd] at this; cases this
            · rfl
          have hvf : ViewNormal vv ∧ DiskRel vv I.v.dur ∧ vv.byE = I.v.byE := by
            rcases Hvv.2.1 hd with h | h <;> subst h
            · exact ⟨hvn0, .inl rfl, rfl⟩
            · exact ⟨hrv.2, .inr ⟨rfl, rfl⟩, rfl⟩
          ispecialize HΦ $$ %vv %net₀ %xnet₀
          iapply HΦ
          iunfold nodeExitB2
          iframe Hnp Hbp Hrdp Hhsp Hwrp Hrlp Hl Hadd Htok
          iright
          isplitl
          · have hdi := nodeOwnB2HD_dead_intro (GF := GF) c γ j n vv d I.rn ms hp null csl
              (roleStr (roleAfter I.rs.role I.ss)) applied fuse1 I.v.dur si I.rs₁ I.qs I.ip (rAccepted I.r) x g
              I.rs.dur (oh.getD (HardStateM.mk I.v.dur.term I.v.dur.vote I.v.dur.commit)) hvf.1 hvf.2.1 hre
              Hsto Hhold
            iapply hdi
            iframe Hd Hrn Hms Hrole Hhs Hcause Happl Hconf Hk Hv Hdisk Hraw Hgv Hdur Htlb1 Hbud
            isplitl [Hbr Hmeta]
            · iunfold nodeStor
              iframe Hbr
              iexists γs
              iframe Hlock Hmeta Hbridge
              ipureintro; exact Hsz
            isplitl [Hmem]
            · iapply (nodeMemB2_view (GF := GF) γ j n I.v vv x g I.rs.phs I.rs₁.phs I.rs.dur I.rs.dur I.rs₁.dur
                I.rs.dur true none has hbt (fun h => Bool.noConfusion h))
              iapply nodeMemB2_kill
              iexact Hmem
            rw [Hoh1]; iexact HhsH
          ipureintro; exact hvf.2.2

end proof

end AntHarness
end EtcdGrove
end Perennial
