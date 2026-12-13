/-
The compositions of `NodeStart.lean` (`raftNode_of_StartNode`, `raftNode_of_RestartNode`), which use
raft's linked `MemoryStorage.wp_Append` (through `isRNMemStor_of_memstorage`,
`NodeBridgeLinked.lean`): moved out of `NodeStart.lean` (2026-11-18) so that the server's
invariants, which import it for `NodeStartSpec`, import no linked result (CLAUDE.md, "Import
tiers").
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NodeStart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReplaySeed
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.replayTermsFromStorage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NodeBridgeLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NodeStartLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyRDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootApplyCC

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section compose
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option maxHeartbeats 0 in
/-- **The composition** (see `NodeStartSpec` and the file header): from
`bootstrappedRaft.newRaftNode.spec` (through it the node API's `StartNode`) and the node API's node
specs (for its contract, `isRaftNodeIfc_of_isNode`), at the cluster's storage model. -/
theorem raftNode_of_StartNode
    (wp_bnr : bootstrappedRaft.newRaftNode.spec (GF := GF) (hG := hG))
    (wp_InitialState : MemoryStorage.InitialState.spec (GF := GF) (hG := hG))
    (wp_Snapshot : MemoryStorage.Snapshot.spec (GF := GF) (hG := hG))
    (wp_LastIndex : MemoryStorage.LastIndex.spec (GF := GF) (hG := hG))
    (wp_FirstIndex : MemoryStorage.FirstIndex.spec (GF := GF) (hG := hG))
    (wp_Term : MemoryStorage.Term.spec (GF := GF) (hG := hG))
    (wp_Entries : MemoryStorage.Entries.spec (GF := GF) (hG := hG))
    (wp_Ready : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Ready.spec (GF := GF) (hG := hG))
    (wp_Advance : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Advance.spec (GF := GF) (hG := hG))
    (wp_Tick : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Tick.spec (GF := GF) (hG := hG))
    (wp_Stop : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Stop.spec (GF := GF) (hG := hG))
    (wp_ReadIndex : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReadIndex.spec (GF := GF) (hG := hG))
    (wp_Step : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Step.spec (GF := GF) (hG := hG))
    (wp_ReportUnreachable : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReportUnreachable.spec (GF := GF) (hG := hG))
    (wp_ReportSnapshot : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReportSnapshot.spec (GF := GF) (hG := hG))
    (wp_Propose : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Propose.spec (GF := GF) (hG := hG))
    (wp_ApplyConfChange : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ApplyConfChange.spec (GF := GF) (hG := hG)) :
    NodeStartSpec (GF := GF) := by
  intro γr E b ss wal cl sd dq bv cv lok γs hw pv ps ctxs issued sdK sdO ln
  letI : MemStorReg GF := ⟨γr.reg⟩
  letI := srvStor (GF := GF) γr
  iintro %Φ Hpre HΦ
  iNamed Hpre
  obtain ⟨Hcfg, Hhb, Hnodup, H0, Hpslen, Hvs, Hwal, Hfit, HtrC, Hids0⟩ := Hraft
  imod (dghostVar_alloc (GF := GF) (A := GName) default) with ⟨%pin, HpinW⟩
  ihave Hbs := srvMem_bootStorage wp_InitialState wp_Snapshot wp_LastIndex wp_FirstIndex wp_Term
      wp_Entries γr bv.storage' γs E.γr.cursor pin
      (fun K => iprop(memStorInvT bv.storage' γs γr.cl K (srvStoredOrigin γr.cl E.γr.cursor pin 0) ∗
        memStorMeta bv.storage' γs (HardStateM.mk (W64 0) (W64 0) (W64 0)))) HtrC Hγsz
      $$ [Hfresh Hmeta Hend]
  · iframe Hreg Hlock Hfresh Hmeta Hlog0 Hend
    iintro %K Hi Hm
    iframe Hi Hm
  icases Hboot with ⟨#Hnboot, Hvac⟩
  iapply wp_fupd
  wp_apply (wp_bnr E γr b ss wal cl sd dq bv cv lok γs [] hw pv ps ctxs
    (fun K => iprop(memStorInvT bv.storage' γs γr.cl K (srvStoredOrigin γr.cl E.γr.cursor pin 0) ∗
      memStorMeta bv.storage' γs (HardStateM.mk (W64 0) (W64 0) (W64 0)))) .fresh γr.boot.length sdK sdO ln (fun sv => iprop(snapshotValid γr.cl sv ∗ (srvStoredOrigin γr.cl E.γr.cursor pin 0) sv)) (fun _ => by iintro ⟨H, -⟩; iexact H))
    $$ [Hb Hc Hbs Hpeers Hvac Hwrec]
    as %r Hpost
  · iframe #; iframe Hb Hc Hpeers
    isplitr
    · ipureintro; exact ⟨Hhb, Hwal, HtrC⟩
    isplitl [Hwrec]
    · iexact Hwrec
    -- (hNS H4) the vacancy and the durable state, or (lent) the armed vacancy
    rcases ln with _ | l
    · iunfold rnStartVac at Hvac
      icases Hvac with ⟨HrS, Hvac⟩
      simp only [rnBootPre]
      isplitr
      · ipureintro; exact Hcfg
      isplitl [Hbs]
      · iExactEq Hbs; rfl
      isplitr
      · iExactEq Hnboot; rfl
      isplitl [Hvac]
      · iExactEq Hvac; rfl
      iExactEq HrS; rfl
    · iunfold rnStartVac at Hvac
      simp only [rnBootPre]
      isplitr
      · ipureintro; exact Hcfg
      isplitl [Hbs]
      · iExactEq Hbs; rfl
      isplitr
      · iExactEq Hnboot; rfl
      iExactEq Hvac; rfl
  icases Hpost with ⟨%n, %γw, %f, %st, %terms, %Hnames, #Hnode, Hrun, #Hpin, Hbpost, #Hidri, #Hsti, Hrd1, Hrd2,
    #Hseed, Hbuilt, Hb, Hpeers, #Hdur, #Harm, #Hbcw, Hwapp, -, Hown, ⟨#Hminv, Hmeta⟩⟩
  simp only [rnBootPost, RNBoot.P]
  icases Hbpost with ⟨#Hsfresh, Hdrv, Hncfg⟩
  simp only [RNBoot.a0, RNBoot.t0, RNBoot.commit0, RNBoot.snap0] at Hnames
  obtain ⟨Hwnode, Hwid, Hwnl, Hwpre, Hwms, Hwγs, Hwwal, Hwsd, Hwsdo, Hwss, Hwa0, Hwt0, Hwc0, Hws0, Hwk0⟩ := Hnames
  imod dghostVar_update n.installs pin default $$ HpinW with HpinW
  imod dghostVar_persist pin 1 n.installs $$ HpinW with #Hloc
  ihave #Hattach : srvAttachedMem bv.storage' γs γr.cl γw.key E.γr.cursor γw.nl γw.snap0 $$ []
  · rw [Hwnl, Hws0]
    iunfold srvAttachedMem
    iexists pin
    iframe Hloc Hpin Hminv
  iunfold rnBuilt at Hbuilt
  iNamed Hbuilt
  obtain ⟨Hrvlg, Hrvcfg⟩ := Hrv
  -- the bridges
  ihave #Hfits' : rnLogFits γw $$ []
  · iunfold rnLogFits; ipureintro; rw [Hwnode]; exact Hfit
  ihave #Hreg' : rnMemStorReg γw $$ []
  · unfold rnMemStorReg RNNames.reg; rw [Hwms, Hwγs, Hwnode]; iexact Hreg
  ihave #Hpraft : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
  · iPkgInit
  ihave #Hmsi : isRNMemStor γw γw.ms $$ []
  · iapply isRNMemStor_of_memstorage γw
    iframe Hpraft Hreg'
    rw [Hwms, Hwγs]; iexact Hlock
  ihave #Hisnode : rnIsNode γw $$ []
  · unfold rnIsNode; rw [Hwnode, Hwid, Hwnl]; iexact Hnode
  -- the running token's halves
  icases ((nodeRunning_fractional n γr.cl srvClusterN).fractional (1 : Qp).half
      (1 : Qp).half).1 $$ [Hrun] with ⟨Hrun1, Hrun2⟩
  · rw [Qp.half_add_half]; iexact Hrun
  -- the tokens (hNS H4: the loop's but for its view, `rnLoopTokPreK`; the view joins it at `none`)
  have hcfg0 : srvCfgBnd γw.node.cfg := by
    rw [Hwnode]
    unfold SrvRaft.cfg
    rw [Hvs]
    refine ⟨fun h0 => H0 ((GMap.elem_of_list_to_set _ _).1 h0), ?_⟩
    rw [GMap.size_list_to_set ps Hnodup]
    omega
  -- (I-N; member-start lead 13) the view's membership row: the boot log's members, the voters
  have hcfgN0 : srvCfgOkN (W64 0) γw.node.boot γw.k0 [] ⟨0, Membership.simple γw.node.cfg⟩ := by
    refine ⟨by simp, ?_⟩
    rw [Hwk0, Hwnode]
    show _ = Membership.simple (srvMemIds (W64 0) γr.boot γr.boot.length [])
    rw [Hids0]
  ihave Happly := rnApplyTok_of_start γw $$ [Hcons Hcum0]
  · iframe Hcons Hcum0
  ihave Hpre : rnLoopTokPreK γw $$ [Hdrv Hncfg Hrun1 Hprod Hcum]
  · iunfold rnLoopTokPreK
    isplitr
    · ipureintro; exact ⟨Hwpre, Hwa0, Hwt0, Hwc0, Hws0, hcfg0, hcfgN0⟩
    rw [Hwnode, Hwnl, Hwms]
    iframe Hdrv Hrun1 Hprod Hcum
    unfold SrvRaft.cfg
    rw [Hvs]
    iexact Hncfg
  -- (hNS H4) the loop's token and the WAL durability's tokens, or (lent) the lend's closings
  ihave Hown' : rnStartOwn γw ln $$ [Hpre Hown]
  · rcases ln with _ | l
    · iunfold rnBootOwn at Hown
      icases Hown with ⟨Hwview, Hwstop, Hkeep⟩
      simp only [rnStartOwn]
      isplitl [Hpre Hwview]
      · iapply rnLoopTok_of_preK γw
        iframe Hpre
        iunfold rnWalViewK; iexists true; iExactEq Hwview; first | rfl | simp [RNBoot.view, RNBoot.isFresh]
      iframe Hwstop
      simp only [rnBootKeep]; rw [Hwnode, Hwid]; iexact Hkeep
    · iunfold rnBootOwn at Hown
      icases Hown with ⟨%Hx, Hqa⟩
      simp only [rnStartOwn]
      iframe Hpre Hqa
      ipureintro; exact Hx
  imodintro
  iapply HΦ
  iexists γw, rv
  isplitr
  · ipureintro
    refine ⟨Hwnode, Hwid, Hwpre, Hwms, Hwγs, Hwwal, Hwsd, Hwsdo, Hwss, Hwa0, Hwt0, Hws0, Hwk0, Hrvlg, ?_, ?_, ?_, ?_⟩ <;> rw [Hrvcfg]
    all_goals first | rfl | simp only [rnNodeIface, Hwnl]
  ihave #Hsti' : isWalStorage rv.raftNodeConfig'.storage' γw.wal.h γw.ss $$ []
  · rw [Hrvcfg]; iexact Hsti
  ihave Hrd1' : walStorRd rv.raftNodeConfig'.storage' γw.wal.h $$ [Hrd1]
  · rw [Hrvcfg]; iexact Hrd1
  ihave Hrd2' : walStorRd rv.raftNodeConfig'.storage' γw.wal.h $$ [Hrd2]
  · rw [Hrvcfg]; iexact Hrd2
  ihave #Hdur' : rnDurInvK γw.node γw.id γw.walK γw.wal.h $$ []
  · rw [Hwnode, Hwid, Hwwal]; iexact Hdur
  iframe Hsti' Hrd1' Hrd2' Hr Hmu Happly Hb Hpeers Hattach Hmeta Hsc Hwapp Hdur' Hown' Hbcw
  isplitr
  · iapply rnStepIfc_of_isNode γw (wp_Step γw.node) (wp_ReportUnreachable γw.node)
      (wp_ReportSnapshot γw.node) (by rw [Hwnode]; exact HtrC)
    iframe Hpkg Hisnode
  isplitr
  · rw [Hwnl]; iexact Hsfresh
  isplitl [Hrun2]
  · rw [Hwnode, Hwnl]; iexact Hrun2
  -- the installer
  iintro %a %s %tr #Henv' #Hcommi #Hrdi #Hfix Htrf Hlts Hreplay #Htri Hmu' %Hb30
  ihave #Hrsb : rnReadStateBridge E γw $$ []
  · iapply rnReadStateBridge_of_raft E γw $$ Henv'
  ihave #Hni : isRaftNodeIfc E γw (rnNodeIface γw) $$ []
  · iapply isRaftNodeIfc_of_isNode E γw s issued (wp_Ready γw.node) (wp_Advance γw.node)
      (wp_Tick γw.node) (wp_Stop γw.node) (wp_ReadIndex γw.node)
      (wp_ApplyConfChange γw.node) srvMemIds_pend_law_holds
    iframe Hpkg Henv' Hisnode Hcommi Hreg' Hrdi
  ihave #Hlinv : srvRaftLogInv E.γr.raft $$ []
  · iunfold rnEnvOk at Henv'
    icases Henv' with ⟨-, -, -, #H, -⟩
    iexact H
  ihave #Hprop : raftPropose E.γr.raft (rnNodeIface γw) $$ []
  · iapply raftPropose_of_isNode E γw (wp_Propose γw.node)
    iframe Hpkg Henv' Hisnode Hlinv
  ihave #Hfix' : rnFixed a
      { rv with raftNodeConfig' := { rv.raftNodeConfig' with transport' := tr } } $$ []
  · simp only [rnFixed]
    iexact Hfix
  have hn0 : ({ rv with raftNodeConfig' := { rv.raftNodeConfig' with transport' := tr } } :
      raftNode).raftNodeConfig'.Node' =
      interface.mkOk (go.GoType.PointerType go_etcd_io.raft.v3.node.ty) #γw.nl.loc := by
    simp only [Hrvcfg, rnNodeIface, Hwnl]
  ihave #Hstate : rnReplayState γw rv.raftNodeConfig'.initialReplayTerms' γw.snap0 $$ []
  · rw [Hrvcfg]
    iunfold rnReplayState
    iexists ([] : List replayTermRun)
    isplitr
    · iExactEq Hseed; rfl
    ipureintro; simp [Hwa0, replayPending, replayLayout]
  imod (isRaftNode_of_rnParts E γw a
    { rv with raftNodeConfig' := { rv.raftNodeConfig' with transport' := tr } } hn0 Hb30)
    $$ [Htrf Hlts Hreplay Hmu' Hdtok] with ⟨#Hrn, Hdone, #Hnodef, #Htrf⟩
  · iframe Hpkg Henv' Hfits' Hrsb Hreg' Hfix' Htrf Hlts Hreplay Hmu' Hdtok Hstate
    isplitr
    · iunfold rnRestartOk; ileft; ipureintro; exact ⟨Hwa0, Hwt0, Hwc0, Hws0⟩
    simp only [Hrvcfg]
    iframe Hidri Hsti Htri Hmsi
    isplitr
    · -- the node's contract, at the config's `Node` field
      rw [← Hwnl]
      iexact Hni
    isplitr
    · ipureintro; exact Hwms.symm
    isplitr
    · rw [Hwnode, Hwid, Hwwal]; iexact Hdur
    isplitr
    · rw [Hwnode, Hwnl]; iexact Harm
    isplitr
    · rw [Hwnode, Hwid, Hwsd]
      iintro !> %j #Hsaved - Hnc !>
      iframe Hnc
      iintro !>
      iapply Hsdr $$ %j Hsaved
    -- the components are the same (`transport` is no component)
    iunfold rnParts at Hparts
    iunfold rnParts
    iNamed Hparts
    simp only [named]
    iframe #
  imodintro
  iframe Hrn Hdone Htrf Hprop
  have hn : rnNodeIface γw =
      ({ rv with raftNodeConfig' := { rv.raftNodeConfig' with transport' := tr } } : raftNode).raftNodeConfig'.Node' := by
    simp only [Hrvcfg, rnNodeIface, Hwnl]
  rw [hn]
  iexact Hnodef

theorem raftNode_of_StartNode_law_holds : raftNode_of_StartNode.law (GF := GF) (hG := hG) :=
  raftNode_of_StartNode


set_option maxHeartbeats 0 in
/-- (restart S3 item 8, 2026-11-11) **The composition at a restart** (see `NodeStartSpecR`): from
`bootstrappedRaft.newRaftNode.spec` at `.restart` (through it the node API's `RestartNode`) and the
node API's node specs, as `raftNode_of_StartNode`. -/
theorem raftNode_of_RestartNode
    (wp_bnr : bootstrappedRaft.newRaftNode.spec (GF := GF) (hG := hG))
    (wp_InitialState : MemoryStorage.InitialState.spec (GF := GF) (hG := hG))
    (wp_Snapshot : MemoryStorage.Snapshot.spec (GF := GF) (hG := hG))
    (wp_LastIndex : MemoryStorage.LastIndex.spec (GF := GF) (hG := hG))
    (wp_FirstIndex : MemoryStorage.FirstIndex.spec (GF := GF) (hG := hG))
    (wp_Term : MemoryStorage.Term.spec (GF := GF) (hG := hG))
    (wp_Entries : MemoryStorage.Entries.spec (GF := GF) (hG := hG))
    (wp_Ready : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Ready.spec (GF := GF) (hG := hG))
    (wp_Advance : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Advance.spec (GF := GF) (hG := hG))
    (wp_Tick : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Tick.spec (GF := GF) (hG := hG))
    (wp_Stop : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Stop.spec (GF := GF) (hG := hG))
    (wp_ReadIndex : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReadIndex.spec (GF := GF) (hG := hG))
    (wp_Step : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Step.spec (GF := GF) (hG := hG))
    (wp_ReportUnreachable : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReportUnreachable.spec (GF := GF) (hG := hG))
    (wp_ReportSnapshot : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReportSnapshot.spec (GF := GF) (hG := hG))
    (wp_Propose : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Propose.spec (GF := GF) (hG := hG))
    (wp_ApplyConfChange : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ApplyConfChange.spec (GF := GF) (hG := hG)) :
    NodeStartSpecR (GF := GF) := by
  intro γr E b ss wal cl sd dq bv cv lok γs hw pv ctxs issued σ cs S m A₀ k0 sdK sdO
  letI : MemStorReg GF := ⟨γr.reg⟩
  letI := srvStor (GF := GF) γr
  iintro %Φ Hpre HΦ
  iNamed Hpre
  obtain ⟨Hcfg, Hhb, Hwal, Hfit, H0, Hsz, Hba, Hac, Hboot, Hhold, Hterm, Hcs, Hcsb, Hnsm, Hm⟩ := Hraft
  have Hbc : σ.b ≤ σ.commit := Hhold.2.2.2.2.2.1
  -- (2026-11-24, d6 step 3; raft's option D) raft's configuration point, at or below the stored
  -- commit (`RestartNode.spec`'s): the backend's consistent index, or the stored commit if the WAL's
  -- ends below it (the server's membership is the voters' at both, `srv_confAt_simple`)
  have Hba' : σ.b ≤ min A₀.length σ.commit := Nat.le_min.2 ⟨Hba, Hbc⟩
  -- the cluster untraced (`srvClusterOk`'s, in the server's raft-log invariant)
  ihave %HtrC : ⌜Cluster.trace γr.cl = none⌝ $$ []
  · iunfold srvRaftLogInv at Hlinv
    icases Hlinv with ⟨-, #Hclok, -⟩
    iapply srvClusterOk_untraced (⟨γr, [], W64 0⟩ : ServerRaftNames) $$ Hclok
  -- (I-N; member-start lead 24a) raft's view at `A₀`: the applied members' ids, `vs.take (max k0 |A₀|)`
  -- (`srvMemIds_rlog`), the boot prefix inside the bootstrap batch, the voters past it
  imod srvMemIds_rlog ⟨γr, [], W64 0⟩ k0 A₀ $$ [Hlinv HA0] with %HW
  · iframe Hlinv HA0
  obtain ⟨HW, Hbv, -⟩ := HW
  simp only [List.nil_append] at HW
  rw [Hbv] at HW
  ihave %Hvs0 : ⌜γr.vs ≠ [] ∧ γr.boot.length = γr.vs.length ∧ γr.cl.bootLen = γr.boot.length⌝ $$ []
  · ihave #Hi := Hlinv
    iunfold srvRaftLogInv at Hi
    icases Hi with ⟨-, #Hclok, -, -, -, -, %Hv⟩
    iunfold srvClusterOk at Hclok
    icases Hclok with ⟨-, -, -, -, -, -, -, -, %Hbl, -⟩
    ipureintro; exact ⟨Hv.1, Hv.2.2.1.1, Hbl⟩
  obtain ⟨Hvsne, Hbvs, Hbl⟩ := Hvs0
  have HWsub : srvMemIds (W64 0) γr.boot k0 A₀ ⊆ γr.cfg := by
    rw [HW]
    refine (GMap.elem_of_subseteq _ _).2 fun x hx => ?_
    unfold SrvRaft.cfg
    rw [GMap.elem_of_list_to_set] at hx ⊢
    exact List.mem_of_mem_take hx
  -- the restarted storage's snapshot valid (D4) and its persistent part, for the frozen terms
  imod walSnapCS_valid ⟨γr, [], W64 0⟩ σ cs ⊤ (by simp) (by simp) Hterm (srvMemIds (W64 0) γr.boot k0 A₀)
      HWsub H0
      (fun hb hE => by
        obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil Hvsne
        have hin : x ∈ (GMap.listToSet (γr.vs.take (max k0 A₀.length)) : GSet w64) := by
          rw [GMap.elem_of_list_to_set, hx, show max k0 A₀.length = (max k0 A₀.length - 1) + 1 by omega,
            List.take_succ_cons]
          exact List.mem_cons_self ..
        rw [← HW, hE] at hin
        exact GMap.not_elem_of_empty _ hin)
      (fun hb => by
        rw [HW, List.take_of_length_le (by show γr.vs.length ≤ _; simp only at hb; omega)]; rfl)
      (by rw [← Hm]; exact Hcs) Hcsb $$ [$Hlinv $Hcert]
    with Hval
  ihave %Hlt := restart_lastTerm γr A₀ σ Hba Hterm $$ [$HA0 $Hcert]
  iunfold memStorRestarted at Hrest
  icases Hrest with ⟨Hfresh, Hmeta, #Hcp, #He0, Hsn, Hents, Hend⟩
  ihave #Hfz : srvFrozenTerms γs 1 (A₀.take σ.b) $$ []
  · have hlen : (A₀.take σ.b).length = σ.b := by simp; omega
    iapply srvFrozenTerms_restart γs (A₀.take σ.b) (memDummy (walSnapCS σ cs)) Hlt
    rw [hlen]
    iframe Hcp He0
  imod (dghostVar_alloc (GF := GF) (A := GName) default) with ⟨%pin, HpinW⟩
  ihave #Himage : isCommittedLogLb γr.cl (A₀.map EntryModel.toLE) $$ []
  · iunfold srvRLogLb at HA0
    icases HA0 with ⟨#Himage, -⟩
    iExactEq Himage
    simp [srvLE]
  iapply wp_fupd
  -- (2026-11-24, D6 T4 option (a), item 1) raft's L1 at the restored durable state: `A₀` committed
  -- before every campaign so far (`rnRestartOk`'s mark)
  imod raftState_cmtBefore γr.cl srvClusterN ⊤ (by simp) cv.ID' S (A₀.map EntryModel.toLE)
    $$ [$HrS $Hclu $Himage] with ⟨HrS, #Hcb⟩
  imod replaySeed_facts γr.cl cv.ID' srvClusterN S σ (A₀.map EntryModel.toLE)
      Hhold (by simp; exact Nat.le_trans Hac Hhold.2.2.2.2.2.2.1) $$ [$Hclu $HrS $Himage]
    with ⟨HrS, %hseed⟩
  ihave Hrest : memStorRestarted bv.storage' γs σ cs $$ [Hfresh Hmeta Hsn Hents Hend]
  · iunfold memStorRestarted
    iframe Hfresh Hmeta Hcp He0 Hsn Hents Hend
  wp_apply (wp_bnr E γr b ss wal cl sd dq bv cv lok γs [] hw pv [] ctxs
    (fun K => iprop(memStorInvT bv.storage' γs γr.cl K (srvStoredOrigin γr.cl E.γr.cursor pin σ.b) ∗ memStorMeta bv.storage' γs σ.hs ∗
      memSnapNone γs (walSnapCS σ cs)))
    (.restart σ cs S (min A₀.length σ.commit) m A₀) k0 sdK sdO none (fun sv => iprop(snapshotValid γr.cl sv ∗ (srvStoredOrigin γr.cl E.γr.cursor pin σ.b) sv)) (fun _ => by iintro ⟨H, -⟩; iexact H))
    $$ [Hb Hc Hrest Hval Hpeers HrS Hvac Hwrec]
    as %r Hpost
  · iframe #; iframe Hb Hc Hpeers
    isplitr
    · ipureintro; exact ⟨Hhb, Hwal, HtrC⟩
    isplitl [Hwrec]
    · simp only [rnBootWal]
      isplitl [Hwrec]
      · iexact Hwrec
      isplitr
      · ipureintro; exact Hwvok
      isplitr
      · iexact Hcert
      iframe HP Hwdur
    simp only [rnBootPre]
    isplitr
    · ipureintro; exact ⟨Hcfg, Hba', Nat.min_le_right _ _, Hboot, Hcs, Hhold, Hnsm⟩
    isplitl [Hrest Hval]
    · iintro %Ψ HΨ
      wp_apply replayTermsFromStorage.wp_proof wp_FirstIndex wp_LastIndex wp_Entries
          RaftLink.entryGetIndex RaftLink.entryGetTerm bv.storage' γs σ cs (hseed.1.imp fun h => h.1)
          $$ [$Hpkg $Hlock $Hrest] as %out ⟨Hrest, #Hterms⟩
      iapply HΨ
      iframe Hterms
      iapply srvMem_restartStorage wp_InitialState wp_Snapshot wp_LastIndex wp_FirstIndex wp_Term
        wp_Entries γr bv.storage' γs E.γr.cursor pin σ cs 0 _ Hbc HtrC Hγsz Hnsm
      iframe Hreg Hlock Hrest Hval
      iintro %K Hi Hm Hn
      iframe Hi Hm Hn
    isplitr
    · iExactEq Hclu; rfl
    isplitr
    · iExactEq Hrf; rfl
    isplitl [Hvac]
    · iExactEq Hvac; rfl
    isplitl [HrS]
    · iExactEq HrS; rfl
    rw [Nat.min_eq_left Hac]
    iExactEq Hconf; rfl
  icases Hpost with ⟨%n, %γw, %f, %st, %terms, %Hnames, #Hnode, Hrun, #Hpin, Hbpost, #Hidri, #Hsti, Hrd1, Hrd2,
    #Hseed, Hbuilt, Hb, Hpeers, #Hdur, #Harm, #Hbcw, Hwapp, -, Hown, ⟨#Hminv, Hmeta, Hsnone⟩⟩
  iunfold rnBootOwn at Hown
  icases Hown with ⟨Hwview, Hwstop, -⟩
  simp only [rnBootPost, RNBoot.P]
  icases Hbpost with ⟨%l, #Hl, %Hll, Hdrv, Hncfg, #Hst0⟩
  simp only [RNBoot.a0, RNBoot.t0, RNBoot.commit0, RNBoot.snap0] at Hnames
  obtain ⟨Hwnode, Hwid, Hwnl, Hwpre, Hwms, Hwγs, Hwwal, Hwsd, Hwsdo, Hwss, Hwa0, Hwt0, Hwc0, Hws0, Hwk0⟩ := Hnames
  imod dghostVar_update n.installs pin default $$ HpinW with HpinW
  imod dghostVar_persist pin 1 n.installs $$ HpinW with #Hloc
  ihave #Hattach : srvAttachedMem bv.storage' γs γr.cl γw.key E.γr.cursor γw.nl γw.snap0 $$ []
  · rw [Hwnl, Hws0]
    iunfold srvAttachedMem
    iexists pin
    iframe Hloc Hpin Hminv
  -- the driver's delivered log is the backend's up to the base (committed logs agree)
  ihave %Hleq : ⌜l = srvLE ⟨γr, [], W64 0⟩ (A₀.take σ.b)⌝ $$ []
  · iunfold srvRLogLb at HA0
    icases HA0 with ⟨#HAc, -⟩
    icases isCommittedLogLb_agree γr.cl l (srvLE ⟨γr, [], W64 0⟩ A₀) $$ [Hl HAc] with %Hag
    · iframe Hl HAc
    ipureintro
    have hSL : (srvLE ⟨γr, [], W64 0⟩ A₀).length = A₀.length := by simp [srvLE]
    have e : srvLE ⟨γr, [], W64 0⟩ (A₀.take σ.b) = (srvLE ⟨γr, [], W64 0⟩ A₀).take l.length := by
      rw [Hll]; simp [srvLE, List.map_take]
    rw [e]
    rcases Hag with h | h
    · exact List.prefix_iff_eq_take.1 h
    · have := h.length_le
      rw [hSL] at this
      have heq : srvLE ⟨γr, [], W64 0⟩ A₀ = l := List.IsPrefix.eq_of_length h (by omega)
      rw [heq, List.take_length]
  subst Hleq
  iunfold rnBuilt at Hbuilt
  iNamed Hbuilt
  obtain ⟨Hrvlg, Hrvcfg⟩ := Hrv
  have Hsrv : γw.srv = ⟨γr, [], W64 0⟩ := by
    unfold RNNames.srv; rw [Hwnode, Hwpre]
  -- the bridges
  ihave #Hfits' : rnLogFits γw $$ []
  · iunfold rnLogFits; ipureintro; rw [Hwnode]; exact Hfit
  ihave #Hreg' : rnMemStorReg γw $$ []
  · unfold rnMemStorReg RNNames.reg; rw [Hwms, Hwγs, Hwnode]; iexact Hreg
  ihave #Hpraft : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
  · iPkgInit
  ihave #Hmsi : isRNMemStor γw γw.ms $$ []
  · iapply isRNMemStor_of_memstorage γw
    iframe Hpraft Hreg'
    rw [Hwms, Hwγs]; iexact Hlock
  ihave #Hisnode : rnIsNode γw $$ []
  · unfold rnIsNode; rw [Hwnode, Hwid, Hwnl]; iexact Hnode
  icases ((nodeRunning_fractional n γr.cl srvClusterN).fractional (1 : Qp).half
      (1 : Qp).half).1 $$ [Hrun] with ⟨Hrun1, Hrun2⟩
  · rw [Qp.half_add_half]; iexact Hrun
  -- the tokens at `P`
  ihave %HAidx : ⌜srvIdxOkW (W64 0) A₀⌝ $$ []
  · iunfold srvRLogLb at HA0; icases HA0 with ⟨-, %h⟩; ipureintro; exact h
  have hidx : srvIdxOkW (W64 0) (A₀.take σ.b) :=
    srvIdxOkW_prefix _ _ _ HAidx (List.take_prefix _ _)
  have hghost : rnGhost γw (A₀.take σ.b) = A₀ := by
    unfold rnGhost
    rw [Hwpre, Hwa0, List.nil_append, List.length_take, Nat.min_eq_left Hba, List.take_append_drop]
  have hcfgv : srvCfgBnd γw.node.cfg := by rw [Hwnode]; exact ⟨H0, Hsz⟩
  -- (I-N; member-start lead 24a) the view's membership row: raft's view the applied members' ids at `A₀` (the premise)
  have hcfgvN : srvCfgOkN (W64 0) γw.node.boot γw.k0 (rnGhost γw (A₀.take σ.b))
      ⟨min A₀.length σ.commit, m⟩ := by
    rw [hghost, Hwnode, Hwk0]
    exact ⟨Nat.min_le_left _ _, Hm⟩
  ihave ⟨Hloop, Happly⟩ := rnToks_of_restart γw (A₀.take σ.b) σ.hs S
      ⟨min A₀.length σ.commit, m⟩ Hwpre hidx (by rw [Hwc0]; exact Nat.le_refl _)
      (by simp [rnLogOf, Hwpre, Hws0, Nat.min_eq_left Hba]) hcfgv hcfgvN (by rw [Hwt0])
    $$ [Hdrv Hncfg Hrun1 Hprod Hcons Hcum Hcum0 Hwview]
  · rw [Hsrv, Hwnode, Hwnl, Hwms, Hwγs]
    ihave Hwview' : rnWalViewK γw.walK ((⟨S, σ.hs, none, srvLE ⟨γr, [], W64 0⟩ (A₀.take σ.b)⟩ : WalView), none) $$ [Hwview]
    · iunfold rnWalViewK; iexists false; iExactEq Hwview; first | rfl | simp [RNBoot.view, RNBoot.isFresh]
    iframe Hdrv Hncfg Hrun1 Hprod Hcons Hcum Hcum0 Hfz Hwview'
  imodintro
  iapply HΦ
  iexists γw, rv
  isplitr
  · ipureintro
    refine ⟨Hwnode, Hwid, Hwpre, Hwms, Hwγs, Hwwal, Hwsd, Hwsdo, Hwss, Hwa0, Hwt0, Hwc0, Hws0, Hwk0, Hrvlg, ?_, ?_, ?_, ?_⟩ <;>
      rw [Hrvcfg]
    all_goals first | rfl | simp only [rnNodeIface, Hwnl]
  ihave #Hsti' : isWalStorage rv.raftNodeConfig'.storage' γw.wal.h γw.ss $$ []
  · rw [Hrvcfg]; iexact Hsti
  ihave Hrd1' : walStorRd rv.raftNodeConfig'.storage' γw.wal.h $$ [Hrd1]
  · rw [Hrvcfg]; iexact Hrd1
  ihave Hrd2' : walStorRd rv.raftNodeConfig'.storage' γw.wal.h $$ [Hrd2]
  · rw [Hrvcfg]; iexact Hrd2
  ihave #Hdur' : rnDurInvK γw.node γw.id γw.walK γw.wal.h $$ []
  · rw [Hwnode, Hwid, Hwwal]; iexact Hdur
  iframe Hsti' Hrd1' Hrd2' Hr Hmu Hloop Happly Hb Hpeers Hattach Hmeta Hsnone Hsc Hwstop Hwapp Hdur' Hbcw
  isplitr
  · iapply rnStepIfc_of_isNode γw (wp_Step γw.node) (wp_ReportUnreachable γw.node)
      (wp_ReportSnapshot γw.node) (by rw [Hwnode]; exact HtrC)
    iframe Hpkg Hisnode
  isplitl [Hrun2]
  · rw [Hwnode, Hwnl]; iexact Hrun2
  -- the installer
  iintro %a %s %tr #Henv' #Hcommi #Hrdi #Hfix Htrf Hlts Hreplay #Htri Hmu' %Hb30
  ihave #Hrsb : rnReadStateBridge E γw $$ []
  · iapply rnReadStateBridge_of_raft E γw $$ Henv'
  ihave #Hni : isRaftNodeIfc E γw (rnNodeIface γw) $$ []
  · iapply isRaftNodeIfc_of_isNode E γw s issued (wp_Ready γw.node) (wp_Advance γw.node)
      (wp_Tick γw.node) (wp_Stop γw.node) (wp_ReadIndex γw.node)
      (wp_ApplyConfChange γw.node) srvMemIds_pend_law_holds
    iframe Hpkg Henv' Hisnode Hcommi Hreg' Hrdi
  ihave #Hlinv' : srvRaftLogInv E.γr.raft $$ []
  · iunfold rnEnvOk at Henv'
    icases Henv' with ⟨-, -, -, #H, -⟩
    iexact H
  ihave #Hprop : raftPropose E.γr.raft (rnNodeIface γw) $$ []
  · iapply raftPropose_of_isNode E γw (wp_Propose γw.node)
    iframe Hpkg Henv' Hisnode Hlinv'
  ihave #Hfix' : rnFixed a
      { rv with raftNodeConfig' := { rv.raftNodeConfig' with transport' := tr } } $$ []
  · simp only [rnFixed]
    iexact Hfix
  have hn0 : ({ rv with raftNodeConfig' := { rv.raftNodeConfig' with transport' := tr } } :
      raftNode).raftNodeConfig'.Node' =
      interface.mkOk (go.GoType.PointerType go_etcd_io.raft.v3.node.ty) #γw.nl.loc := by
    simp only [Hrvcfg, rnNodeIface, Hwnl]
  ihave #Hstate : rnReplayState γw rv.raftNodeConfig'.initialReplayTerms' γw.snap0 $$ []
  · rw [Hrvcfg]
    iunfold rnReplayState
    iexists (σ.ents.map EntryModel.ofM).foldl replayAddEntry []
    isplitr
    · iExactEq Hseed; rfl
    ipureintro
    rw [Hwa0, Hws0]
    exact replaySeed_pending S σ A₀ Hhold hseed.2.1 (hseed.1.imp fun h => h.2) hseed.2.2
  imod (isRaftNode_of_rnParts E γw a
    { rv with raftNodeConfig' := { rv.raftNodeConfig' with transport' := tr } } hn0 Hb30)
    $$ [Htrf Hlts Hreplay Hmu' Hdtok] with ⟨#Hrn, Hdone, #Hnodef, #Htrf⟩
  · iframe Hpkg Henv' Hfits' Hrsb Hreg' Hfix' Htrf Hlts Hreplay Hmu' Hdtok Hstate
    isplitr
    · -- the restart data: the restart disjunct
      iunfold rnRestartOk; iright
      isplitr
      · ipureintro; rw [Hwpre, Hws0, Hwa0, Hwc0]; exact ⟨rfl, Hba, Hac, by rw [Hwnode]; exact Hnsm⟩
      isplitr
      · rw [Hsrv, Hwa0]; iexact HA0
      -- (2026-11-24, the lifetime law) the node's start term, the restored term (`StorageHoldsHF`)
      isplitr
      · rw [Hwnl, Hwt0, Hhold.2.2.2.1]; iexact Hst0
      rw [Hwnode, Hwid, Hwt0, Hhold.2.2.2.1, Hwa0]; iexact Hcb
    simp only [Hrvcfg]
    iframe Hidri Hsti Htri Hmsi
    isplitr
    · rw [← Hwnl]
      iexact Hni
    isplitr
    · ipureintro; exact Hwms.symm
    isplitr
    · rw [Hwnode, Hwid, Hwwal]; iexact Hdur
    isplitr
    · rw [Hwnode, Hwnl]; iexact Harm
    isplitr
    · rw [Hwnode, Hwid, Hwsd]
      iintro !> %j #Hsaved - Hnc !>
      iframe Hnc
      iintro !>
      iapply Hsdr $$ %j Hsaved
    iunfold rnParts at Hparts
    iunfold rnParts
    iNamed Hparts
    simp only [named]
    iframe #
  imodintro
  iframe Hrn Hdone Htrf Hprop
  have hn : rnNodeIface γw =
      ({ rv with raftNodeConfig' := { rv.raftNodeConfig' with transport' := tr } } : raftNode).raftNodeConfig'.Node' := by
    simp only [Hrvcfg, rnNodeIface, Hwnl]
  rw [hn]
  iexact Hnodef


end compose

end EtcdGrove
end Perennial
