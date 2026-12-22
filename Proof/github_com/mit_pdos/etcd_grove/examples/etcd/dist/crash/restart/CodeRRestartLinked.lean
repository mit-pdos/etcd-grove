/- W61. Restart one member at its open WAL, carrying the keep's handle row through the call. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NodeStartLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.Ops

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.codeR_restart

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
section call
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-R, I-W, I-CU. Restart consumes the vacancy and state of the very member to
which the WAL was handed. The remaining keep row refers to this open handle. -/
def input (γ : SrvRaft) (id : w64) (sd : w64 → IProp GF) (keep : WalH GF → IProp GF) (h : WalH GF)
    (σ : StorContents) (S : RaftState) : IProp GF :=
  iprop((∃ x, nodeVacantA γ.cl id x) ∗ raftState γ.cl id S ∗
    (∃ (γhs γab : GName) (mdw : Robust.WalMeta) (k : Nat),
      rnRestartWal γ.cl (γ.snapLoc id) h γhs (walAbsPartK γab mdw) sd σ k ∗
      walHistAccK h γhs (walAbsPartK γab mdw) γ.cl sd k) ∗ keep h)

/-- I-R, I-W. The restart call at the server's committed configuration.
The restart core already derives confAt and the simple configuration before calling.
The linear row is returned at the newly allocated node's WAL handle. -/
abbrev law : Prop :=
  ∀ (keep : WalH GF → IProp GF),
  ∀ (γr : SrvRaft) (E : RNEnv GF) (b ss wal cl : Loc) (sd : GoString) (dq : DFrac)
    (bv : bootstrappedRaft) (cv : Config) (lok : GoInterfaceOk) (γs : MemStorNames)
    (hw : WalH GF) (pv : List Peer) (ctxs : List (List w8)) (issued : GName)
    (σ : StorContents) (cs : ConfStateM) (S : RaftState) (m : Membership) (A₀ : List EntryModel) (k0 : Nat)
    (sdK sdO : w64 → IProp GF),
    letI : MemStorReg GF := ⟨γr.reg⟩
    letI := srvStor (GF := GF) γr
    {{ "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        "%Hraft" ∷ ⌜rnRestartCfg bv cv lok pv ∧ 0 < sint.Z bv.heartbeat' ∧ wal = hw.w ∧
          receiptBound GF + γr.boot.length ≤ 2 ^ 61 ∧ W64 0 ∉ γr.cfg ∧ GMap.size γr.cfg < 2 ^ 62 ∧
          σ.b ≤ A₀.length ∧ A₀.length ≤ σ.commit ∧ γr.cl.bootLen ≤ σ.commit ∧ StorageHoldsHF S σ ∧
          (∀ m' : SnapshotMetadataM, σ.snap = some (SnapshotM.mk [] m') → m'.Term' = σ.base.term') ∧
          confStateIs cs (Membership.simple γr.cfg) ∧
          (cs.Voters'.length + cs.Learners'.length + cs.VotersOutgoing'.length +
            cs.LearnersNext'.length : Int) ≤ 2 ^ 62 ∧
          ¬ clusterNoSnap γr.cl ∧ γr.boot.length ≤ max k0 A₀.length⌝ ∗
        "#Hsdr" ∷ □ (∀ j : w64, (∀ γd : GName, ⌜γr.snapLoc cv.ID' = some γd⌝ -∗ snapSaved γd j) -∗ sdK j) ∗ "#Hwdur" ∷ walSnapDur sdK σ ∗
        "#Hlgz" ∷ zapLoggerOk bv.lg' ∗
        "Hb" ∷ b ↦{dq} bv ∗ "Hc" ∷ bv.config' ↦ cv ∗ "#Hlok" ∷ isLogger lok ∗
        "#Hreg" ∷ memStorReg bv.storage' γs ∗ "#Hlock" ∷ memStorLock bv.storage' γs ∗
        "Hrest" ∷ memStorRestarted bv.storage' γs σ cs ∗
        "%Hγsz" ∷ ⌜γs.sz = true⌝ ∗
        "Hpeers" ∷ bv.peers' ↦*{dq} pv ∗ "#Hctx" ∷ peersCtx pv ctxs ∗
        "#Hclu" ∷ isCluster γr.cl srvClusterN ∗ "#Hrf" ∷ readyFits γr.cl srvClusterN ∗
        "Hpr" ∷ input γr cv.ID' sdK keep hw σ S ∗
        "#Hconf" ∷ confAt γr.cl A₀.length m ∗
        "#Hlinv" ∷ srvRaftLogInv ⟨γr, [], W64 0⟩ ∗ "#HA0" ∷ srvRLogLb ⟨γr, [], W64 0⟩ A₀ ∗
        "#Hcert" ∷ walSnapCert γr.cl σ ∗
        "#Hrs" ∷ rnRaftStatusOk ∗
        "#Hcl" ∷ rnClusterOk cl ∗
        "#Hssi" ∷ snap.isSnapshotter ss sd ∗
        "%Hwvok" ∷ ⌜ViewOkB ⟨S, σ.hs, none, srvLE ⟨γr, [], W64 0⟩ (A₀.take σ.b)⟩ σ⌝ ∗
        "#HP" ∷ isCommittedLogLb γr.cl (srvLE ⟨γr, [], W64 0⟩ (A₀.take σ.b)) }}
      (App (App (App (Val (b @!! go.GoType.PointerType bootstrappedRaft.ty @!! go!"newRaftNode"))
        (Val #ss)) (Val #wal)) (Val #cl))
    {{ (r : Loc), RET #r;
        ∃ (γw : RNNames GF) (rv : raftNode),
          ⌜γw.node = γr ∧ γw.id = cv.ID' ∧ γw.pre = [] ∧ γw.ms = bv.storage' ∧ γw.γs = γs ∧
            γw.wal.h = hw ∧ γw.walK.sd = sdK ∧ γw.sdo = sdO ∧ γw.ss = ss ∧ γw.a0 = A₀ ∧ γw.t0 = σ.hs.Term' ∧ γw.commit0 = σ.commit ∧
            γw.snap0 = σ.b ∧ γw.k0 = k0 ∧
            rv.lg' = bv.lg' ∧ rv.raftNodeConfig'.raftStorage' = bv.storage' ∧
            rv.raftNodeConfig'.heartbeat' = bv.heartbeat' ∧
            rv.raftNodeConfig'.transport' = GoInterface.nil ∧
            rv.raftNodeConfig'.Node' = rnNodeIface γw⌝ ∗
          isWalStorage rv.raftNodeConfig'.storage' γw.wal.h γw.ss ∗
          walStorRd rv.raftNodeConfig'.storage' γw.wal.h ∗ walStorRd rv.raftNodeConfig'.storage' γw.wal.h ∗
          r ↦ rv ∗ rv.tickMu' ↦ (zero_val sync.RWMutex) ∗
          rnStepIfc γw (rnNodeIface γw) ∗
          rnLoopTok γw (A₀.take σ.b) ∗ rnApplyTok γw (A₀.take σ.b) ∗
          (letI := srvStor (GF := GF) γw.node; nodeRunning γw.nl γw.node.cl srvClusterN (1 : Qp).half) ∗
          (∀ (a s : Loc) (tr : GoInterface), rnEnvOk E γw -∗ srvCommittedInv s E.γr -∗
            srvRdCtxInv E.γr.raft issued -∗
            rnFixed a rv -∗ rnTransportAddr a ↦□ tr -∗ rnLatestTickTsAddr a ↦ rv.latestTickTs' -∗
            rnReplayTermsAddr a ↦ rv.raftNodeConfig'.initialReplayTerms' -∗
            isRNTransport E tr -∗ rv.tickMu' ↦ (zero_val sync.RWMutex) -∗
            ⌜threadBound GF ≤ 2 ^ 29⌝ ={⊤}=∗
            isRaftNode E γw a ∗ rnWorkerStartTok E.keep γw a ∗
            rnNodeAddr a ↦□ rnNodeIface γw ∗ raftPropose E.γr.raft (rnNodeIface γw) ∗
            rnTransportAddr a ↦□ tr) ∗
          b ↦{dq} bv ∗ bv.peers' ↦*{dq} pv ∗
          srvAttachedMem bv.storage' γs γr.cl γw.key E.γr.cursor γw.nl γw.snap0 ∗ memStorMeta bv.storage' γs σ.hs ∗
          memSnapNone γs (walSnapCS σ cs) ∗
          rnStopClaim γw ∗
          rnDurInvK γw.node γw.id γw.walK γw.wal.h ∗ □ γw.walK.bc ∗ token γw.wal.stop ∗ token γw.wal.app ∗
          keep γw.wal.h }}

set_option maxHeartbeats 0 in
theorem of_nodeStart (start : NodeStartSpecR (GF := GF) (hG := hG)) :
    law (GF := GF) (hG := hG) := by
  intro keep γr E b ss wal cl sd dq bv cv lok γs hw pv ctxs issued σ cs S m A₀ k0 sdK sdO
  letI : MemStorReg GF := ⟨γr.reg⟩
  letI := srvStor (GF := GF) γr
  iintro %Φ Hpre HΦ
  iNamed Hpre
  iunfold input at Hpr
  icases Hpr with ⟨Hvac, HrS, Hwrec, Hkeep⟩
  -- (member-start lead 24a) `NodeStartSpecR`'s membership form: the configuration at `A₀` the voters'
  -- (`srv_confAt_eq_simple`), the applied members' ids the voters (`srvMemIds_cfg_inv`, the boot log within)
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, Hcs, H13, H14, Hk0b⟩ := Hraft
  imod srv_confAt_eq_simple ⟨γr, [], W64 0⟩ (srvLE ⟨γr, [], W64 0⟩ A₀) A₀.length m
      (by simp [srvLE]) ⊤ (by simp) (by simp) $$ [$Hlinv $Hconf] with %Hm
  · iunfold srvRLogLb at HA0; icases HA0 with ⟨#H, -⟩; iexact H
  imod srvMemIds_cfg_inv ⟨γr, [], W64 0⟩ k0 A₀ ⊤ (by simp) (by simpa using Hk0b) $$ [Hlinv HA0] with %HidsA
  · iframe Hlinv HA0
  simp only [List.nil_append] at HidsA
  ihave #HconfV : confView γr.cl A₀.length m $$ []
  · iunfold confView; ileft; iexact Hconf
  have Hcs' : confStateIs cs m := by rw [Hm]; exact Hcs
  have Hmv : m = Membership.simple (srvMemIds (W64 0) γr.boot k0 A₀) := by
    rw [Hm]; show _ = Membership.simple (srvMemIds (W64 0) γr.boot k0 A₀); rw [HidsA]
  -- (member-start lead 26) `NodeStartSpecR`'s received-snapshot row (`isRaftNode`'s form) from this law's stronger one
  ihave #Hsdr' : □ (∀ j : w64, □ (∀ γd : GName, ⌜γr.snapLoc cv.ID' = some γd⌝ -∗ snapSaved γd j) -∗
      £ 1 -∗ |NC={⊤}=> □ sdK j) $$ []
  · iintro !> %j #Hsaved - Hnc !>
    iframe Hnc
    iintro !>
    iapply Hsdr $$ %j Hsaved
  wp_apply (start γr E b ss wal cl sd dq bv cv lok γs hw pv ctxs issued σ cs S m A₀ k0 sdK sdO)
    $$ [Hb Hc Hrest Hpeers Hvac HrS Hwrec] as %r ⟨%γw, %rv, %hn, Hpost⟩
  · iframe Hb Hc Hrest Hpeers Hvac HrS Hwrec
    iframe #
    ipureintro
    exact ⟨⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, Hcs', H13, H14, Hmv⟩, Hγsz, Hwvok⟩
  iapply HΦ
  iexists γw, rv
  isplitr
  · ipureintro; exact hn
  have he : γw.wal.h = hw := hn.2.2.2.2.2.1
  ihave Hout : keep γw.wal.h $$ [Hkeep]
  · rw [he]; iexact Hkeep
  iframe Hout
  iexact Hpost

theorem law_holds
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
    law (GF := GF) (hG := hG) :=
  of_nodeStart (raftNode_of_RestartNode wp_bnr wp_InitialState wp_Snapshot wp_LastIndex
    wp_FirstIndex wp_Term wp_Entries wp_Ready wp_Advance wp_Tick wp_Stop wp_ReadIndex wp_Step
    wp_ReportUnreachable wp_ReportSnapshot wp_Propose wp_ApplyConfChange)

#print axioms of_nodeStart
#print axioms law_holds
end call

end Perennial.EtcdGrove.etcd_dist.Skel.codeR_restart
