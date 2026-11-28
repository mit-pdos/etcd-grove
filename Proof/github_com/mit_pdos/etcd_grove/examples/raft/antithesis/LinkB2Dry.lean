/-
Lean-first (no Rocq counterpart). #33 parity B2: **the B2 link dry run** (a linking module,
`etc/tier-linking.txt`), before the switch (one commit at the end of B2 makes every `<F>.specB2` the
`<F>.spec` and links them in `Link.lean`).

- `AntHarness.Cluster.run_dryB2`: `Cluster.run.specB2` from every B2 proof there is (`Cluster.run`'s,
  `Cluster.handle`'s, the input callees', `node.input`'s, `node.drain`'s with `drainSyncB2`,
  `drainSendB2`, `drainAdvanceB2`, `node.parallel` (`parReqB2`, `parWriteB2`), the reporting specs'),
  the Sim's theorems, raft's laws and API results and `Link.lean`'s B1 results whose specs B2 keeps;
  `node.start`'s; no hypothesis.
- `raft_antithesis_robust_durable_of`: the B2 top-level statement (the DRAFT
  `raft_antithesis_robust_durable.spec`, `Spec/.../TopLevelRobustness.lean`) from `Link.lean`'s
  `wp_MainB2` and the adequacy, its one hypothesis `RunCluster.specB2` (not proved yet: its proof
  will take `Cluster.run.specB2`, which `Cluster.run_dryB2` proves).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Adequacy
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.TopLevelRobustness
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2SyncWp
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2SendWp
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2AdvWp
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2ParReqWp
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2ParWriteWp
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__parallel
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__drainAsync
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.isRequest
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.b2i
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.SendXD
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.QuietD
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.MemP
public import Proof.go_etcd_io.raft.v3.MemstorageInstance

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 github_com.mit_pdos.etcd_grove.examples.raft.antithesis

section dry
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [AntHarness.AntStor GF]
-- the run's storage model, as B1's `wp_run`/`wp_start` (and `node.start.wp_proofB2`'s, and what
-- `RunCluster`'s proof takes `Cluster.run`'s spec at)
attribute [local instance] AntHarness.antStorageModelNC

/-- **`Cluster.run.specB2` from the B2 proofs**, with no hypothesis (at the run's storage model
`antStorageModelNC`, as `RunCluster`'s proof takes it). -/
theorem AntHarness.Cluster.run_dryB2 :
    AntHarness.Cluster.run.specB2 (GF := GF) (hG := hG) := by
  intro _
  have wp_emit := AntHarness.node.emit.wp_proofB2 (GF := GF) (hG := hG) AntHarness.Recorder.wp_record
  have wp_reportCause := AntHarness.node.reportCause.wp_proofB2 (GF := GF) (hG := hG) wp_emit
  have wp_stateEv := AntHarness.node.stateEv.wp_proofB2 (GF := GF) (hG := hG) AntHarness.node.wp_entries
    AntHarness.wp_firstIndex AntHarness.wp_Name raftpb.HardState.wp_GetTerm raftpb.HardState.wp_GetVote
    raftpb.HardState.wp_GetCommit
  have wp_announce := AntHarness.node.announce.wp_proofB2 (GF := GF) (hG := hG) wp_emit AntHarness.wp_below
  have wp_saveDisk := AntHarness.node.saveDisk.wp_proofB2 (GF := GF) (hG := hG) AntHarness.disk.wp_save
  have wp_parts := AntHarness.node.parts.wp_proofB2 (GF := GF) (hG := hG) AntHarness.wp_u64p
    raftpb.HardState.wp_GetTerm raftpb.HardState.wp_GetVote raftpb.HardState.wp_GetCommit
  have wp_sendEv := AntHarness.node.sendEv.wp_proofB2 (GF := GF) (hG := hG) AntHarness.node.wp_msg
  have wp_deliver := AntHarness.Cluster.deliver.wp_proofB2 (GF := GF) (hG := hG)
  have wp_send := AntHarness.Cluster.send.wp_proofB2 (GF := GF) (hG := hG) wp_deliver
    AntHarness.Cluster.wp_node AntHarness.wp_below raftpb.Message.wp_GetType raftpb.Message.wp_GetTo
    raftpb.Message.wp_GetFrom _root_.Perennial.sync.WaitGroup.wp_Add _root_.Perennial.sync.WaitGroup.wp_Done
    proto.ClonePb.wp_proof rnTermLB_persistent
  have wp_sendMsg := AntHarness.node.sendMsg.wp_proofB2 (GF := GF) (hG := hG) wp_send proto.ClonePb.wp_proof
  have wp_isRequest := AntHarness.isRequest.wp_proof (GF := GF) (hG := hG) raftpb.Message.wp_GetType
  have wp_reads := AntHarness.node.reads.wp_proofB2 (GF := GF) (hG := hG) wp_reportCause wp_emit
  have wp_applyCommitted := AntHarness.node.applyCommitted.wp_proofB2 (GF := GF) (hG := hG) wp_reportCause
    wp_emit AntHarness.node.wp_entries AntHarness.node.wp_switchConf raftpb.Entry.wp_GetIndex
  have h_sync := AntHarness.drainSyncB2 (GF := GF) (hG := hG) AntHarness.view_update rawNode_wf
    rawNode_logRecs rawNode_leader rawNode_vote rawNode_commit rawNode_committed rawNode_commitInv
    rawNode_term_tc rnTermLB_persistent rawNode_appended rawNode_logTerms wp_reportCause wp_stateEv
    AntHarness.wp_withByRole wp_emit wp_announce wp_saveDisk AntHarness.node.wp_storeSave wp_parts
  have h_send := AntHarness.drainSendB2 (GF := GF) (hG := hG) AntHarness.view_update rnTermLB_persistent
    rnTermLB_le AntSim.antSim_sendXD_in wp_isRequest wp_reportCause wp_sendEv wp_emit wp_sendMsg
  have h_adv := AntHarness.drainAdvanceB2 (GF := GF) (hG := hG) AntHarness.view_update rawNode_wf wp_reads
    wp_applyCommitted (RawNode.Advance.wp_apiProof raft.wp_Step) AntHarness.node.wp_sent
  have h_req := AntHarness.parReqB2 (GF := GF) (hG := hG) AntHarness.view_update rnTermLB_persistent
    rnTermLB_le wp_isRequest wp_reportCause wp_sendEv wp_emit wp_sendMsg
  have h_write := AntHarness.parWriteB2 (GF := GF) (hG := hG) AntHarness.view_update wp_stateEv
    wp_announce wp_saveDisk wp_emit AntHarness.node.wp_storeSave
  have wp_parallel := AntHarness.node.parallel.wp_proof (GF := GF) (hG := hG) AntHarness.view_update
    rawNode_wf rawNode_logRecs rawNode_leader rawNode_vote rawNode_commit rawNode_committed
    rawNode_commitInv rawNode_term_tc rnTermLB_persistent rawNode_appended AntSim.antSim_memP_in
    wp_reportCause wp_stateEv AntHarness.wp_withByRole (AntHarness.b2i.wp_proof) wp_emit h_req h_write
  have wp_drain := AntHarness.node.drain.wp_proofB2 (GF := GF) (hG := hG)
    (RawNode.HasReady.wp_apiProof SoftState.wp_equal wp_IsEmptyHardState wp_isHardStateEqual
      raftLog.wp_hasNextUnstableSnapshot raftLog.wp_hasNextUnstableEnts raftLog.wp_hasNextCommittedEnts
      raft.wp_softState raft.wp_hardState)
    AntHarness.view_update AntSim.antSim_noReadyD_in AntHarness.node.drainAsync.wp_proof
    (RawNode.Ready.wp_apiProof RawNode.wp_readyWithoutAccept RawNode.wp_acceptReady)
    rawNode_wf rawNode_noSnap rawNode_term_tc rnBudget_persistent rnTermLB_persistent rawNode_logRecs
    rawNode_logTerms rnTermLB_rb AntHarness.wp_roleOf wp_IsEmptyHardState wp_IsEmptySnap wp_parallel
    h_sync h_send h_adv
  have wp_input := AntHarness.node.input.wp_proofB2 (GF := GF) (hG := hG) wp_drain
  have wp_tick := AntHarness.node.tick.wp_proofB2 (GF := GF) (hG := hG)
    (RawNode.Tick.wp_apiProof raft.wp_tickElection raft.wp_tickHeartbeat) wp_input rawNode_wf
    rawNode_term_tc rawNode_raise_tc rnBudget_persistent rnBudget_spend AntHarness.view_update
  have wp_step := AntHarness.node.step.wp_proofB2 (GF := GF) (hG := hG)
    (RawNode.Step.wp_apiProof wp_IsResponseMsg wp_IsLocalMsg wp_IsLocalMsgTarget raft.wp_Step
      raftpb.Message.wp_GetType raftpb.Message.wp_GetFrom)
    wp_input AntHarness.wp_msgOf raftpb.Message.wp_GetType rawNode_wf rawNode_term_tc rawNode_raise_tc
    rnBudget_persistent rnBudget_step AntHarness.view_update
  have wp_propose := AntHarness.node.propose.wp_proofB2 (GF := GF) (hG := hG)
    (RawNode.Propose.wp_apiProof raft.wp_Step raftpb.MessageType.wp_Enum) wp_input rnBudget_persistent
    AntHarness.view_update
  have wp_readIndex := AntHarness.node.readIndex.wp_proofB2 (GF := GF) (hG := hG)
    (RawNode.ReadIndex.wp_apiProof raft.wp_Step raftpb.MessageType.wp_Enum) wp_input wp_emit
    rnBudget_persistent AntHarness.view_update
  have wp_transferLeader := AntHarness.node.transferLeader.wp_proofB2 (GF := GF) (hG := hG)
    (RawNode.TransferLeader.wp_apiProof raft.wp_Step raftpb.MessageType.wp_Enum) wp_input
    rnBudget_persistent AntHarness.view_update
  have wp_campaign := AntHarness.node.campaign.wp_proofB2 (GF := GF) (hG := hG)
    (RawNode.Campaign.wp_apiProof raft.wp_Step raftpb.MessageType.wp_Enum) wp_input rawNode_wf
    rawNode_term_tc rawNode_raise_tc rnBudget_persistent rnBudget_spend AntHarness.view_update
  have wp_unreachable := AntHarness.node.unreachable.wp_proofB2 (GF := GF) (hG := hG)
    (RawNode.ReportUnreachable.wp_apiProof raft.wp_Step raftpb.MessageType.wp_Enum) wp_input
    rnBudget_persistent AntHarness.view_update
  have wp_handle := AntHarness.Cluster.handle.wp_proofB2 (GF := GF) (hG := hG) wp_step wp_propose
    wp_readIndex wp_transferLeader wp_campaign wp_unreachable AntHarness.wp_coin AntHarness.wp_below
  have wp_storeConf := AntHarness.node.storeConf.wp_proofB2 (GF := GF) (hG := hG) MemoryStorage.wp_Snapshot
    raftpb.Snapshot.wp_GetMetadata raftpb.SnapshotMetadata.wp_GetIndex
  have wp_alone := AntHarness.node.alone.wp_proofB2 (GF := GF) (hG := hG)
  have h_start := AntHarness.node.start.wp_proofB2 (GF := GF) (hG := hG) AntHarness.disk.wp_save
    AntHarness.wp_u64p AntHarness.wp_bootData wp_IsEmptyHardState AntHarness.wp_memoryOf
    AntHarness.wp_copyHardState _root_.Perennial.sync.atomic.wp_StoreUint64 AntHarness.node.wp_storeBase
    wp_storeConf MemoryStorage.wp_LastIndex MemoryStorage.wp_Term raftpb.HardState.wp_GetTerm
    raftpb.HardState.wp_GetVote raftpb.HardState.wp_GetCommit AntHarness.wp_Name AntHarness.wp_idNames
    raftpb.ConfState.wp_GetVoters raftpb.ConfState.wp_GetVotersOutgoing wp_emit
    AntHarness.bootStorage.wp_InitialState AntHarness.bootStorage.wp_Snapshot
    AntHarness.bootStorage.wp_LastIndex AntHarness.bootStorage.wp_FirstIndex AntHarness.bootStorage.wp_Term
    AntHarness.bootStorage.wp_Entries (NewRawNode.wp_proofRestartAtApi wp_NewRawNode)
    AntHarness.nodeLogger.wp_Infof AntHarness.quietLogger.wp_Debugf AntHarness.quietLogger.wp_Warningf
    AntHarness.quietLogger.wp_Errorf wp_drain wp_alone AntHarness.view_update raftState_open_rn
    raftState_durLog_holds rnTermLB_rb rnBudget_persistent rnTermLB_persistent
  exact AntHarness.Cluster.run.wp_proofB2 _root_.Perennial.time.wp_NewTicker
    _root_.Perennial.time.Ticker.wp_Stop _root_.Perennial.sync.WaitGroup.wp_Done
    _root_.Perennial.sync.Mutex.wp_Lock _root_.Perennial.sync.Mutex.wp_Unlock h_start wp_tick wp_handle
    AntHarness.view_update rawNode_vacate_holds raftState_open_rn rnTermLB_le

end dry

section closed

attribute [local instance] trivialExts trivialExtsSemantics trivialExtsInterp trivialExts_hasExt

variable [go_gctx : GoGlobalContext]

/-- **The B2 top-level statement, from `RunCluster.specB2`** (the dry run of the switch): the DRAFT
`raft_antithesis_robust_durable.spec`, from `antithesis_adequate_of` and `Link.lean`'s `wp_MainB2`
(at `memStorageModel`, as B1's), with `RunCluster.specB2` (at every `GF`, storage model, semantics
and package assumptions: what `RunCluster.wp_proofB2` will give) its one hypothesis. -/
theorem raft_antithesis_robust_durable_of
    (h_RunCluster : ∀ {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
      [go.Semantics] [github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions],
      AntHarness.RunCluster.specB2 (GF := GF) (hG := hG)) :
    raft_antithesis_robust_durable.spec := by
  intro lctx sem package_sem hLog σ g
  have wp_Main : antMainSpec := by
    intro hG _ _
    letI : MemStorReg antGF := ⟨default⟩
    letI : StorageModel antGF := memStorageModel
    intro _
    exact AntHarness.wp_MainB2 (GF := antGF) (hG := hG) h_RunCluster
  exact
    Robustness.Robust.of_single_below fun hf n κs t2 σ2 hn Hsteps =>
      (antithesis_adequate_of wp_Main σ g hf.1 hf.2.1 hf.2.2 n hn κs t2 σ2 Hsteps).2

end closed

#print axioms AntHarness.Cluster.run_dryB2
#print axioms raft_antithesis_robust_durable_of

end EtcdGrove
end Perennial

end
