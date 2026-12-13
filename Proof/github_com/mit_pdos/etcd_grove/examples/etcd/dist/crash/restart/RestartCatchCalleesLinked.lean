/- I-CU, I-W. Link C12's read-only calls and logging at the restart member. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.CatchUpC12
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.go_etcd_io.raft.v3.raftpb.HardState__GetVote
public import Proof.go_etcd_io.raft.v3.raftpb.Entry__GetIndex
public import Proof.go_etcd_io.raft.v3.raftpb.Entry__GetTerm

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-CU. The implementation at W68's borrowed backend rows returns the concrete
catch-up relation and the index bounds consumed by the WAL owner. -/
theorem walCatchUpCUG_linked (R : ImgR GF) (W : RestartWI GF) (C : CatchUpWI GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft)
    (hL : CatchUpLaws R W C WOc γ.cl cfg) :
    ∀ BR MR, Robust.mrReadTx.law BR MR → Robust.bcsBuild.law BR →
      walCatchUpCU.spec R W WOc BR catchUpRelR MR (fun w i => catchUpCommitGe w (uint.nat i) ∧ γ.cl.bootLen ≤ (walLastRead w).commit) cfg γ := by
  intro BR MR hRT hBC
  exact walCatchUpCUG_holds R W C WOc BR MR cfg γ hL hRT hBC schema.wp_ReadConsistentIndex
    schema.wp_ReadConsistentIndexRaftTerm raftpb.HardState.wp_GetCommit raftpb.HardState.wp_GetTerm
    raftpb.HardState.GetVote.wp_proof raftpb.Snapshot.wp_GetMetadataCC raftpb.SnapshotMetadata.wp_GetIndexCC
    raftpb.Entry.GetIndex.wp_proof raftpb.Entry.GetTerm.wp_proof zap.wp_Uint64 zap.wp_Int' zap.wp_Bool zap.Logger.wp_Info

end Perennial.EtcdGrove.etcd_dist.Skel
