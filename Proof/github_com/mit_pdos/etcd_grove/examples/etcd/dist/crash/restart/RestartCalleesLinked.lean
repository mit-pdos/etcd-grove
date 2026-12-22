/- I-R/I-W/I-B. Link the non-store calls of the restart walk. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.BootRestartWalk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 640000
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.etcd.server.v3.etcdserver.cindex _root_.Perennial.go_etcd_io.etcd.server.v3.storage
open _root_.Perennial.go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-W. The opened WAL rules out the storage constructor's call to bootstrapNewWAL. -/
theorem bootstrapStorage.wp_proofWalkRLinked : walkR.storage (GF := GF) (hG := hG) := by
  intro cfg bkl wl c hw
  wp_start
  wp_auto
  try rw [decide_eq_false hw]
  try wp_auto
  iapply HΦ
  iframe

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [MemStorReg GF]

/-- I-F/I-R/I-CU. The post-open member probe is supplied by the running store.
The WAL is open at both the cluster call and the storage call. -/
theorem walkR.callees_linked [HasExt reflectExt] : walkR.callees (GF := GF) (hG := hG) := by
  refine ⟨?_, bootstrapCluster.wp_proofRun, bootstrapStorage.wp_proofWalkRLinked, bootstrappedCluster.wp_Finalize,
    wp_buildConfStateFromV3store, raftpb.SnapshotMetadata.wp_GetIndexCC, raftpb.SnapshotMetadata.wp_GetTermCC,
    raftpb.ConfState.wp_String, wp_bootstrapRaft, wp_bootClusterRowsR, bootstrappedBackend.wp_Close,
    config.ServerConfig.wp_MemberDir, config.ServerConfig.wp_WALDir, config.ServerConfig.wp_PeerDialTimeout,
    rafthttp.wp_NewRoundTripper, go_humanize.wp_Bytes, zap.Logger.wp_Warn, zap.Logger.wp_Info,
    zap.wp_Uint, zap.wp_Uint64, zap.wp_String, zap.wp_Int', zap.wp_Error, fmt.wp_ErrorfWrap,
    types.ID.wp_String_ptr, raftpb.HardState.wp_GetCommit, raftpb.HardState.wp_GetTerm, consistentIndex.wp_SetRaftTerm,
    ⟨schema.wp_NewMembershipBackend, backend.backend.wp_ReadTx, backend.readTx.wp_RLock, backend.readTx.wp_RUnlock,
      backend.readTx.wp_UnsafeForEach, schema.wp_UnsafeReadMembers, schema.wp_mustParseMemberIDFromBytes,
      schema.bucket.wp_ID, schema.bucket.wp_Name, schema.bucket.wp_IsSafeRangeBucket⟩⟩
  intro cfg Q hProbe
  exact bootstrapClusterWithWAL.wp_proofRun cfg Q config.ServerConfig.wp_MemberDir hProbe fmt.wp_Errorf
    config.ServerConfig.wp_ShouldDiscover config.ServerConfig.wp_WALDir zap.wp_String zap.Logger.wp_Warn
    membership.wp_WithMaxLearners membership.wp_NewCluster membership.RaftCluster.wp_MembersOwned
    membership.wp_ValidateMaxLearnerConfig membership.RaftCluster.wp_SetID

end Perennial.EtcdGrove.etcd_dist.Skel
