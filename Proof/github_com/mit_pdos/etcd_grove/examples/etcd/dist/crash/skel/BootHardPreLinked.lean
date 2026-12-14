/- Lean-first (no Rocq counterpart).
W02, I-B, I-F. **The torn first `Save`'s `bootstrapBackend(cfg, true)` at the member, without the open certificate**
(codex-1 #92 7700686168, 7700710647): `fresh_backend_hardPre` links `bootstrapBackend.wp_proofHardPre` (Case 1, a
pre-image backend, over the guarded backend specs), and `fresh_bhPre` is the member's `walU.backendHard.spec` from
`walU_backendHard_FDBP` (Case 1 over it, Case 2 over `fresh_backend_hard` as before). Neither uses `D.openCertU`.
Linking tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealWalkLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshBackendSelLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 320000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk
section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
open go_etcd_io.etcd.server.v3.etcdserver.cindex _root_.Perennial.go_etcd_io.etcd.server.v3.storage
open _root_.Perennial.go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org

/-- I-B, I-F. Link `bootstrapBackend.wp_proofHardPre` (Case 1 of W02 `bh`, `bkPreImageU D0`). -/
theorem fresh_backend_hardPre (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (cfg : config.ServerConfig) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ∀ (WPre WPost : IProp etcdDistGF),
      ({{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
            zapLoggerOk cfg.Logger' ∗ WPre }}
          (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #cfg.Logger'))
            (Val #cfg.DedicatedWALDir'))
        {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
            WPost ∗ (⌜err ≠ GoInterface.nil⌝ ∨
              ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
                ⌜snaps ≠ [] ∧ walNewestPair snaps = some (W64 0, W64 0)⌝) }}) →
      bootstrapBackend.specHardPre cfg WPre WPost := by
  obtain ⟨L1, rfl⟩ : ∃ L1, L = atCtx L1 := ⟨L, by cases L; subst hL; rfl⟩
  letI : GooseLocalGS etcdDistGF := atCtx L1
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L1⟩
  intro WPre WPost hVSE hT hR
  exact bootstrapBackend.wp_proofHardPre cfg WPre WPost config.ServerConfig.wp_BackendPath wp_NewConsistentIndex
    storage.wp_NewBackendHooksG storage.wp_OpenBackendInG consistentIndex.wp_SetBackend backend.backend.wp_BatchTxG
    schema.wp_CreateMetaBucketG consistentIndex.wp_ConsistentIndex zap.Logger.wp_Info zap.wp_Uint64
    storage.BackendHooks.wp_OnPreCommitUnsafeG consistentIndex.wp_UnsafeSave
    schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
    backend.backend.wp_ReadTxG backend.readTx.wp_RLockG backend.readTx.wp_RUnlockG backend.readTx.wp_UnsafeRangeG
    config.ServerConfig.wp_WALDir hVSE wp_newestSnapshotEntry
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.wp_proof
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.wp_proof
    proto.CloneWalCs.wp_proof_linked raftpb.SnapshotMetadata.wp_GetIndexCC
    proto.SizeSnapshot.wp_proof_linked raftpb.ConfState.wp_String zap.wp_Int'
    storage.wp_RecoverSnapshotBackend backend.backend.wp_Size backend.backend.wp_SizeInUseG
    go_humanize.wp_Bytes zap.wp_Int64 zap.wp_String schema.wp_Validate zap.Logger.wp_Error zap.wp_Error
    backend.backend.wp_CloseG wp_syncBackendDir

variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (a : Inputs)

/-- I-F, I-B. **The member's `bh` without the open certificate**: `walU_backendHard_FDBP` at the actual `FDB` with any
certificate `OC` (the selected walk passes `FDBSel`'s, `openCertBSelG`), Case 1 over `fresh_backend_hardPre`, Case 2
over `fresh_backend_hard` (as `bornOps_at_FDB`'s `bh`). -/
theorem fresh_bhPre [π : NetProtoGS] (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx) (OC : GName → IProp etcdDistGF) :
    ∀ cfg, (member c d bl i a).cfgOk cfg →
      walU.backendHard.spec (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FW L)
        { (member c d bl i a).FD L with openCertU := OC } cfg := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  exact fun cfg hc => walU_backendHard_FDBP (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i) (image c d bl)
    sameImage (⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ : BackendPU etcdDistGF) L hL cfg
    hc.1.symm hc.2 rfl (by change 2^48 - 1 + 7 + bootWB ≤ backend.wbInit; decide)
    srvWalVSE_linked (WalU.walHardU_vse_torn_law_holds srvWalVSE_linked _) (fresh_exist_half L)
    (fun WPre WPost hVSE => fresh_backend_hardPre L hL cfg WPre WPost hVSE)
    (fun WPre WPost hVSE => fresh_backend_hard L hL cfg WPre WPost hVSE) (seamLbStar c d i L) OC

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
