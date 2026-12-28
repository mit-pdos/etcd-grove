/- Lean-first (no Rocq counterpart).
I-B, I-F, I-L. **Linked selected-owner fresh `bootstrapBackend(cfg, false)`** (`wp_bootstrapBackendFirstSel`):
links `bootstrapBackend.wp_proofFirstExistSel` against `Link.lean`, `storage.wp_OpenBackendIn`,
`consistentIndex.SetBackend.wp_proofNC`, and `bootstrapBackend.metaSnap_rdTrue` at
`E_swap = ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN` and `rd = true`, and plugs it into `dataU.bootstrapBackend_holdsB_Sel`.
Linking tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootstrapBackendFirstSel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornHandoverSel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFDB
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHooks
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.NewServerFreshBuilt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.FreezeLink
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPrFinalize
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedCluster__Finalize
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedBackend__Close
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetBackendNC
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornRestartBackend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.W06VseLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartSnapshotLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealWalkLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootstrapBackendVse
public import Proof.go_etcd_io.etcd.server.v3.storage.newBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.RecoverSnapshotBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

/-! ### Linked guarded fresh open through `Finalize` (`threshold := 2`) -/

section linkedGuardedFirstSel
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [HasExt reflectExt] [HasExt idIssueExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem backend.backend.wp_BatchTxG :
    backend.backend.BatchTx.specG (GF := GF) (hG := hG) :=
  backend.backend.BatchTx.wp_proofG

theorem backend.backend.wp_ReadTxG :
    backend.backend.ReadTx.specG (GF := GF) (hG := hG) :=
  backend.backend.ReadTx.wp_proofG

theorem backend.backend.wp_SizeInUseG :
    backend.backend.SizeInUse.specG (GF := GF) (hG := hG) :=
  backend.backend.SizeInUse.wp_proofG

theorem backend.readTx.wp_RLockG :
    backend.readTx.RLock.specG (GF := GF) (hG := hG) :=
  backend.readTx.RLock.wp_proofG

theorem backend.readTx.wp_RUnlockG :
    backend.readTx.RUnlock.specG (GF := GF) (hG := hG) :=
  backend.readTx.RUnlock.wp_proofG

theorem backend.readTx.wp_UnsafeRangeG :
    backend.readTx.UnsafeRange.specG (GF := GF) (hG := hG) :=
  backend.readTx.UnsafeRange.wp_proofG backend.baseReadTx.wp_UnsafeRange

theorem backend.readTx.wp_UnsafeRangeBLG :
    backend.readTx.UnsafeRange.specBLG (GF := GF) (hG := hG) :=
  backend.readTx.UnsafeRange.wp_proofBLG backend.baseReadTx.wp_UnsafeRange

theorem backend.batchTx.wp_safePendingG :
    backend.batchTx.safePending.specG (GF := GF) (hG := hG) :=
  backend.batchTx.safePending.wp_proofG

theorem backend.batchTx.wp_lockG :
    backend.batchTx.lock.specG (GF := GF) (hG := hG) :=
  backend.batchTx.lock.wp_proofG

theorem backend.batchTx.wp_LockOutsideApplyG :
    backend.batchTx.LockOutsideApply.specG (GF := GF) (hG := hG) :=
  backend.batchTx.LockOutsideApply.wp_proofG backend.wp_ValidateCalledOutSideApply backend.batchTx.wp_lockG

theorem backend.batchTxBuffered.wp_LockOutsideApplyG :
    backend.batchTxBuffered.LockOutsideApply.specG (GF := GF) (hG := hG) :=
  backend.batchTxBuffered.LockOutsideApply.wp_proofG backend.batchTx.wp_LockOutsideApplyG

theorem backend.batchTx.wp_UnsafeCreateBucketG :
    backend.batchTx.UnsafeCreateBucket.specG (GF := GF) (hG := hG) :=
  backend.batchTx.UnsafeCreateBucket.wp_proofG bbolt.Tx.wp_CreateBucketIfNotExists
    backend.zap.wp_Stringer backend.zap.wp_Error backend.zap.Logger.wp_Fatal

theorem backend.batchTxBuffered.wp_UnsafeCreateBucketG :
    backend.batchTxBuffered.UnsafeCreateBucket.specG (GF := GF) (hG := hG) :=
  backend.batchTxBuffered.UnsafeCreateBucket.wp_proofG backend.batchTx.wp_UnsafeCreateBucketG

theorem backend.batchTx.wp_UnlockG :
    backend.batchTx.Unlock.specG (GF := GF) (hG := hG) :=
  backend.batchTx.Unlock.wp_proofG

theorem backend.batchTx.wp_commitG [HasExt reflectExt] :
    backend.batchTx.commit.specG (GF := GF) (hG := hG) :=
  backend.batchTx.commit.wp_proofG bbolt.Tx.wp_Commit bbolt.Tx.wp_Stats
    _root_.Perennial.time.Duration.wp_Seconds backend.zap.wp_Error backend.zap.Logger.wp_Fatal backend.backend.wp_begin

theorem backend.batchTxBuffered.wp_unsafeCommitG [HasExt reflectExt] :
    backend.batchTxBuffered.unsafeCommit.specG (GF := GF) (hG := hG) :=
  backend.batchTxBuffered.unsafeCommit.wp_proofG bbolt.Tx.wp_Rollback backend.readTx.wp_reset
    backend.batchTx.wp_commitG backend.backend.wp_begin

theorem backend.batchTxBuffered.wp_commitG [HasExt reflectExt] :
    backend.batchTxBuffered.commit.specG (GF := GF) (hG := hG) :=
  backend.batchTxBuffered.commit.wp_proofG backend.readTx.wp_Lock backend.batchTxBuffered.wp_unsafeCommitG
    backend.readTx.wp_Unlock

theorem backend.batchTxBuffered.wp_UnlockG [HasExt reflectExt] :
    backend.batchTxBuffered.Unlock.specG (GF := GF) (hG := hG) :=
  backend.batchTxBuffered.Unlock.wp_proofG backend.readTx.wp_Lock backend.txWriteBuffer.wp_writeback
    backend.readTx.wp_Unlock backend.batchTxBuffered.wp_commitG backend.batchTx.wp_UnlockG

theorem backend.batchTxBuffered.wp_CommitAndStopG [HasExt reflectExt] :
    backend.batchTxBuffered.CommitAndStop.specG (GF := GF) (hG := hG) :=
  backend.batchTxBuffered.CommitAndStop.wp_proofG backend.batchTx.wp_lockG backend.batchTxBuffered.wp_commitG
    backend.batchTx.wp_UnlockG

theorem backend.backend.wp_runG [HasExt reflectExt] :
    backend.backend.run.specG (GF := GF) (hG := hG) :=
  backend.backend.run.wp_proofG backend.batchTx.wp_safePendingG backend.batchTx.wp_lockG
    backend.batchTxBuffered.wp_commitG backend.batchTx.wp_UnlockG backend.batchTxBuffered.wp_CommitAndStopG

theorem backend.backend.wp_CloseG :
    backend.backend.Close.specG (GF := GF) (hG := hG) :=
  backend.backend.Close.wp_proofG bbolt.DB.wp_Close

theorem backend.wp_newBackendInG [HasExt reflectExt] :
    backend.newBackend.specInG (GF := GF) (hG := hG) :=
  backend.newBackend.wp_proofInG backend.wp_newBoltLoggerZap backend.BackendConfig.wp_mmapSize
    backend.zap.wp_NewNop backend.zap.wp_String backend.zap.wp_Error backend.zap.Logger.wp_Panic
    backend.wp_newBatchTxBuffered backend.backend.wp_runG bbolt.wp_Open

theorem backend.wp_NewInG [HasExt reflectExt] :
    backend.New.specInG (GF := GF) (hG := hG) :=
  backend.New.wp_proofInG backend.wp_newBackendInG

theorem storage.wp_newBackendInG [HasExt reflectExt] :
    storage.newBackend.specInG (GF := GF) (hG := hG) :=
  storage.newBackend.wp_proofInG backend.wp_DefaultBackendConfig config.ServerConfig.wp_BackendPath
    zap.Logger.wp_Info zap.wp_Int' zap.wp_Duration backend.wp_NewInG

theorem storage.wp_OpenBackendInG [HasExt reflectExt] :
    storage.OpenBackend.specInG (GF := GF) (hG := hG) :=
  storage.OpenBackend.wp_proofInG config.ServerConfig.wp_BackendPath _root_.Perennial.time.wp_Now
    _root_.Perennial.time.wp_Since _root_.Perennial.time.wp_After zap.wp_String zap.wp_Duration
    zap.Logger.wp_Info storage.wp_newBackendInG

theorem schema.wp_CreateMetaBucketG [HasExt reflectExt] :
    schema.CreateMetaBucket.specG (GF := GF) (hG := hG) :=
  schema.CreateMetaBucket.wp_proofG backend.batchTxBuffered.wp_LockOutsideApplyG
    backend.batchTxBuffered.wp_UnsafeCreateBucketG backend.batchTxBuffered.wp_UnlockG
    schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket

theorem bootstrappedBackend.wp_CloseG :
    bootstrappedBackend.Close.specG (GF := GF) (hG := hG) :=
  bootstrappedBackend.Close.wp_proofG backend.backend.wp_CloseG

end linkedGuardedFirstSel

end EtcdGrove
end Perennial
