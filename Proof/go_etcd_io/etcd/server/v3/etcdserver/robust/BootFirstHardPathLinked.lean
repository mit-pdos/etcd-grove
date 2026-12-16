/- Lean-first (no Rocq counterpart).

**`BootFirstHardPath.lean`'s `haveWAL` laws at a hard-stopped first-start WAL, linked** (F12 (D1e), 2026-12-10; a
linking module, CLAUDE.md "Import tiers"): `bootFirstG.haveWAL_hard`'s three callee specs from the server `Link`'s
results, so that the lemma takes no callee spec:

* `bootstrapBackend.specRestartAt true walFilesRH (fun _ => True) (fun _ => False)`
  (`bootstrapBackend.wp_restartAtH_linked`): `bootstrapBackend.wp_proofRestartAt` at the form `walFilesRH`, its
  `recoverSnapshot` callee `recoverSnapshot.wp_proofAtM` at the same form (`recoverSnapshot.wp_hardLinked`), over
  `wal.ValidSnapshotEntries.specFilesAt_H` of the WAL `Link`'s `ValidSnapshotEntries` (`srvWalVSE_linked`); the other
  callees as the `Link`'s `wp_bootstrapBackendRestartT` passes them;
* `bootstrapWalDirWriteable.spec` (`wp_bootstrapWalDirWriteable`) and `openWALFromSnapshot.spec`
  (`wp_openWALFromSnapshot`).

The two hypotheses left are the server `Link`'s pending ones these callees take (`links_pending`):
`raftpb.ConfState.String.spec` (`recoverSnapshot`'s log line) and `bootstrapBackendMetaSnap.spec`
(`bootstrapBackend`'s `metaSnap` law), as every linked `bootstrapBackend` result there takes them.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.BootFirstHardPath
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
  [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`recoverSnapshot` on hard-stopped files, linked** (`recoverSnapshot.wp_proofAtM` at `nt = true` and the form
`walFilesRH`, over `wal.ValidSnapshotEntries.specFilesAt_H`). -/
theorem recoverSnapshot.wp_hardLinked [HasExt reflectExt]
    (h_ConfState__String : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    recoverSnapshot.specAtM (GF := GF) (hG := hG) true (fun _ => walFilesRH) walFilesTorn (fun _ => iprop(True))
      (fun _ => iprop(False)) :=
  recoverSnapshot.wp_proofAtM true (fun _ => walFilesRH) walFilesTorn (fun _ => iprop(True)) (fun _ => iprop(False))
    config.ServerConfig.wp_WALDir (wal.ValidSnapshotEntries.specFilesAt_H srvWalVSE_linked) wp_newestSnapshotEntry
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.wp_proof
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.wp_proof proto.CloneWalCs.wp_proof_linked
    raftpb.SnapshotMetadata.wp_GetIndexCC proto.SizeSnapshot.wp_proof_linked h_ConfState__String zap.wp_Uint64
    zap.wp_Int' zap.wp_String zap.Logger.wp_Info storage.wp_RecoverSnapshotBackend consistentIndex.wp_SetBackend
    consistentIndex.wp_ConsistentIndex

/-- **`bootstrapBackend(cfg, true)` on hard-stopped files, linked** (`bootstrapBackend.wp_proofRestartAt` at
`nt = true` and the form `walFilesRH`; the callees as `wp_bootstrapBackendRestartT`'s, `recoverSnapshot` at the
form). -/
theorem bootstrapBackend.wp_restartAtH_linked [HasExt reflectExt]
    (h_ConfState__String : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (h_etcdserver_bootstrapBackendMetaSnap : bootstrapBackendMetaSnap.spec (GF := GF) (hG := hG))
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    bootstrapBackend.specRestartAt (GF := GF) (hG := hG) true walFilesRH (fun _ => iprop(True))
      (fun _ => iprop(False)) :=
  bootstrapBackend.wp_proofRestartAt true walFilesRH (fun _ => iprop(True)) (fun _ => iprop(False)) false
    config.ServerConfig.wp_BackendPath wp_bootstrapBackendExistFree wp_NewConsistentIndex storage.wp_NewBackendHooks
    storage.wp_OpenBackend consistentIndex.wp_SetBackend backend.backend.wp_BatchTx schema.wp_CreateMetaBucket
    consistentIndex.wp_ConsistentIndex zap.Logger.wp_Info zap.wp_Uint64 storage.BackendHooks.wp_OnPreCommitUnsafe
    consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange
    schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
    mvcc.api.mvccApi_mvccW_alloc_law_holds
    (bootstrapBackend.metaSnap.lawAt_of_law h_etcdserver_bootstrapBackendMetaSnap false) wp_bootstrapBackendMetaRT0 wp_bootstrapBackendExistHolds
    (recoverSnapshot.wp_hardLinked h_ConfState__String) backend.backend.wp_Size backend.backend.wp_SizeInUse
    go_humanize.wp_Bytes zap.wp_Int64 zap.wp_String schema.wp_Validate zap.Logger.wp_Error zap.wp_Error
    backend.backend.wp_Close wp_syncBackendDir

variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The three `haveWAL` laws of `bootFirstG` at a hard-stopped WAL, linked** (`bootFirstG.haveWAL_hard` at
`bootstrapBackend.wp_restartAtH_linked`, `wp_bootstrapWalDirWriteable`, `wp_openWALFromSnapshot`). -/
theorem bootFirstG.haveWAL_hard_linked [HasExt reflectExt] [inj : go.BasicIntoValInj]
    (h_ConfState__String : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (h_etcdserver_bootstrapBackendMetaSnap : bootstrapBackendMetaSnap.spec (GF := GF) (hG := hG))
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster) (a : WalA GF) (id cid : w64)
    (σ : StorContents) (Hs : WalHist) (qp : Qp) (D : backend.Data) (m0 : MetaCI) (Ds : backend.Data) (ms : MetaCI)
    (R' : IProp GF) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (h1 : cfg.DataDir'.length < 2 ^ 60) (h2 : bootCfgOk cfg) (h3 : N + 7 + bootWB ≤ backend.wbInit)
    (h4 : storage.dbOpensOk)
    (hU : cfg.UnsafeNoFsync' = false) (hD : a.dir = cfg.DedicatedWALDir') (hN : a.dir ≠ [])
    (hA : WalFs.InArea a.r a.dir go!"wal") (hC : cleanAbsPath a.r) (hP : Fs.PathFits a.dir) :
    bootFirstG.haveBackend.law (GF := GF) (hG := hG) cfg
        (bootFirstG.hardFh cfg cl a id cid σ Hs qp D m0 Ds ms R' Lk Ir) (bootFirstG.hardFh1 a id cid σ Hs qp) ∧
      bootFirstG.haveDirW.law (GF := GF) (hG := hG) cfg (bootFirstG.hardFh1 a id cid σ Hs qp)
        (bootFirstG.hardFh1 a id cid σ Hs qp) ∧
      bootFirstG.haveTorn.law (GF := GF) (hG := hG) cfg (bootFirstG.hardFh1 a id cid σ Hs qp) :=
  bootFirstG.haveWAL_hard (bootstrapBackend.wp_restartAtH_linked h_ConfState__String
      h_etcdserver_bootstrapBackendMetaSnap)
    wp_bootstrapWalDirWriteable wp_openWALFromSnapshot cfg N cl a id cid σ Hs qp D m0 Ds ms R' Lk Ir h1 h2 h3 h4
    hU hD hN hA hC hP

/-- (D1e) **`recoverSnapshot` on torn files, linked** (`recoverSnapshot.wp_proofAtM` at `nt = false` and the form
`walFilesTorn`, over `wal.ValidSnapshotEntries.specFilesAt_TT` of the server Link's pending torn law). -/
theorem recoverSnapshot.wp_tornLinked [HasExt reflectExt]
    (h_ConfState__String : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (h_tornLaw : wal.ValidSnapshotEntries.tornLaw (GF := GF) (hG := hG))
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) :
    recoverSnapshot.specAtM (GF := GF) (hG := hG) false (fun _ => walFilesTorn) walFilesTorn
      (fun dd => snapDirInvB (config.snapDirOf dd) γd img Rm) (snapSaved γd) :=
  recoverSnapshot.wp_proofAtM false (fun _ => walFilesTorn) walFilesTorn
    (fun dd => snapDirInvB (config.snapDirOf dd) γd img Rm) (snapSaved γd)
    config.ServerConfig.wp_WALDir (wal.ValidSnapshotEntries.specFilesAt_TT h_tornLaw γd img Rm)
    wp_newestSnapshotEntry
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.wp_proof
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.wp_proof proto.CloneWalCs.wp_proof_linked
    raftpb.SnapshotMetadata.wp_GetIndexCC proto.SizeSnapshot.wp_proof_linked h_ConfState__String zap.wp_Uint64
    zap.wp_Int' zap.wp_String zap.Logger.wp_Info storage.wp_RecoverSnapshotBackend consistentIndex.wp_SetBackend
    consistentIndex.wp_ConsistentIndex

/-- (D1e) **`bootstrapBackend(cfg, true)` on torn files, linked** (`bootstrapBackend.wp_proofRestartAt` at `nt = false`
and the form `walFilesTorn`). -/
theorem bootstrapBackend.wp_restartAtT_linked [HasExt reflectExt]
    (h_ConfState__String : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (h_etcdserver_bootstrapBackendMetaSnap : bootstrapBackendMetaSnap.spec (GF := GF) (hG := hG))
    (h_tornLaw : wal.ValidSnapshotEntries.tornLaw (GF := GF) (hG := hG))
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) :
    bootstrapBackend.specRestartAt (GF := GF) (hG := hG) false walFilesTorn
      (fun dd => snapDirInvB (config.snapDirOf dd) γd img Rm) (snapSaved γd) :=
  bootstrapBackend.wp_proofRestartAt false walFilesTorn (fun dd => snapDirInvB (config.snapDirOf dd) γd img Rm)
    (snapSaved γd) false
    config.ServerConfig.wp_BackendPath wp_bootstrapBackendExistFree wp_NewConsistentIndex storage.wp_NewBackendHooks
    storage.wp_OpenBackend consistentIndex.wp_SetBackend backend.backend.wp_BatchTx schema.wp_CreateMetaBucket
    consistentIndex.wp_ConsistentIndex zap.Logger.wp_Info zap.wp_Uint64 storage.BackendHooks.wp_OnPreCommitUnsafe
    consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange
    schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
    mvcc.api.mvccApi_mvccW_alloc_law_holds
    (bootstrapBackend.metaSnap.lawAt_of_law h_etcdserver_bootstrapBackendMetaSnap false) wp_bootstrapBackendMetaRT0 wp_bootstrapBackendExistHolds
    (recoverSnapshot.wp_tornLinked h_ConfState__String h_tornLaw γd img Rm) backend.backend.wp_Size
    backend.backend.wp_SizeInUse go_humanize.wp_Bytes zap.wp_Int64 zap.wp_String schema.wp_Validate
    zap.Logger.wp_Error zap.wp_Error backend.backend.wp_Close wp_syncBackendDir

/-- (D1e) **The three `haveWAL` laws of `bootFirstG` at a torn WAL, linked** (`bootFirstG.haveWAL_tornA` at
`bootstrapBackend.wp_restartAtT_linked`, `wp_bootstrapWalDirWriteable`, `wp_openWALFromSnapshot`; the server Link's
pending hypotheses `h_ConfState__String`, `h_etcdserver_bootstrapBackendMetaSnap`, `h_tornLaw`). -/
theorem bootFirstG.haveWAL_tornA_linked [HasExt reflectExt] [inj : go.BasicIntoValInj]
    (h_ConfState__String : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (h_etcdserver_bootstrapBackendMetaSnap : bootstrapBackendMetaSnap.spec (GF := GF) (hG := hG))
    (h_tornLaw : wal.ValidSnapshotEntries.tornLaw (GF := GF) (hG := hG))
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster) (a : WalA GF) (id cid : w64)
    (σ : StorContents) (Hs : WalHist) (qp : Qp) (D : backend.Data) (m0 : MetaCI) (Ds : backend.Data) (ms : MetaCI)
    (R' : IProp GF) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) (Rk : IProp GF)
    (h1 : cfg.DataDir'.length < 2 ^ 60) (h2 : bootCfgOk cfg) (h3 : N + 7 + bootWB ≤ backend.wbInit)
    (h4 : storage.dbOpensOk)
    (hDne : D ≠ ∅) (hWd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') (hso : storage.snapOpensOk)
    (hU : cfg.UnsafeNoFsync' = false) (hD : a.dir = cfg.DedicatedWALDir') (hN : a.dir ≠ [])
    (hA : WalFs.InArea a.r a.dir go!"wal") (hC : cleanAbsPath a.r) (hP : Fs.PathFits a.dir) :
    bootFirstG.haveBackend.law (GF := GF) (hG := hG) cfg
        (bootFirstG.tornFh cfg cl a id cid σ Hs qp D m0 Ds ms R' Lk Ir γd img Rm Rk)
        (bootFirstG.tornFh1 a id cid σ Hs qp) ∧
      bootFirstG.haveDirW.law (GF := GF) (hG := hG) cfg (bootFirstG.tornFh1 a id cid σ Hs qp)
        (bootFirstG.tornFh1 a id cid σ Hs qp) ∧
      bootFirstG.haveTorn.law (GF := GF) (hG := hG) cfg (bootFirstG.tornFh1 a id cid σ Hs qp) :=
  bootFirstG.haveWAL_tornA
    (bootstrapBackend.wp_restartAtT_linked h_ConfState__String h_etcdserver_bootstrapBackendMetaSnap h_tornLaw)
    wp_bootstrapWalDirWriteable wp_openWALFromSnapshot cfg N cl a id cid σ Hs qp D m0 Ds ms R' Lk Ir γd img Rm Rk
    h1 h2 h3 h4 hDne hWd hso hU hD hN hA hC hP

/-- (t0) **`recoverSnapshot` on a first start's torn files, linked** (`recoverSnapshot.wp_proofAtM` at `nt = true` and
the form `walFilesTornF`, over the `?` law `wal.ValidSnapshotEntries.tornFreshLaw`). -/
theorem recoverSnapshot.wp_torn0Linked [HasExt reflectExt]
    (h_ConfState__String : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (h_tornFreshLaw : wal.ValidSnapshotEntries.tornFreshLaw (GF := GF) (hG := hG))
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    recoverSnapshot.specAtM (GF := GF) (hG := hG) true (fun _ => walFilesTornF) walFilesTorn
      (fun _ => iprop(True)) (fun _ => iprop(False)) :=
  recoverSnapshot.wp_proofAtM true (fun _ => walFilesTornF) walFilesTorn (fun _ => iprop(True))
    (fun _ => iprop(False))
    config.ServerConfig.wp_WALDir h_tornFreshLaw wp_newestSnapshotEntry
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.wp_proof
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.wp_proof proto.CloneWalCs.wp_proof_linked
    raftpb.SnapshotMetadata.wp_GetIndexCC proto.SizeSnapshot.wp_proof_linked h_ConfState__String zap.wp_Uint64
    zap.wp_Int' zap.wp_String zap.Logger.wp_Info storage.wp_RecoverSnapshotBackend consistentIndex.wp_SetBackend
    consistentIndex.wp_ConsistentIndex

/-- (t0) **`bootstrapBackend(cfg, true)` on a first start's torn files, linked** (`bootstrapBackend.wp_proofRestartAt`
at `nt = true` and the form `walFilesTornF`). -/
theorem bootstrapBackend.wp_restartAtT0_linked [HasExt reflectExt]
    (h_ConfState__String : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (h_etcdserver_bootstrapBackendMetaSnap : bootstrapBackendMetaSnap.spec (GF := GF) (hG := hG))
    (h_tornFreshLaw : wal.ValidSnapshotEntries.tornFreshLaw (GF := GF) (hG := hG))
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    bootstrapBackend.specRestartAt (GF := GF) (hG := hG) true walFilesTornF (fun _ => iprop(True))
      (fun _ => iprop(False)) :=
  bootstrapBackend.wp_proofRestartAt true walFilesTornF (fun _ => iprop(True)) (fun _ => iprop(False)) false
    config.ServerConfig.wp_BackendPath wp_bootstrapBackendExistFree wp_NewConsistentIndex storage.wp_NewBackendHooks
    storage.wp_OpenBackend consistentIndex.wp_SetBackend backend.backend.wp_BatchTx schema.wp_CreateMetaBucket
    consistentIndex.wp_ConsistentIndex zap.Logger.wp_Info zap.wp_Uint64 storage.BackendHooks.wp_OnPreCommitUnsafe
    consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange
    schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
    mvcc.api.mvccApi_mvccW_alloc_law_holds
    (bootstrapBackend.metaSnap.lawAt_of_law h_etcdserver_bootstrapBackendMetaSnap false) wp_bootstrapBackendMetaRT0 wp_bootstrapBackendExistHolds
    (recoverSnapshot.wp_torn0Linked h_ConfState__String h_tornFreshLaw) backend.backend.wp_Size
    backend.backend.wp_SizeInUse go_humanize.wp_Bytes zap.wp_Int64 zap.wp_String schema.wp_Validate
    zap.Logger.wp_Error zap.wp_Error backend.backend.wp_Close wp_syncBackendDir

/-- (t0, F12 (D1), coordinator-E #84 7594618493) **The three `haveWAL` laws of `bootFirstG` at a first start's torn WAL,
linked** (`bootFirstG.haveWAL_tornA0` at `bootstrapBackend.wp_restartAtT0_linked`, `wp_bootstrapWalDirWriteable`,
`wp_openWALFromSnapshot`; the server Link's pending hypotheses `h_ConfState__String`,
`h_etcdserver_bootstrapBackendMetaSnap`, and the `?` law `h_tornFreshLaw`). -/
theorem bootFirstG.haveWAL_tornA0_linked [HasExt reflectExt] [inj : go.BasicIntoValInj]
    (h_ConfState__String : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (h_etcdserver_bootstrapBackendMetaSnap : bootstrapBackendMetaSnap.spec (GF := GF) (hG := hG))
    (h_tornFreshLaw : wal.ValidSnapshotEntries.tornFreshLaw (GF := GF) (hG := hG))
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster) (a : WalA GF) (id cid : w64)
    (qp : Qp) (D : backend.Data) (m0 : MetaCI) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (h1 : cfg.DataDir'.length < 2 ^ 60) (h2 : bootCfgOk cfg) (h3 : N + 7 + bootWB ≤ backend.wbInit)
    (h4 : storage.dbOpensOk)
    (hU : cfg.UnsafeNoFsync' = false) (hD : a.dir = cfg.DedicatedWALDir') (hN : a.dir ≠ [])
    (hA : WalFs.InArea a.r a.dir go!"wal") (hC : cleanAbsPath a.r) (hP : Fs.PathFits a.dir) :
    bootFirstG.haveBackend.law (GF := GF) (hG := hG) cfg
        (bootFirstG.tornFh0 cfg cl a id cid qp D m0 Lk Ir) (bootFirstG.tornFh1 a id cid walFresh [] qp) ∧
      bootFirstG.haveDirW.law (GF := GF) (hG := hG) cfg (bootFirstG.tornFh1 a id cid walFresh [] qp)
        (bootFirstG.tornFh1 a id cid walFresh [] qp) ∧
      bootFirstG.haveTorn.law (GF := GF) (hG := hG) cfg (bootFirstG.tornFh1 a id cid walFresh [] qp) :=
  bootFirstG.haveWAL_tornA0
    (bootstrapBackend.wp_restartAtT0_linked h_ConfState__String h_etcdserver_bootstrapBackendMetaSnap h_tornFreshLaw)
    wp_bootstrapWalDirWriteable wp_openWALFromSnapshot cfg N cl a id cid qp D m0 Lk Ir h1 h2 h3 h4
    hU hD hN hA hC hP

end linked

end EtcdGrove
end Perennial
