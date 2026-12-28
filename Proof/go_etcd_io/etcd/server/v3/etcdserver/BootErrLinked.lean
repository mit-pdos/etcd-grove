/-
**The parts of a first start's failure, linked at `errReadable`** (p2-su-err, 2026-12-24; `notes/specs-only/ledger.md`,
"NewServer's error can be read"; a linking module): each part of `bootstrap` and `NewServer` that can fail returns an error
that can be read (`Spec/errors/ErrReadable.lean`): its `Error()`, `errors.AsType`'s walk, and a log field made of it.
`transport.NewTimeoutTransport.specReadable` (proved, `transport.NewTimeoutTransport.wp_proofReadable`) is taken as a
hypothesis, at the member's peer `TLSInfo` (`transport.tlsNone`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Results
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.OpenWalLinked
public import Proof.fmt.ErrorfErr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org go_etcd_io.raft.v3

section links
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem fmt.wp_ErrorfRd : fmt.Errorf.specErr errReadable (GF := GF) (hG := hG) :=
  fmt.Errorf.wp_proofErr errReadable fmt.wp_ErrorfPlain

theorem fmt.wp_ErrorfWrapRd : fmt.ErrorfWrap.specErr errReadable errReadable (GF := GF) (hG := hG) :=
  fmt.ErrorfWrap.wp_proofErr errReadable errReadable errReadable_fmtErrorOk

/-- `schema.Validate`'s error can be read (the schema's version, `newPlan`'s and its steps'). -/
theorem schema.wp_ValidateRd : schema.Validate.specErr errReadable (GF := GF) (hG := hG) :=
  schema.Validate.wp_proofErr errReadable
    (schema.unsafeValidate.wp_proofErr errReadable schema.wp_UnsafeDetectSchemaVersion schema.wp_localBinaryVersion
      (schema.newPlan.wp_proofErr errReadable schema.wp_trimToMinor semver.Version.wp_Major semver.Version.wp_Minor
        semver.Version.wp_Equal
        (schema.schemaChangesForVersion.wp_proofErr errReadable semver.wp_New semver.Version.wp_Major
          semver.Version.wp_Minor semver.Version.wp_String fmt.wp_ErrorfRd)
        schema.wp_newMigrationStep semver.Version.wp_String zap.wp_String zap.Logger.wp_Error fmt.wp_ErrorfRd)
      zap.Logger.wp_Warn)

theorem membership.wp_ValidateMaxLearnerConfigRd :
    membership.ValidateMaxLearnerConfig.specErr errReadable (GF := GF) (hG := hG) :=
  membership.ValidateMaxLearnerConfig.wp_proofErr errReadable

/-- `bootstrapCluster`'s error at a first start can be read (`VerifyBootstrap`'s checks, a member already
bootstrapped). -/
theorem wp_bootstrapClusterFreshRd : bootstrapCluster.specFreshErr errReadable (GF := GF) (hG := hG) :=
  bootstrapCluster.wp_proofFreshErr errReadable
    (bootstrapNewClusterNoWAL.wp_proofErr errReadable
      (config.ServerConfig.VerifyBootstrap.wp_proofErr errReadable
        (config.ServerConfig.hasLocalMember.wp_proofErr errReadable fmt.wp_ErrorfRd)
        (config.ServerConfig.advertiseMatchesCluster.wp_proofErr errReadable types.URLs.wp_StringSliceP
          types.URLs.wp_Sort _root_.Perennial.sort.wp_Strings context.wp_TODO context.wp_WithTimeoutTodo
          netutil.wp_URLStringsEqual)
        config.wp_CheckDuplicateURL types.URLsMap.wp_String config.ServerConfig.wp_ShouldDiscover fmt.wp_ErrorfRd)
      membership.wp_WithMaxLearners membership.wp_NewClusterFromURLsMap membership.RaftCluster.wp_MemberByName
      config.ServerConfig.wp_BootstrapTimeoutEffective wp_isMemberBootstrapped config.ServerConfig.wp_ShouldDiscover
      types.ID.wp_String fmt.wp_ErrorfRd)

/-- `rafthttp.NewRoundTripper`'s error can be read, at the member's peer `TLSInfo` (`transport.tlsNone`). -/
theorem rafthttp.wp_NewRoundTripperRd
    (hNTT : transport.NewTimeoutTransport.specReadable (GF := GF) (hG := hG)) :
    rafthttp.NewRoundTripper.specErrT transport.tlsNone errReadable (GF := GF) (hG := hG) :=
  rafthttp.NewRoundTripper.wp_proofErrT transport.tlsNone errReadable (fun info dt rd wr h _ => hNTT info dt rd wr h)

/-- `rafthttp.Transport.Start`'s error can be read, at the member's peer `TLSInfo` (`transport.tlsNone`). -/
theorem rafthttp.Transport.wp_StartRd
    (hNTT : transport.NewTimeoutTransport.specReadable (GF := GF) (hG := hG)) :
    rafthttp.Transport.Start.specErrT transport.tlsNone errReadable (GF := GF) (hG := hG) :=
  rafthttp.Transport.Start.wp_proofErrT errReadable transport.tlsNone
    (rafthttp.newStreamRoundTripper.wp_proofErrT transport.tlsNone errReadable (fun info dt rd wr h _ => hNTT info dt rd wr h))
    (rafthttp.wp_NewRoundTripperRd hNTT) probing.wp_NewProber rate.wp_Every rafthttp.snapshotReceives.wp_stop rafthttp.Transport.wp_Send
    rafthttp.peer.wp_stop rafthttp.remote.wp_stop rafthttp.Transport.wp_SendSnapshot rafthttp.Transport.wp_ActiveSince
    rafthttp.Transport.wp_ActivePeers

/-- `wal.ValidSnapshotEntries`' error at the server's marshaller can be read. -/
theorem srvWalVSE_linkedRd :
    ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.specErr errReadable (GF := GF) (hG := hG) walSrvMr := by
  intros
  exact walfs.wal.wp_ValidSnapshotEntriesRd walSrvMr walSrvP walSrvU walRaftHsO walSrvU_ok walSrvU_snapCoh
    wal_decEnvSupply (srvHsOwn_linked (GF := GF) (hG := hG))

/-- `srv_auth_tp_onH` with the token provider's error readable. -/
theorem srv_auth_tp_onHRd [HasExt (sha256Ext sha256NoFilter)] : authSrvTPBuiltHErr errReadable (GF := GF) (hG := hG) :=
  authSrvTPAtH_onErr errReadable auth.wp_NewTokenProviderAt zap.Logger.wp_Debug zap.String.wp_proof
    auth.tokenSimple.wp_genTokenPrefix
    zap.Logger.wp_Warn zap.Int'.wp_proof auth.authStore.wp_Revision auth.authStore.wp_commitRevision
    auth.authStore.wp_setupMetricsReporter auth.authStore.wp_refreshRangePermCache
    auth.authStore.wp_AuthInfoFromCtx auth_admin_permitted_lbO
    auth.authStore.wp_AuthInfoFromTLS auth.authStore.wp_IsPutPermitted auth.authStore.wp_IsRangePermitted
    auth.authStore.wp_IsDeleteRangePermitted auth.authStore.wp_IsAdminPermitted
    auth.authStore.wp_IsAuthEnabled auth_put_permitted_latest auth_range_permitted_latest
    auth_delete_range_permitted_latest auth_admin_permitted_latest auth_range_permitted_lb
    auth_range_permitted_lbR auth_enabled_lb auth_revision_lb auth_admin_permitted_lb auth_put_permitted_lb
    (auth.authStore.AuthEnable.wp_tieB auth.authStore.wp_refreshRangePermCache
      auth.authStore.wp_setRevision auth.wp_hasRootRole zap.Logger.wp_Info)
    (auth.authStore.UserAdd.wp_tieSureB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache auth.authStore.wp_selectPassword zap.wp_String
      zap.Logger.wp_Info)
    (auth.authStore.RoleAdd.wp_tieB auth.authStore.wp_commitRevision zap.wp_String
      zap.Logger.wp_Info)
    (auth.authStore.UserGrantRole.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache zap.wp_String zap.wp_Strings zap.Logger.wp_Warn
      zap.Logger.wp_Info)
    (auth.authStore.RoleGrantPermission.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache auth.wp_isValidPermissionRange zap.wp_String
      zap.wp_ByteString zap.Logger.wp_Info)
    (auth.authStore.Authenticate.wp_tieB auth.authStore.wp_IsAuthEnabled auth.authStore.wp_Revision
      auth.wp_redactToken zap.wp_String zap.Logger.wp_Check zapcore.CheckedEntry.wp_Write)
    (auth.authStore.AuthDisable.wp_tieB auth.authStore.wp_commitRevision zap.Logger.wp_Info)
    (auth.authStore.UserDelete.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache zap.wp_String zap.wp_Strings zap.Logger.wp_Error
      zap.Logger.wp_Info)
    (auth.authStore.UserChangePassword.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache auth.authStore.wp_selectPassword zap.wp_String
      zap.wp_Strings zap.Logger.wp_Info)
    (auth.authStore.UserRevokeRole.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache zap.wp_String zap.wp_Strings zap.Logger.wp_Error
      zap.Logger.wp_Info)
    (auth.authStore.RoleDelete.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache zap.wp_String zap.Logger.wp_Error zap.Logger.wp_Info)
    (auth.authStore.RoleRevokePermission.wp_tieB auth.authStore.wp_commitRevision
      auth.authStore.wp_refreshRangePermCache zap.wp_String zap.Logger.wp_Info)
    apply_auth_query_laws
    auth.authStore.wp_CheckPassword auth.authStore.wp_GenTokenPrefix
    schema.authBatchTx.wp_Lock schema.authBatchTx.wp_Unlock schema.authBatchTx.wp_UnsafePutUser
    schema.authBatchTx.wp_UnsafeDeleteUser schema.authBatchTx.wp_UnsafePutRole
    schema.authBatchTx.wp_UnsafeDeleteRole schema.authBatchTx.wp_UnsafeSaveAuthEnabled
    schema.authBatchTx.wp_UnsafeSaveAuthRevision schema.authBatchTx.wp_UnsafeGetUser
    schema.authBatchTx.wp_UnsafeGetRole schema.authBatchTx.wp_UnsafeReadAuthEnabled
    schema.authBatchTx.wp_UnsafeReadAuthRevision schema.authBatchTx.wp_UnsafeGetAllUsers
    schema.authBackend.wp_BatchTx schema.authBackend.wp_ForceCommit schema.authBackend.wp_GetUser
    schema.authBackend.wp_GetRole schema.authBackend.wp_GetAllUsers schema.authBackend.wp_GetAllRoles
    backend.backend.wp_BatchTx backend.backend.wp_ForceCommit backend.backend.wp_ReadTx
    backend.readTx.wp_RLock backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
    backend.readTx.wp_UnsafeForEach backend.batchTxBuffered.wp_LockInsideApply
    backend.batchTxBuffered.wp_Unlock backend.batchTxBuffered.wp_Commit backend.batchTxBuffered.wp_UnsafePut
    backend.batchTxBuffered.wp_UnsafeDelete backend.batchTxBuffered.wp_UnsafeRange
    backend.batchTxBuffered.wp_UnsafeForEach schema.bucket.wp_ID schema.bucket.wp_Name
    schema.bucket.wp_IsSafeRangeBucket schema.authBackend.wp_ReadTx schema.authReadTx.wp_RLock
    schema.authReadTx.wp_RUnlock schema.authReadTx.wp_UnsafeGetUser schema.authReadTx.wp_UnsafeGetRole
    schema.authReadTx.wp_UnsafeReadAuthEnabled schema.authReadTx.wp_UnsafeReadAuthRevision
    schema.authReadTx.wp_UnsafeGetAllUsers schema.authBackend.wp_CreateAuthBuckets
    backend.batchTxBuffered.wp_LockOutsideApply backend.batchTxBuffered.wp_UnsafeCreateBucket

end links

end EtcdGrove
end Perennial
