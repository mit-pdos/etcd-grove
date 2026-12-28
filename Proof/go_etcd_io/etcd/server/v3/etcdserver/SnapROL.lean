/- Lean-first (no Rocq counterpart).

**The snapshot path's persistent bundle at a given removal fact** (d4-hSC P17, #92 7608668884 route (A), with P21
7608881033): `srvSnapROL Rm`, `srvSnapRO`'s body with the snapshot directory's removal fact `Rm` in place of the
server's `snapRmM γm`. At a lent (crash-mode) first start the member's snapshot directory is the data store's
(`snapDirInvH … (srvImageM γ) (dataRmG c g)`: the image is the network's, `cl.imgC = srvImageM γ`, P21; the removal
fact the store's), which `NewServer.wp_proofLent` no longer allocates. A plain start keeps `srvSnapRO` unchanged:
`srvSnapRO_eq_L` is `rfl`, so nothing stated over `srvSnapRO` moves.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRO

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api (isMvcc mvccLeases)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`srvSnapRO` at the removal fact `Rm`** (see the file header; P17): the same rows, the snapshot directory's
invariant at `Rm`. Kept textually equal to `srvSnapRO`'s body (`srvSnapRO_eq_L` checks it by `rfl`). -/
def srvSnapROL (Rm : w64 → IProp GF) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(□ ∃ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (ss hk lgh stp : Loc) (γd : GName)
      (idm : w64) (al ast lp cl : Loc) (ps : List w64) (dir : w64 → List GoString)
      (d : mvcc.KBReal),
    ⌜E.BkTie = srvBkTie d ∧ storage.dbOpensOk ∧
      storage.openMmapOk cfg ∧
      γr.raft.raft.snapLoc idm = some γd ∧
      (∀ f, dir f ≠ [] ↔ f ∈ ps) ∧
      -- (2026-11-01, J8a-1, item 7) the environment's facts `specSnapM` takes: the snapshot files'
      -- opens, the backend's parameters, the rest buckets' resource at this backend, the receipts'
      -- bound (strict M1: the backend's compaction mode and the store's watch flag gone)
      storage.snapOpensOk ∧ mvcc.bridgeParams d.P ∧ ciKeys d.P ∧
      storage.hooksParams d.P ∧ d.P.Wf ∧ d.P.limit = storage.openLimit cfg ∧ mvcc.leaseParams d.P ∧
      -- (2026-11-02, the backend-auth-split stage) the alarm bucket in the table, which the alarm
      -- store's `Recover` takes (`bootOk`'s); (the auth-on snapshot plan's P2/P5, 2026-11-03) and
      -- the auth buckets, which the auth store's `Recover` takes (`authRecoverOk`)
      (d.P.has mvcc.alarmBI ∧
        d.P.has mvcc.authBI ∧ d.P.has mvcc.authUsersBI ∧ d.P.has mvcc.authRolesBI) ∧
      -- (prove-ps2-members, 2026-11-22) and the membership's buckets, which the cluster's `SetBackend`
      -- takes (`bootOk`'s, the user's approval of 2026-11-22)
      (d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI) ∧
      srvRestShape E d.γB cl (srvObjsOn al ast lp cl d.be (membership.memUrls (memBoot γr.raft.raft.boot))) ∧
      -- (#30, 2026-11-22) `OpenSnapshotBackend`'s receipt bound (`backend.New`'s, `2 ^ 60`); it
      -- implies the `wbInit - 6` the walk's write-token stock needs
      receiptBound GF ≤ 2 ^ 60 ∧
      -- (bkarea, 2026-11-22) the data directory shorter than `2^60` bytes, which
      -- `OpenSnapshotBackend`'s `BackendPath()` needs (`filepath.Join`'s premise): at a first start
      -- from `bootCfgFresh`'s `DirFits`, at a restart from the image's WAL area (`srvFiles_dataDir_len`)
      cfg.DataDir'.length < 2 ^ 60 ∧
      -- (#92 (H), 2026-12-11, E 7615873257) the database syncing (`OpenSnapshotBackend`'s open at the configuration's
      -- `UnsafeNoFsync`, which the crash-mode open takes; the producers' `bootCfgOk`)
      cfg.UnsafeNoFsync' = false⌝ ∗
    -- the configuration's fields the snapshot path reads, its feature gate
    -- (premise-fixes-6: until then `cfg.Logger' ≠ null` in the pure part) a zap logger
    srvCfgFieldAddr s go!"Logger" ↦□ cfg.Logger' ∗ zapLoggerOk cfg.Logger' ∗
    srvCfgFieldAddr s go!"DataDir" ↦□ cfg.DataDir' ∗
    srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ cfg.ServerFeatureGate' ∗
    isFeatureGate cfg.ServerFeatureGate' ∗
    -- (sweep repairs 1, B4) `ETCD_VERIFY` off (what `OpenSnapshotBackend` takes)
    ⌜EtcdVerifyOff (GF := GF)⌝ ∗
    srvCfgFieldAddr s go!"QuotaBackendBytes" ↦□ cfg.QuotaBackendBytes' ∗
    srvCfgFieldAddr s go!"WarningApplyDuration" ↦□ cfg.WarningApplyDuration' ∗
    -- the snapshotter, the backend hooks over the consistent index, the storage over the snapshotter
    structFieldRef EtcdServer go!"snapshotter" s ↦□ ss ∗
    -- (restart S6a-2) of the data directory's snapshot directory (`bootOk`'s; wal-link, 2026-11-19:
    -- the snapshotter's `dir` field, until then the equation `snapDBPath ss = snapDBPathOf
    -- cfg.DataDir`): what the stop hands to the image (`srvDiskImage`), so that a restarted
    -- incarnation's snapshotter, at the same data directory, finds this directory's invariant
    snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
    structFieldRef EtcdServer go!"beHooks" s ↦□ hk ∗
    storage.isBackendHooks hk
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
    rnStorageAddr (srvRAddr s) ↦□ (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.storage.ty) #stp : GoInterface) ∗
    -- the member's snapshot directory, at raft's names for the member (D22 J2), its images'
    -- certificate the cluster's auth mode's (the auth-on pair's F8, `srvNet`'s)
    srvMemberIDAddr s ↦□ idm ∗
    snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γr.raft.raft)
      Rm ∗
    -- the stores and their contracts on whichever backend
    srvAlarmStoreAddr s ↦□ al ∗ srvAuthStoreAddr s ↦□ auth.authIface ast ∗
    srvLessorAddr s ↦□ lease.lessorIface lp ∗ srvClusterAddr s ↦□ cl ∗
    isAlarmStore al CorruptionCheck.noSpaceOnly ∗ alarmApplyOk al CorruptionCheck.noSpaceOnly ∗ authApplyOkM E.authMode ast E.RD ∗
    □ (⌜E.authMode = auth.AuthMode.off⌝ → authRecoverOk ast) ∗
    -- (the auth-on snapshot plan's decision 8) with auth on, the store's invariant and snapshot
    -- clause at the server's `E.RD` (`authSnapKitM`)
    authSnapKitM E.authMode ast E.RD ∗
    lessorApplyOk lp ∗ lease.lessorCfg lp ∗
    -- (#90 pg57 (3), ledger 2026-12-11 pg57) the lessor's minimum TTL, the environment's (`isApplyLessor`'s `mt`)
    lease.lF go!"minLeaseTTL" lp ↦□ E.mt ∗
    membership.isRaftCluster cl ∗ clusterApplyOk cl ∗
    (∃ n : Loc, membership.rcVersionChangedAddr cl ↦□ n) ∗
    -- the Key bucket's size bound of every backend at the boot parameters
    □ (∀ (γB : backend.BNames) (b : Loc), mvcc.keySized γB d.P b) ∗
    -- (2026-11-01, J8a-1, item 7) the lessor's invariant, the KV the store's handle (strict M1:
    -- `□ isMvcc`, as the reader's view; until then the watchable store)
    lease.lessorInv lp (mvccLeases E.γ) ∗
    -- (the lease-grant plan's D2, 2026-11-02) its mode: (the lease-expiry plan's X2, 2026-11-04)
    -- monotone exactly in the lease mode `mono` of a mode `m` whose grant flag is the KV names'
    -- (`KVNames.lg`); so revocable (what `Recover` takes) in a cluster that grants none. (Until
    -- then `lessorModeIs (mvcc.api.mvccLeases E.γ) γr.kv.lg`: false of the revocable mode.) (X7 option (iii),
    -- 2026-11-04: the mode is the environment's `E.lm`, the KV names' `γr.kv.lm`.)
    -- Recover keeps the original lessor, including the grant guard chosen at startup.
    (⌜E.lm = γr.kv.lm⌝ ∗ lease.lessorModeIs (mvccLeases E.γ) (decide (E.lm = .mono)) ∗
      lease.lessorGuard (mvccLeases E.γ) (srvGrantGuard γr.kv.lg γr.kv.au)) ∗
    (srvKVAddr s ↦□ E.kv ∗ □ isMvcc E.kv E.γ) ∗
    -- (J8a-3, 2026-11-01) **the configuration's rebuild**: the whole struct read-only at `cfg` but
    -- for the two fields `start` writes (`SnapshotCount`, `SnapshotCatchUpEntries`), from those
    -- read-only (`isServerRunC`'s `"#Hsncfg"`, which `start` persists): `applySnapshot.specSnapM`'s
    -- `srvCfgAddr s ↦□ cfg'` (its struct copy `OpenSnapshotBackend(s.Cfg, …)`)
    □ (∀ (sc scu : w64), srvCfgFieldAddr s go!"SnapshotCount" ↦□ sc -∗
      srvCfgFieldAddr s go!"SnapshotCatchUpEntries" ↦□ scu -∗
      srvCfgAddr s ↦□ ({ cfg with SnapshotCount' := sc, SnapshotCatchUpEntries' := scu } :
        go_etcd_io.etcd.server.v3.config.ServerConfig)) ∗
    -- (premise-fixes-6) the cluster's logger, a zap logger (`bootOk`'s `Hclg`): what
    -- `RaftCluster.Recover` logs through
    (∃ lgc : Loc, membership.rcLgAddr cl ↦□ lgc ∗ zapLoggerOk lgc) ∗
    -- (wal-link L3, 2026-11-19: until then `storage.storageSnap stp ss` in the pure part) the storage over
    -- the snapshotter `ss`, as the WAL contract's
    (□ (⌜E.lm ≠ .none⌝ -∗ srvRevokeReg E d)) ∗
    (∃ h : WalH GF, isWalStorage (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.storage.ty) #stp) h ss))

instance srvSnapROL_persistent (Rm : w64 → IProp GF) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    Persistent (srvSnapROL (GF := GF) Rm s ci E γr) := by
  unfold srvSnapROL; infer_instance

/-- The plain bundle is the one at the server's removal fact `snapRmM γm`. -/
theorem srvSnapRO_eq_L (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γm : GName) :
    srvSnapRO (GF := GF) s ci E γr γm = srvSnapROL (snapRmM γm) s ci E γr := rfl

end defs

end EtcdGrove
end Perennial
