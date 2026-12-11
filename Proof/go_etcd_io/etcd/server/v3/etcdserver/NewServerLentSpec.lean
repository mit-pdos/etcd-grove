/- Lean-first (no Rocq counterpart).

**`NewServer` at a lent (crash-mode) first start: the statement** (d4-hSC, 2026-12-10): `NewServer.specLent`, the triple
`NewServer.wp_proofLent` (`NewServerLent.lean`) proves, as a definition, so that a proof over it (the component
custody's instance, `robust/HSCFLent.lean`) takes it as a hypothesis instead of importing the proof (import tiers).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClusterLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.DataDir
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerStocks
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestMemId
public import Spec.github_com.prometheus.client_golang.prometheus.GaugeVec__With
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String_ptr
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLs__StringSlice
public import Spec.go_etcd_io.etcd.pkg.v3.idutil.NewGenerator
public import Spec.go_etcd_io.etcd.pkg.v3.notify.NewNotifier
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.clusterRestLaw
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthSrv
public import Spec.go_etcd_io.etcd.server.v3.auth.NewTokenProvider
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__PeerDialTimeout
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__FeatureEnabled
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__NewUberApplier
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__getTxPostLockInsideApplyHook
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__restoreAlarms
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AlarmGet
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.addFeatureGateMetrics
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__ID
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NetBridge
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__SetVersionChangedNotifier
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__String
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport__AddPeer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport__AddRemote
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport__Start
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v2stats.NewLeaderStats
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v2stats.NewServerStats
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3compactor.New
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedRaft__newRaftNode
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.newCorruptionChecker
public import Spec.go_etcd_io.etcd.server.v3.lease.NewLessor
public import Proof.go_etcd_io.etcd.server.v3.lease.RdPool
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__SetTxPostLockInsideApplyHook
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedServer__Close
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.NewAuthBackend
public import Spec.go_etcd_io.raft.v3.node__Advance
public import Spec.go_etcd_io.raft.v3.node__ReadIndex
public import Spec.go_etcd_io.raft.v3.node__Ready
public import Spec.go_etcd_io.raft.v3.node__Tick
public import Spec.go_etcd_io.raft.v3.node__Stop
public import Spec.go_etcd_io.raft.v3.MemoryStorage__InitialState
public import Spec.go_etcd_io.raft.v3.MemoryStorage__LastIndex
public import Spec.go_etcd_io.raft.v3.MemoryStorage__FirstIndex
public import Spec.go_etcd_io.raft.v3.MemoryStorage__Term
public import Spec.go_etcd_io.raft.v3.MemoryStorage__Entries
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Error
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.math.Ceil
public import Spec.time.Duration__Seconds_ptr
public import Spec.go_etcd_io.etcd.server.v3.storage.BackendHooks__OnPreCommitUnsafe
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__UnsafeSave
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafePut
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__ID
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__Name
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__IsSafeRangeBucket
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__GetLease
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Attach
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Detach
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__SetRangeDeleter
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Lookup
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Grant
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Checkpoint
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Revoke
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__TTL
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Promote
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Demote
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__ExpiredLeasesC
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__ConcurrentReadTx
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__ReadTx
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__BatchTx
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__ForceCommit
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Size
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__SizeInUse
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.concurrentReadTx__RLock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.concurrentReadTx__RUnlock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.concurrentReadTx__UnsafeRange
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__RLock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__RUnlock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__UnsafeRange
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__LockInsideApply
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__LockOutsideApply
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeSeqPut
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__Unlock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeRange
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeCreateBucket
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildLemmas
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorContract
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LessorOk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.KVBuild
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.LessorDerive
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildAlloc
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildGap
public import Perennial.Proof.time
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Leader
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Term
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ForceSnapshot
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ClusterVersion
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CompactEnv
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.UberKit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopCensus
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootStore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVStoreLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyOptsLemmas
public import Proof.ReceiptTactics
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NodeStartLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerShared
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CIPairLog
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkClose
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerLentDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`NewServer(cfg)` at a lent first start** (`NewServer.wp_proofLent`'s statement): `NewServer.specGAtA` with the
keep-mode built part, generic in the kit `K : NSLentKit` (see `NewServerLentDefs.lean`). -/
abbrev NewServer.specLent : Prop :=
    ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
      (id : w64) (ctxs : List (List w8)) (ρ : ReqNames) (E₀ : apply.AEnv GF) (N : Nat)
      (Φs : w64 → w64 → List w8 → GName → IProp GF)
      (γn : NetNames GF) (dir : w64 → List GoString)
      (γd : GName)
      (m : lease.Mode)
      -- (F7 step 2) the member's lessor name, the caller's
      (γl : GName)
      -- (#50 F7 S2, P-A1) the member's auth names, the caller's
      (γa : auth.AuthNames)
      -- (2026-11-27, restartN's first boots) the frame `bootstrap`'s contract borrows (`bootstrapContractF`)
      (R : IProp GF)
      -- (d4-hsc core) the lent start's abstract parameters (`NSLentKit`)
      (K : NSLentKit GF),
    ρ.rd.raft = ⟨γ, [], W64 0⟩ →
    γ.rule = srvRule (W64 0) γ.boot →
    (clusterNoSnap γ.cl → 2 ^ 48 ≤ uint.Z cfg.SnapshotCatchUpEntries') →
    ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain true false false →
    ρ.rd.kv.log0 = [[], []] →
    mvcc.batchLimitOk cfg.CompactionBatchLimit' →
    v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes') →
    v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps') →
    v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' ρ.rd.kv.cret →
    E₀.Nx = srvApi.kvNx ρ.rd →
    threadBound GF ≤ backend.rdPoolN →
    receiptBound GF ≤ 2 ^ 48 → receiptBound GF ≤ N + 1 →
    γ.boot.length ≤ 2 ^ 60 →
    ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) → Φs ρ.ids.pfx = srvFloorFact E₀ →
    (∃ p : Loc, p ≠ null ∧ cfg.ServerFeatureGate' = interface.mkOk
      (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #p) →
    netDirOk dir →
    peerURLsDir dir id U.peer →
    etcdURLsFit U.peer → etcdURLsFit U.client →
    raftNode.bootCfg cfg → rafthttp.bootCfg dir γ.vs →
    cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧ uint.Z cfg.TokenTTL' < 2 ^ 32 →
    lease.bootCfg (GF := GF) ρ.rd.kv.lm m ρ.rd.kv.au →
    bootCfgOk cfg → bootCfgFresh cfg U → N + 7 + bootWB ≤ backend.wbInit →
    letI : MemStorReg GF := ⟨γ.reg⟩
    {{ -- (#50 F7 S2, P-A1; no-mode N3 m5a: every server) `γa`'s fresh authorities (`srvAuthNamesFresh`)
        "Hγa" ∷ srvAuthNamesFresh γa ∗
        -- (F7 step 2) half of `γl`'s ghost map authority at `∅` and the slot holding the other half
        "Hlslot" ∷ (ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl) ∗
        "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        "Htok" ∷ threadTok ∗
        "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
        "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
        "#Hboot" ∷ bootContractL K R cfg U γ id ctxs N dir ∗ "HR" ∷ R ∗ "HPb" ∷ K.Pb ∗
        "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
        "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        "#Hcfgro" ∷ bootCfgRO cfg U ∗ "Hrauth" ∷ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        -- (d4-hsc core) raft's boot token and the vacancy armed at the kit's arm (`compK` `.fresh`'s); raft's durable
        -- state and the WAL's history are lent (`rnFreshLendK`), made from `bootstrap`'s extra post
        "Hnboot" ∷ (nodeBoot γ.cl srvClusterN γ.vs ctxs id ∗ nodeVacantA γ.cl id K.x) ∗
        "Hlend" ∷ (∀ (i0 : Fs.Ino) (h : WalH GF), K.Qb i0 h ={⊤}=∗
          rnFreshLendK γ id h K.x (fun _ => iprop(True)) (K.Qr h) (K.Qa h) ∗ K.Qk i0 h) ∗
        "#Hsrl" ∷ srvRaftLogInv ρ.rd.raft ∗
        "#Hidc" ∷ idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
        "#Hpfxi" ∷ idPfxInv ρ.ids.gen ρ.ids.pfx ∗
        "#Hidk" ∷ idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ "#HNZ0" ∷ idNoZero ρ.ids ∗
        "#Hpmint" ∷ srvPropMint ρ.rd.raft ρ.ids ∗ "#Hrdctx" ∷ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
        "Hids" ∷ idShare ρ.ids ∗
        "Hwtok" ∷ idWaitTok ρ.ids ∗
        "Hkvs" ∷ srvApi.newServerStoreFreshA E₀.γs ∗
        "Hcok" ∷ ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗
        "Hrev" ∷ ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
        "Hrd" ∷ srvReadNamesFreshNK ρ.rd ∗
        "Hlw" ∷ srvLateFresh ρ ∗
        "#Hkvinv" ∷ kvInv ρ.rd.raft ρ.rd.kv ∗
        "#Hnet" ∷ netHttpOk γn id ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
        "%Hsloc" ∷ ⌜γ.snapLoc id = some γd⌝ ∗
        -- (d4-hsc core, D5) the snapshot directory's law: from code's halves of the data directory's claims
        -- (`bootOkK`'s crash-mode `HrDirs`, `dataHalfKSel K.ka`, D30) and what `bootstrap`'s extra post left after the lend (`K.Qk`), the
        -- member's snapshot directory, the stop image's directory row `K.RD` and the rest `K.Qs`. (#92 7608668884 P17,
        -- route (A); P21 7608881033) The directory is the data store's, allocated at its `Mkdir`: its open handle at the
        -- network's image certificate `γn.N.img` (the store's `cl.imgC`, P21) and the store's removal facts `K.Rm`,
        -- which `Transport.Start` takes; until then `snapDir_init`'s inputs (the directory's right, its free claims, the
        -- snapshot map `ghostMapAuth γd 1 ∅`), from which `NewServer` allocated a second directory invariant
        "Hsdir" ∷ (∀ (i0 : Fs.Ino) (h : WalH GF), dataHalfKSel K.ka cfg.DataDir' ∗ K.Qk i0 h ={⊤}=∗
          snapDirInvH (config.snapDirOf cfg.DataDir') γd γn.N.img K.Rm ∗ K.RD ∗ K.Qs i0 h) ∗
        "%Hbuq" ∷ ⌜apply.backendUnderQuota⌝ ∗
        "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
        "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
        "#Hcci" ∷ context.isClosedchanInit }}
      (App (Val (@! NewServer)) (Val #cfg))
    {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err); R ∗ (
        (⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
        ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
          ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
            (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF) (i0 : Fs.Ino) (h : WalH GF),
            ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧ mvcc.api.mvccLeases E.γ = γl ∧
              γrn.wal.h = h ∧ γrn.walK.x = K.x⌝ ∗
            -- (d4-hsc core) in place of the plain start's keep row (`srvKeepRowP`): the lender's take-back `K.Qa`
            -- at the durability's names and what `bootstrap`'s extra post left after the lend. (P17) No snapshot
            -- directory crash token: the data store keeps it
            K.Qa h γrn.walK ∗ K.Qs i0 h ∗
            srvServeStock srv E ∗
            srvWatchBuilt srv E ∗
            srvBuiltGL (some i0) K.Rm srv γA ci TM E ρ ρ.rd (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk))
              γrn b (W64 0)
              (W64 0) bootKVOn N ∗
            srvBuildGap srv γrn ρ.rd.cursor (W64 0) (W64 0) ∗
            srvServeBuilt srv E cfg ∗
            srvSVRes srv E ∗
            srvMonitorCfg srv cfg ∗
            srvReadyCloser srv E ∗
            srvNetMember γn srv id τ ∗ srvTrTok γn τ ∗
            srvServeSlots γn τ ∗
            lease.srvInv srv E m ∗
            leaseTTLRowR srv γ.vs ∗
            srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
            □ srvAuthStoreOn srv E.authMode E.RD ∗
            srvStop.keepL srv cfg E γrn γk K.RD) }}

end spec

end EtcdGrove
end Perennial
