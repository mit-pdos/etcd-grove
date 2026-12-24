/- Lean-first (no Rocq counterpart).

**`NewServer` at a crash-aware restart: the statement** (theorem A M2, restart walk G3 piece 5, zeldovich-proving-3,
2026-12-11): `NewServer.specRCore`, the triple `NewServer.wp_proofRCore` (`NewServerRestartCore.lean`) proves, as a
definition (import tiers). It is `NewServer.specRAt` (`NewServerRAt.lean`) with the stopped image's rows replaced by the
seams `K : RestartSeam` (`NewServerRestartCoreDefs.lean`; I-R, I-W, I-B, I-S, I-CU): `bootstrap`'s contract
`bootContractRC`, the seam's `Pb`, and the law `restartFactsLaw` that makes raft's restart input, raft's state's facts,
the snapshot directory and the stop's directory row of `bootstrap`'s extra post; its post is `specRAt`'s at the
crash-aware start mode at the server and raft's restart commit `K.modeAt srv γrn.commit0` (`srvBuiltRCL (some …)` with the loop's WAL share in keep mode,
`srvStop.keepL … K.RD`), with raft's restart's extra output `K.Qo`, the stop's WAL token and the rest `K.Qs`. After
d4-hsc P-NSR's `NewServer.specRLent` (branch `d4-hsc-nsr/2026-12-11`), without its lend. Piece 6 realizes `ImgR.BuiltR`
as this post's rows.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClusterLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.DataDir
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerStocks
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestMemId
public import Spec.github_com.prometheus.client_golang.prometheus.GaugeVec__With
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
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
public import Perennial.Spec.time.Duration__Seconds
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
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerRestartCoreDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRAt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuiltRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRowsL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CommitSaveL
public import Proof.go_etcd_io.etcd.server.v3.storage.HooksBackend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentWrite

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

/-- **`NewServer(cfg)` at a crash-aware restart** (`NewServer.wp_proofRCore`'s statement; see the file header). -/
abbrev NewServer.specRCore : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
    (id : w64) (ρ ρo : ReqNames) (E₀ : apply.AEnv GF) (N : Nat)
    (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (γn : NetNames GF) (dir : w64 → List GoString) (m : lease.Mode)
    (γl : GName) (γa : auth.AuthNames)
    -- the frame `bootstrap`'s contract borrows, and the crash-aware restart's seams
    (R : IProp GF) (K : RestartSeam GF),
  ρ.rd.raft = ⟨γ, [], W64 0⟩ →
  restartNames ρo ρ →
  γ.rule = srvRule (W64 0) γ.boot →
  ¬ clusterNoSnap γ.cl →
  ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain true false false → ρ.rd.kv.au = false →
  ρ.rd.kv.lm ≠ .revocable →
  ρ.rd.kv.log0 = [[], []] →
  mvcc.batchLimitOk cfg.CompactionBatchLimit' →
  v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes') →
  v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps') →
  -- the auto-compactor's configuration against the cluster's retention (`v3compactor.bootCfg`: off, or on in
  -- revision or periodic mode; M6b-1 step 4, 2026-12-10: until then off, retention 0)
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
  etcdURLsFit U.peer → etcdURLsFit U.client → cfg.Name'.length < 2 ^ 20 →
  raftNode.bootCfg cfg → lease.minTTLCfg ρ.rd.kv.lt.D ρ.rd.kv.lt.mt cfg → rafthttp.bootCfg dir γ.vs →
  -- (no-mode N3 m5a) the auth store's token configuration, as `NewServer.specGAt`'s with auth on (every server
  -- runs the auth applier); `time.Duration(cfg.TokenTTL) * time.Second`
  cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧ uint.Z cfg.TokenTTL' < 2 ^ 32 →
  lease.bootCfg (GF := GF) ρ.rd.kv.lm m false →
  bootCfgOk cfg → cfg.ForceNewCluster' = false → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' →
  N + 7 + bootWB ≤ backend.wbInit →
  -- (ledger 2026-12-12 (a) change 1) the facts law's ticket bound to the server once it is allocated
  RestartSeam.bind.law K cfg.DataDir' →
  -- (ledger "The restart mode's commit receipt is the generation's WAL bound") the node's WAL commit is the mode's `Cb`
  RestartSeam.cb.law K →
  -- (WAL lead 84; ledger "The member's start modes carry `Hn := floorNz γf`") the node's non-empty log is the mode's `Hn`
  RestartSeam.hn.law K →
  -- (member-start lead 19, step F; ledger 2026-12-12) raft's node restarted over the seam's restart input, at this
  -- member and these cluster names (`NodeStartSpecRK`; until then the proof's hypothesis `hNSK`, at every seam)
  -- (member-start lead 22) at the seam's snapshot hook `K.Sd`, also the start mode's own-snapshot evidence
  -- (`modeAt`'s `Own`, `rnWalTokA`'s `γ.sdo`)
  NodeStartSpecRK (GF := GF) (hG := hG) γ id K.Sd K.Pr K.Qo →
  letI : MemStorReg GF := ⟨γ.reg⟩
  {{ "Hlslot" ∷ (ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl) ∗
      "Hγa" ∷ srvAuthNamesFresh γa ∗
      "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      "Htok" ∷ threadTok ∗
      "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
      "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
      -- in place of `specRAt`'s `#HbootR`, `Himg`: `bootstrap`'s crash-aware contract, its frame and the seam's
      -- rows, the empty registry, and what code makes of `bootstrap`'s extra post (`restartFactsLaw`)
      -- (I-R; D67 lead 12) at the server's meta-read mode `!au` (`srvEnvOk`'s tie, from the allocated names)
      "#Hboot" ∷ bootContractRC K R cfg U γ id N dir ρo (!ρ.rd.kv.au) ∗ "HR" ∷ R ∗ "HPb" ∷ K.Pb ∗
      "Hrauth" ∷ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      "Hfacts" ∷ restartFactsLaw K cfg γ id ∗
      "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
      "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      "#Hcfgro" ∷ bootCfgRO cfg U ∗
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
      "#Hcodec" ∷ encoding.json.codecDirect ∗
      "#Hnet" ∷ netHttpOk γn id ∗
      -- (Phase B, merge of lean 2026-12-12; ledger `f2734fea3d`) every listed peer URL answering the raft protocol
      "#Hpao" ∷ peerAddrsOk γn ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
      "%Hbuq" ∷ ⌜apply.backendUnderQuota⌝ ∗
      "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
      "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
      "#Hcci" ∷ context.isClosedchanInit }}
    (App (Val (@! NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err); R ∗ (
      (⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
          (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF) (at₀ : w64)
          (A' : List EntryModel) (D' : backend.Data) (i0 : Fs.Ino) (h : WalH GF) (k0 : Nat),
          ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧
            mvcc.api.mvccLeases E.γ = γl ∧
            γrn.wal.h = h ∧ γrn.id = id ∧
            -- (k0, ledger `c365634be0`, I-R) the recovered members: the boot prefix applied at the image's index
            k0 = min (uint.nat γA.m0.1) γ.boot.length⌝ ∗
          -- raft's restart's extra output and what the facts law left (member-start lead 20: the stop's WAL token gone,
          -- nothing reads it)
          K.Qo γrn ∗ K.Qs i0 h ∗
          srvServeStock srv E ∗
          srvWatchBuilt srv E ∗
          -- the built part at the crash-aware start mode, the loop's WAL share in keep mode
          srvBuiltRCL (some (K.modeAt srv γrn.commit0)) (.on γa) srv γA ci TM E ρ ρ.rd k0
            (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') id (srvTrKey γn γk)
              (srvTrStopK γk) true)
            γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') N (rnWalTokLK γrn (srvRAddr srv)) ∗
          srvServeBuilt srv E cfg ∗
          srvSVRes srv E ∗
          srvMonitorCfg srv cfg ∗
          -- (#99 boot5) what the corruption checks take (`srvCorruptRaw`)
          srvCorruptRaw srv E dir ∗
          srvReadyCloser srv E ∗
          srvNetMember γn srv id τ ∗ srvTrTok γn τ ∗
          srvServeSlots γn τ ∗
          (∃ (recs : List (w64 × w64 × w64)) (ls : List Loc) (mt : w64),
            ⌜backend.bktEnts ((D'.lookup go!"lease").getD ∅) = recs.map lease.leaseRecEnc ∧
              ls.length = recs.length⌝ ∗
            lease.srvInvAt srv E m (lease.recMap (recs.zip ls), ∅, lease.recTTLs mt recs)) ∗
          srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
          □ srvAuthStoreOn srv E.authMode E.RD ∗
          srvStop.keepL srv cfg E γrn γk K.RD) }}

/-- **Selected-owner `NewServer(cfg)` at a crash-aware restart** (I-B, I-L, I-S, I-W, I-F, I-CU):
consumes `bootContractRCQ` at quarter-share (`qo := some (1/4)`), installed `Pr := srvPr`,
`Lk := writerLink`, and two-operation `srvHkRowProp`, under `ρ.rd.kv.lg = false`, and returns
`srvBuiltRCL … (Lk := writerLink …) (PrW := srvPr …) (qo := some (1/4))` beside the discarded
writer-link installation flag `dghostVar γil DFrac.discard true`. -/
abbrev NewServer.specRCoreSel : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
    (id : w64) (ρ ρo : ReqNames) (E₀ : apply.AEnv GF) (N : Nat)
    (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (γn : NetNames GF) (dir : w64 → List GoString) (m : lease.Mode)
    (γl : GName) (γa : auth.AuthNames)
    (R : IProp GF) (K : RestartSeam GF) (tickets : ApplyNames → RestartSeam GF),
  ρ.rd.raft = ⟨γ, [], W64 0⟩ →
  restartNames ρo ρ →
  γ.rule = srvRule (W64 0) γ.boot →
  ¬ clusterNoSnap γ.cl →
  ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain true false false → ρ.rd.kv.au = false →
  ρ.rd.kv.lg = false →
  ρ.rd.kv.lm ≠ .revocable →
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
  etcdURLsFit U.peer → etcdURLsFit U.client → cfg.Name'.length < 2 ^ 20 →
  raftNode.bootCfg cfg → lease.minTTLCfg ρ.rd.kv.lt.D ρ.rd.kv.lt.mt cfg → rafthttp.bootCfg dir γ.vs →
  cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧ uint.Z cfg.TokenTTL' < 2 ^ 32 →
  lease.bootCfg (GF := GF) ρ.rd.kv.lm m false →
  bootCfgOk cfg → cfg.ForceNewCluster' = false → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' →
  N + 7 + bootWB ≤ backend.wbInit →
  (∀ γA, RestartSeam.bind.law (K.withTickets (tickets γA)) cfg.DataDir') →
  RestartSeam.cb.law K →
  RestartSeam.hn.law K →
  NodeStartSpecRK (GF := GF) (hG := hG) γ id K.Sd K.Pr K.Qo →
  letI : MemStorReg GF := ⟨γ.reg⟩
  let γro : ReadNames := { ρo.rd with raft := ⟨γ, [], W64 0⟩ }
  {{ "Hlslot" ∷ (ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl) ∗
      "Hγa" ∷ srvAuthNamesFresh γa ∗
      "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      "Htok" ∷ threadTok ∗
      "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
      "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
      "#Hboot" ∷ bootContractRCQ K R cfg U γ id N dir ρo (!ρ.rd.kv.au)
        (fun γA => srvPr γro γ.boot.length γA.ph.ls)
        (fun Lk => iprop(⌜∃ L0 γl, Lk = etcd_dist.Skel.writerLink L0 γro γ.boot.length γl⌝))
        (fun γA P Hk =>
          (⊢ iprop(□ (∀ (S : backend.Data) (mm : MetaCI), ⌜metaIs S mm⌝ -∗
            □ ilCert γro γ.boot.length (uint.nat γA.m0.1) (backend.rbData P S) mm.1 -∗ □ Hk S))) ∧
          (⊢ iprop(□ (∀ (st1 st' : backend.BSess), ⌜hookLastStep st1 st'⌝ -∗ □ Hk st1.S -∗ □ Hk st'.S))))
        (some (1 : Qp).half.half) tickets ∗
      "HR" ∷ R ∗ "HPb" ∷ K.Pb ∗
      "Hrauth" ∷ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      "Hfacts" ∷ (∀ γA : ApplyNames, restartFactsLaw (K.withTickets (tickets γA)) cfg γ id) ∗
      "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
      "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      "#Hcfgro" ∷ bootCfgRO cfg U ∗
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
      "#Hcodec" ∷ encoding.json.codecDirect ∗
      "#Hnet" ∷ netHttpOk γn id ∗
      "#Hpao" ∷ peerAddrsOk γn ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
      "%Hbuq" ∷ ⌜apply.backendUnderQuota⌝ ∗
      "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
      "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
      "#Hcci" ∷ context.isClosedchanInit }}
    (App (Val (@! NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err); R ∗ (
      (⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
          (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF) (at₀ : w64)
          (A' : List EntryModel) (D' : backend.Data) (i0 : Fs.Ino) (h : WalH GF) (k0 : Nat)
          (γil : GName),
          ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧
            mvcc.api.mvccLeases E.γ = γl ∧
            γrn.wal.h = h ∧ γrn.id = id ∧
            k0 = min (uint.nat γA.m0.1) γ.boot.length⌝ ∗
          dghostVar γil DFrac.discard true ∗
          K.Qo γrn ∗ K.Qs i0 h ∗
          srvServeStock srv E ∗
          srvWatchBuilt srv E ∗
          srvBuiltRCL (some ((K.withTickets (tickets γA)).modeAt srv γrn.commit0)) (.on γa) srv γA ci TM E ρ ρ.rd k0
            (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') id (srvTrKey γn γk)
              (srvTrStopK γk) true)
            γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') N (rnWalTokLK γrn (srvRAddr srv))
            (etcd_dist.Skel.writerLink (srvLink γ ρ.lw) ρ.rd γ.boot.length γil)
            (srvPr ρ.rd γ.boot.length γA.ph.ls)
            (some (1 : Qp).half.half) ∗
          srvServeBuilt srv E cfg ∗
          srvSVRes srv E ∗
          srvMonitorCfg srv cfg ∗
          -- (#99 boot5) what the corruption checks take (`srvCorruptRaw`)
          srvCorruptRaw srv E dir ∗
          srvReadyCloser srv E ∗
          srvNetMember γn srv id τ ∗ srvTrTok γn τ ∗
          srvServeSlots γn τ ∗
          (∃ (recs : List (w64 × w64 × w64)) (ls : List Loc) (mt : w64),
            ⌜backend.bktEnts ((D'.lookup go!"lease").getD ∅) = recs.map lease.leaseRecEnc ∧
              ls.length = recs.length⌝ ∗
            lease.srvInvAt srv E m (lease.recMap (recs.zip ls), ∅, lease.recTTLs mt recs)) ∗
          srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
          □ srvAuthStoreOn srv E.authMode E.RD ∗
          srvStop.keepL srv cfg E γrn γk K.RD) }}


end spec

end EtcdGrove
end Perennial
