/- The guarded first-start constructor uses the installed fresh writer,
the pinned WAL handover and the held batch family. Its final step publishes
the backend for defrag and gives the snapshot installer the matching ticket. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.SnapshotPoolLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.TokRightsBoot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseTagBoot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseWalFloorLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeasePrimaryForce

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyThreadQ
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaReadAnyBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__loadLeaseClaim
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
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthKitPr
public import Spec.go_etcd_io.etcd.server.v3.auth.NewTokenProvider
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__PeerDialTimeout
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__FeatureEnabled
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__NewUberApplier
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__getTxPostLockInsideApplyHook
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__restoreAlarms
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__restoreAlarmsObs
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
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPrNoGrant
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHooks
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPrFinalize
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
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.NewServerFresh
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.NewServerFreshBuilt
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHook
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterMirror
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPublish
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.BootFreshWriterCallLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealFreshLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalOpenLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshActivateLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshHandoverLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPublishModeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshRestBridgeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshPublicationLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshRunRows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshStorageBridgeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterNormalLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvPrI
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.NewTimer.Results
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults
import Perennial.Golang.Theory.FloatRound

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

open Perennial.EtcdGrove.etcd_dist.Skel (writerLink lkMoveK_writer lkStepR_writer_hook
  consInv_writerLink_at writerLink_publish_atQ)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- `a` and `b` copies of `P` are `a + b` (R-D1's readers, gathered for one retirement). -/
private theorem rep_join (P : IProp GF) (a b : Nat) :
    ⊢ ([∗list] _x ∈ List.replicate a (), P) -∗ ([∗list] _x ∈ List.replicate b (), P) -∗
      [∗list] _x ∈ List.replicate (a + b) (), P := by
  iintro Ha Hb
  rw [← List.replicate_append_replicate]
  iapply BigSepL.bigSepL_append.2
  iframe Ha Hb

/-- `a` copies of `P` and one more are `a + 1`. -/
private theorem rep_cons1 (P : IProp GF) (a : Nat) :
    ⊢ ([∗list] _x ∈ List.replicate a (), P) -∗ P -∗ [∗list] _x ∈ List.replicate (a + 1) (), P := by
  iintro Ha H
  rw [List.replicate_succ]
  iapply BigSepL.bigSepL_cons.2
  iframe H Ha

/-- `a` copies of `P` are `b`, at `a = b` (the premise after the copies, so that `a` is known when
it is proved). -/
private theorem rep_cast (P : IProp GF) (a b : Nat) :
    ⊢ ([∗list] _x ∈ List.replicate a (), P) -∗ ⌜a = b⌝ -∗ [∗list] _x ∈ List.replicate b (), P := by
  iintro H %h
  subst h
  iexact H

/-- (2026-11-27) A frame given back to a continuation: the continuation of a post `R ∗ Q` with `R` in hand is a
continuation of `Q` (`NewServer.specGAtA`'s frame, after `bootstrap`'s contract returns it). -/
private theorem post_frame {α β : Type} (R : IProp GF) (Q Ψ : α → β → IProp GF) :
    ⊢ R -∗ (∀ a b, R ∗ Q a b -∗ Ψ a b) -∗ ∀ a b, Q a b -∗ Ψ a b := by
  iintro HR HΦ %a %b HQ
  iapply HΦ
  iframe

end proof
section freshWriter
open etcd_dist etcd_dist.Skel Iris.ProgramLogic Robustness Net etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open go_etcd_io.etcd.server.v3.etcdserver.cindex

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
  [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
  [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

set_option linter.unusedVariables false
set_option maxRecDepth 8000
set_option pp.maxSteps 1500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 0

/-- **`NewServer` at a member's first start**, with `Er` of the returned error (`Spec/errors/ErrOf.lean`; p2-su-err,
2026-12-24): the triple of `NewServer.wp_proofFreshGuarded`, whose error arm says `err ≠ nil`, at the member `R` and the
snapshot hook `SdL` of the generation `atCtx L₀`. -/
abbrev NewServer.specFreshGuardedErr (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) (Er : GoInterface → IProp etcdDistGF)
    (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat) (a : X04.Inputs)
    (L₀ : GooseLocalGS etcdDistGF) (R : ImgR etcdDistGF)
    (SdL : GooseLocalGS etcdDistGF → GName → w64 → IProp etcdDistGF) : Prop :=
    letI L : GooseLocalGS etcdDistGF := atCtx L₀
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
    ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
      (id : w64) (ctxs : List (List w8)) (ρ : ReqNames) (E₀ : apply.AEnv etcdDistGF) (N : Nat)
      (Φs : w64 → w64 → List w8 → GName → IProp etcdDistGF)
      (γn : NetNames etcdDistGF) (dir : w64 → List GoString)
      (γd : GName)
      (m : lease.Mode)
      -- (F7 step 2) the member's lessor name, the caller's
      (γl : GName)
      -- (#50 F7 S2, P-A1) the member's auth names, the caller's
      (γa : auth.AuthNames)
      -- (G2) the skeleton's names: the unborn stores, the member invariant's, the fresh cell's and the code's tokens,
      -- the vacancy's arm, the boot share's data state
      (γw γds γc γmt γma γh γp γcl γst γil : GName) (x : CrashNames) (dd0 : Perennial.EtcdGrove.etcd_dist.Skel.DA)
      -- (I-S, I-W; W45 Addendum 7, P1.b′) the server's own-snapshot hook (`RNNames.sdo`, `newRaftNode`'s `sdO`), the
      -- caller's: the seam's `K.Sd` at the floor the data store pinned
      (Sd : w64 → IProp etcdDistGF)
      -- (I-S, I-W; WAL lead 17, ledger "W02's `hWh`: P1 fails …", A) the floor the data store pinned: `Sd` is the lend's
      -- hook at it, and raft's lend's receipt `Rc` names it (the fresh keep's handover reads the WAL store's records at it)
      (γf : GName),
    let KPin := X04.memberPinnedSeam cn dep bl i π a L γw γds γf
    Sd = SdL L γf →
    id ≠ W64 0 →
    ρ.rd.raft = ⟨γ, [], W64 0⟩ →
    γ = { (memberDataNU cn dep bl i).γ with reg := γ.reg } →
    γ.rule = srvRule (W64 0) γ.boot →
    (clusterNoSnap γ.cl → 2 ^ 48 ≤ uint.Z cfg.SnapshotCatchUpEntries') →
    ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain true false false →
    ρ.rd.kv.log0 = [[], []] →
    mvcc.batchLimitOk cfg.CompactionBatchLimit' →
    v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes') →
    v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps') →
    v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' ρ.rd.kv.cret →
    E₀.Nx = srvApi.kvNx ρ.rd →
    threadBound etcdDistGF ≤ backend.rdPoolN →
    receiptBound etcdDistGF ≤ 2 ^ 48 → receiptBound etcdDistGF ≤ N + 1 →
    γ.boot.length ≤ 2 ^ 60 →
    ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) → Φs ρ.ids.pfx = srvFloorFact E₀ →
    (∃ p : Loc, p ≠ null ∧ cfg.ServerFeatureGate' = interface.mkOk
      (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #p) →
    netDirOk dir →
    peerURLsDir dir id U.peer →
    etcdURLsFit U.peer → etcdURLsFit U.client → cfg.Name'.length < 2 ^ 20 →
    raftNode.bootCfg cfg → lease.minTTLCfg ρ.rd.kv.lt.D ρ.rd.kv.lt.mt cfg → rafthttp.bootCfg dir γ.vs →
    cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧ uint.Z cfg.TokenTTL' < 2 ^ 32 →
    lease.bootCfg (GF := etcdDistGF) ρ.rd.kv.lm m ρ.rd.kv.au →
    bootCfgOk cfg → bootCfgFresh cfg U → N + 7 + bootWB ≤ backend.wbInit →
    R.cl = γ.cl → R.id = id →
    R.cfgOk cfg → R.dataNamesOk L γ.cl N γn.N.img γd → Perennial.EtcdGrove.etcd_dist.Skel.bootFreshOk cfg U γ → id = bootGo.id cfg U → ctxs = bootGo.ctxs U cfg.InitialClusterToken' →
    dir = bootGo.dir U cfg.InitialClusterToken' →
    memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken' → T cfg.PeerTLSInfo' →
    letI : MemStorReg etcdDistGF := ⟨γ.reg⟩
    {{ "#Hbnet" ∷ (∃ H : http.HttpNet etcdDistGF, bootNetOk H cfg U) ∗ -- (#50 F7 S2, P-A1; no-mode N3 m5a: every server) `γa`'s fresh authorities (`srvAuthNamesFresh`)
        "Hγa" ∷ srvAuthNamesFresh γa ∗
        -- (F7 step 2) half of `γl`'s ghost map authority at `∅` and the slot holding the other half
        "Hlslot" ∷ (ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl) ∗
        "#Hpkg" ∷ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        "Htok" ∷ threadTok ∗
        "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
        "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
        -- (G2) `codeFresh`'s pieces (the unborn stores, the member invariant, the boot share, the fresh cell, the code's tokens)
        "Hws" ∷ (R.FW L).walProbeU γw ∗ "Hds" ∷ (R.FD L).isDataStoreU γds ∗
        "#Hmi" ∷ Perennial.EtcdGrove.etcd_dist.Skel.memberInvU R.K
          (Perennial.EtcdGrove.etcd_dist.Skel.RHf (G := hG.goose_globalGS) R L γw γp γst) (R.WH L γw) (R.U L γw) ((R.FD L).preFinU γds) R.cl R.id γw γds γc γmt γma ∗
        "Hbpre" ∷ Perennial.EtcdGrove.etcd_dist.Skel.bootPreU γds γc dd0 ∗
        "#Hcell" ∷ Perennial.EtcdGrove.etcd_dist.Skel.freshCell (G := hG.goose_globalGS) R L γw γds γma γh γp γcl γst ∗
        "Hth" ∷ token (GF := etcdDistGF) γh ∗ "Hts" ∷ token (GF := etcdDistGF) γst ∗
        "#HpinF" ∷ bornPinD γds γf ∗ "#HrowsF" ∷ □ R.rows L ∗
        "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
        "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := etcdDistGF)⌝ ∗
        "#Hcfgro" ∷ bootCfgRO cfg U ∗ "Hrauth" ∷ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        -- (d4-hsc core) raft's boot token and the vacancy armed at the kit's arm (`compK` `.fresh`'s); raft's durable
        -- state and the WAL's history are lent (`rnFreshLendK`), made from `bootstrap`'s extra post
        "Hnboot" ∷ (nodeBoot γ.cl srvClusterN γ.vs ctxs id ∗ nodeVacantA γ.cl id x) ∗
        "#Hsrl" ∷ srvRaftLogInv ρ.rd.raft ∗
        "#Hidc" ∷ idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
        "#Hpfxi" ∷ idPfxInv ρ.ids.gen ρ.ids.pfx ∗
        "#Hidk" ∷ idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ "#HNZ0" ∷ idNoZero ρ.ids ∗
        "#Hpmint" ∷ srvPropMint ρ.rd.raft ρ.ids ∗ "#Hrdctx" ∷ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
        "Hids" ∷ idShare ρ.ids ∗
        "Hwtok" ∷ idWaitTok ρ.ids ∗
        "Hspw" ∷ (⌜ρ.rd.kv.lm = .revocable⌝ -∗
          ∃ b, spLive ρ.rd.raft ρ.rd.kv id b (memberDataNU cn dep bl i).γr 0) ∗
        "Hkvs" ∷ srvApi.newServerStoreFreshA E₀.γs ∗
        "Hcok" ∷ ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗
        "Hrev" ∷ ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
        "Hrd" ∷ srvReadNamesFreshNK ρ.rd ∗
        "Hlw" ∷ srvLateFresh ρ ∗
        "HilFlag" ∷ dghostVar γil (DFrac.own 1) false ∗
        "#Hkvinv" ∷ kvInv ρ.rd.raft ρ.rd.kv ∗
        "#Hnet" ∷ netHttpOk γn id ∗ "#Hpao" ∷ peerAddrsOk γn ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
        "%Hsloc" ∷ ⌜γ.snapLoc id = some γd⌝ ∗
        -- (I-S, I-W; ledger "the fresh core starts raft at the seam's snapshot hook") the received-snapshot row at the
        -- seam's hook `Sd` (`NodeStartSpec`'s `#Hsdr`, `seamRecvRow`), from receipt 0 and the opened data store, which
        -- it gives back
        "#Hsdr" ∷ □ (Perennial.EtcdGrove.etcd_dist.Skel.snapAvailR (GF := etcdDistGF) γma 0 -∗ (R.FD L).isDataStoreO γds -∗
          (R.FD L).isDataStoreO γds ∗
          □ (∀ j : w64, □ (∀ γd' : GName, ⌜γ.snapLoc id = some γd'⌝ -∗ snapSaved γd' j) -∗
            £ 1 -∗ |NC={⊤}=> □ Sd j)) ∗
        "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
        "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
        "#Hcci" ∷ context.isClosedchanInit }}
      (App (Val (@! NewServer)) (Val #cfg))
    {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err); (
        (⌜srv = null⌝ ∗ Er err ∗ threadTok) ∨
        ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
          ∃ (gBoot : GName) (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp etcdDistGF) (E : apply.AEnv etcdDistGF)
            (γrn : RNNames etcdDistGF) (b : GoInterface) (γk : GName) (τ : SrvTr etcdDistGF) (i0 : Fs.Ino) (h : WalH etcdDistGF) (p key : GName),
            ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧ mvcc.api.mvccLeases E.γ = γl ∧
              γrn.wal.h = h ∧ γrn.id = id⌝ ∗
            dghostVar γil DFrac.discard true ∗
            (KPin γA p).Qo γrn ∗ (KPin γA p).Qs i0 h ∗
            srvServePooled srv E ∗ srvWatchBuilt srv E ∗ etcd_dist.server.srvLiveDf srv E ∗
            backend.SnapshotPipe.snapshotReady γ E ∗
            srvBuiltRCL (some (X04.memberPinModeFor cn dep bl i π a L γw γds γf none γA p srv γrn.commit0 key
              (X04.pinSlot L cn dep bl i γds γf key))) (.on γa) srv γA ci TM E ρ ρ.rd ρ.rd.raft.raft.boot.length
              (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk) true)
              γrn b (W64 0) (W64 0) (W64 0) bootKVOn N (rnWalTokLK γrn (srvRAddr srv))
              (crLink ρ.rd ρ.lw ρ.rd.raft.raft.boot.length γil)
              (srvPrI ρ.rd ρ.rd.raft.raft.boot.length γA.ph.ls) (some (1 : Qp).half.half)
              (crFreshTMt ρ.lw (fun _ _ => iprop(True)) (fun _ _ _ => iprop(True)) ρ.rd.raft.raft.cl none)
              (hookWithNames γA (crHookAt (freshCITriple ρ.lw) (1 : Qp).half.half))
              (ciSavedFreshAt gBoot ρ.lw ρ.rd.raft.raft.cl)
              (crRestartMSt gBoot ρ.rd ρ.lw γil ρ.rd.raft.raft.boot.length (freshBootSeed gBoot ρ.lw)
                ρ.rd.raft.raft.cl γA γrn)
              crRestartChan (crRestartRow p ρ.lw backend.backend.wp_Snapshot).be
              (crFreshTMht ρ.lw (fun _ _ => iprop(True)) (fun _ _ _ => iprop(True)) ρ.rd.raft.raft.cl none) ∗
            srvServeBuilt srv E cfg ∗
            srvSVRes srv E ∗
            srvMonitorCfg srv cfg ∗
            -- (#99 boot5) what the corruption checks take (`srvCorruptRaw`)
            srvCorruptRaw srv E dir ∗
            srvReadyCloser srv E ∗
            srvNetMember γn srv id τ ∗ srvTrTok γn τ ∗
            srvServeSlots γn τ ∗
            lease.srvInv srv E m ∗
          □ (⌜m = .revocable⌝ -∗ etcd_dist.server.memberTag E ρ.rd) ∗
            srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
            □ srvAuthStoreOn srv E.authMode E.RD ∗ tokRegistry ρ.rd.raft γa.tok ∗ srvRootAuth srv γa ∗
            srvStop.keepL srv cfg E γrn γk (KPin γA p).RD) }}

/-- `NewServer.wp_proofFreshGuarded` with `Er` of the returned error in the place of `err ≠ nil`
(`Spec/errors/ErrOf.lean`; p2-su-err, 2026-12-24): the bootstrap walk, the token provider and the peer transport at `Er`. -/
theorem NewServer.wp_proofFreshGuardedErr (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) (Er : GoInterface → IProp etcdDistGF) [HasExt reflectExt]
    (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat) (a : X04.Inputs)
    (hcw : ∀ L γw γf h, a.codeWF L γw γf h =
      codeWFL (G := G) (memberWalLoc (memberNameD dep i)) (memberDataNU cn dep bl i).γsd L γw γf h)
    (L₀ : GooseLocalGS etcdDistGF)
    (ht : @ThreadGS.threadBound etcdDistGF L₀.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hA : ErrAny (hG := ⟨G, atCtx L₀⟩) Er)
    (hWalkE : ∀ (lw γil : GName) (γkv : srvApi.KVSNames),
      X04.fresh_callWriter.specErr cn dep bl i (X04.pinInputs a) T Er lw γil γkv (atCtx L₀)) :
    let L := atCtx L₀
    let R := X04.member cn dep bl i (X04.pinInputs a)
    let SdL := memberSdL (G := G) (memberDataNU cn dep bl i).γsd
    let Rc := memberRc (G := G) (memberDataNU cn dep bl i).γsd
    let Rn := memberRn (G := G) (memberWalLoc (memberNameD dep i)) (memberDataNU cn dep bl i).γsd
    letI : GooseLocalGS etcdDistGF := L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
    ∀
    (h0 : zap.Logger.Error.spec (GF := etcdDistGF) (hG := hG))
    (h1 : zap.Error.spec (GF := etcdDistGF) (hG := hG))
    (h2 : zap.Logger.Info.spec (GF := etcdDistGF) (hG := hG))
    (h3 : zap.Logger.Warn.spec (GF := etcdDistGF) (hG := hG))
    (h4 : v2stats.NewServerStats.spec (GF := etcdDistGF) (hG := hG))
    (h5 : membership.RaftCluster.String.spec (GF := etcdDistGF) (hG := hG))
    (h6 : v2stats.NewLeaderStats.spec (GF := etcdDistGF) (hG := hG))
    (h7 : types.ID.String.spec (GF := etcdDistGF) (hG := hG))
    (h8 : bootstrappedRaft.newRaftNode.spec (GF := etcdDistGF) (hG := hG))
    -- (2026-10-27) the node API's node specs, at the cluster's storage model
    (h9 : ∀ γr : SrvRaft, letI := srvStor (GF := etcdDistGF) γr; node.Ready.spec (GF := etcdDistGF) (hG := hG))
    (h10 : ∀ γr : SrvRaft, letI := srvStor (GF := etcdDistGF) γr;
      node.Advance.spec (GF := etcdDistGF) (hG := hG))
    -- (2026-10-30, the repair) `node.Stop` (until then `node.Advance.dynamicSpec`)
    (h10d : ∀ γr : SrvRaft, letI := srvStor (GF := etcdDistGF) γr;
      node.Stop.spec (GF := etcdDistGF) (hG := hG))
    (h11 : ∀ γr : SrvRaft, letI := srvStor (GF := etcdDistGF) γr; node.Tick.spec (GF := etcdDistGF) (hG := hG))
    (h12 : ∀ γr : SrvRaft, letI := srvStor (GF := etcdDistGF) γr;
      node.ReadIndex.spec (GF := etcdDistGF) (hG := hG))
    (h13 : types.URLs.StringSlice.spec (GF := etcdDistGF) (hG := hG))
    (h14 : idutil.NewGenerator.spec (GF := etcdDistGF) (hG := hG))
    (h15 : notify.NewNotifier.spec (GF := etcdDistGF) (hG := hG))
    (h16 : addFeatureGateMetrics.spec (GF := etcdDistGF) (hG := hG))
    (h17 : prometheus.GaugeVec.With.spec (GF := etcdDistGF) (hG := hG))
    (h18 : membership.RaftCluster.SetVersionChangedNotifier.spec (GF := etcdDistGF) (hG := hG))
    (h19 : EtcdServer.Logger.spec (GF := etcdDistGF) (hG := hG))
    (h20 : config.ServerConfig.ReqTimeout.spec (GF := etcdDistGF) (hG := hG))
    (h21 : EtcdServer.FeatureEnabled.spec (GF := etcdDistGF) (hG := hG))
    (h22 : time.Duration.Seconds.spec (GF := etcdDistGF) (hG := hG))
    (h23 : math.Ceil.spec (GF := etcdDistGF) (hG := hG))
    (h24 : lease.NewLessor.specAt (GF := etcdDistGF) (hG := hG))
    (hTP : authSrvTPBuiltHErr Er (GF := etcdDistGF) (hG := hG))
    -- (step 6 of the auth-mode merge) what the uber-applier's contracts with auth on are built from
    (hKit : uberKitM (GF := etcdDistGF) (hG := hG))
    (Hp : mvcc.api.persistent.law (GF := etcdDistGF)) (Hr : mvcc.api.mvccState_reachable.law (GF := etcdDistGF))
    (hsh : mvcc.api.shapes.law (GF := etcdDistGF) (hG := hG))
    (hRS : mvcc.api.mvccReaders_split.law (GF := etcdDistGF))
    (hRevOf : mvcc.api.mvccRevTok_of.law (GF := etcdDistGF))
    (hRevP : mvcc.api.mvccRevTok_persistent.law (GF := etcdDistGF))
    (hCR : mvcc.api.mvccClosed_rest.law (GF := etcdDistGF))
    (h27 : newCorruptionChecker.spec (GF := etcdDistGF) (hG := hG))
    -- (#99 walx, 2026-12-19) `HashStorage()`'s two contracts (the bridge's `answerH`), at the thread bound the
    -- hash storage's read pool needs, which `NewServer`'s own `threadBound GF ≤ backend.rdPoolN` premise gives
    (h28 : ThreadBoundLe etcdDistGF (2 ^ 30) → mvcc.api.watchableStore.HashStorage.answerH (GF := etcdDistGF) (hG := hG))
    (h29 : schema.NewAuthBackend.spec (GF := etcdDistGF) (hG := hG))
    (h31 : v3compactor.New.spec (GF := etcdDistGF) (hG := hG))
    (h32 : EtcdServer.restoreAlarms.specObs (GF := etcdDistGF) (hG := hG))
    (h33 : EtcdServer.NewUberApplier.spec (GF := etcdDistGF) (hG := hG))
    (hLLC : EtcdServer.loadLeaseClaim.spec (GF := etcdDistGF) (hG := hG))
    (h35 : backend.backend.SetTxPostLockInsideApplyHook.spec (GF := etcdDistGF) (hG := hG))
    (h36 : config.ServerConfig.PeerDialTimeout.spec (GF := etcdDistGF) (hG := hG))
    (h37 : membership.RaftCluster.ID.spec (GF := etcdDistGF) (hG := hG))
    -- (prove-ps2-bootstage1, 2026-11-23) the cluster's `Version()`, for `bootOk`'s former `Hclok`/`Hcvm`/`Hisc` rows
    (hRCV : membership.RaftCluster.Version.spec (GF := etcdDistGF) (hG := hG))
    (h38 : rafthttp.Transport.Start.specErrT T Er (GF := etcdDistGF) (hG := hG))
    (h39 : rafthttp.Transport.AddRemote.spec (GF := etcdDistGF) (hG := hG))
    (h41 : rafthttp.Transport.AddPeer.spec (GF := etcdDistGF) (hG := hG))
    (hPeerStop : rafthttp.peer.stop.spec (GF := etcdDistGF) (hG := hG))
    (hRemoteStop : rafthttp.remote.stop.spec (GF := etcdDistGF) (hG := hG))
    (h42 : mvcc.api.watchableStore.Close.spec (GF := etcdDistGF) (hG := hG))
    (h46 : schema.bucket.ID.spec (GF := etcdDistGF) (hG := hG))
    (h47 : schema.bucket.Name.spec (GF := etcdDistGF) (hG := hG))
    (h48 : schema.bucket.IsSafeRangeBucket.spec (GF := etcdDistGF) (hG := hG))
    (h49 : lease.lessor.GetLease.spec (GF := etcdDistGF) (hG := hG))
    (h50 : lease.lessor.Attach.spec (GF := etcdDistGF) (hG := hG))
    (h51 : lease.lessor.Detach.spec (GF := etcdDistGF) (hG := hG))
    (h52 : lease.lessor.SetRangeDeleter.spec (GF := etcdDistGF) (hG := hG))
    (h53 : lease.lessor.Lookup.spec (GF := etcdDistGF) (hG := hG))
    (h54 : lease.lessor.Grant.specDomain (GF := etcdDistGF) (hG := hG))
    (h55 : lease.lessor.Checkpoint.spec (GF := etcdDistGF) (hG := hG))
    (h56 : lease.Lease.TTL.spec (GF := etcdDistGF) (hG := hG))
    (h57 : lease.lessor.Promote.spec (GF := etcdDistGF) (hG := hG))
    (h58 : lease.lessor.Demote.spec (GF := etcdDistGF) (hG := hG))
    (h59 : lease.lessor.ExpiredLeasesC.spec (GF := etcdDistGF) (hG := hG))
    (h60 : backend.backend.ConcurrentReadTx.spec (GF := etcdDistGF) (hG := hG))
    (h61 : backend.backend.ReadTx.spec (GF := etcdDistGF) (hG := hG))
    (h62 : backend.backend.BatchTx.spec (GF := etcdDistGF) (hG := hG))
    (h63 : backend.backend.ForceCommit.spec (GF := etcdDistGF) (hG := hG))
    (h64 : backend.backend.Size.spec (GF := etcdDistGF) (hG := hG))
    (h65 : backend.backend.SizeInUse.spec (GF := etcdDistGF) (hG := hG))
    (h66 : backend.concurrentReadTx.RLock.spec (GF := etcdDistGF) (hG := hG))
    (h67 : backend.concurrentReadTx.RUnlock.spec (GF := etcdDistGF) (hG := hG))
    (h68 : backend.concurrentReadTx.UnsafeRange.spec (GF := etcdDistGF) (hG := hG))
    (h69 : backend.readTx.RLock.spec (GF := etcdDistGF) (hG := hG))
    (h70 : backend.readTx.RUnlock.spec (GF := etcdDistGF) (hG := hG))
    (h71 : backend.readTx.UnsafeRange.spec (GF := etcdDistGF) (hG := hG))
    (h72 : backend.batchTxBuffered.LockInsideApply.spec (GF := etcdDistGF) (hG := hG))
    (h73 : backend.batchTxBuffered.LockOutsideApply.spec (GF := etcdDistGF) (hG := hG))
    (h74 : backend.batchTxBuffered.UnsafeSeqPut.spec (GF := etcdDistGF) (hG := hG))
    (h75 : backend.batchTxBuffered.Unlock.spec (GF := etcdDistGF) (hG := hG))
    (h76 : backend.batchTxBuffered.UnsafeRange.spec (GF := etcdDistGF) (hG := hG))
    (h77 : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := etcdDistGF) (hG := hG))
    (h78 : ∀ γr : SrvRaft, letI := srvStor (GF := etcdDistGF) γr;
      node.Propose.spec (GF := etcdDistGF) (hG := hG))
    (h79 : EtcdServer.MemberID.spec (GF := etcdDistGF) (hG := hG))
    (h80 : EtcdServer.Leader.spec (GF := etcdDistGF) (hG := hG))
    (h81 : EtcdServer.Term.spec (GF := etcdDistGF) (hG := hG))
    (h82 : EtcdServer.ForceSnapshot.spec (GF := etcdDistGF) (hG := hG))
    (h83 : consistentIndex.ConsistentIndex.spec (GF := etcdDistGF) (hG := hG))
    (h84 : EtcdServer.ClusterVersion.spec (GF := etcdDistGF) (hG := hG))
    (h85 : MemoryStorage.Snapshot.spec (GF := etcdDistGF) (hG := hG))
    (h86 : ∀ γr : SrvRaft, letI := srvStor (GF := etcdDistGF) γr;
      node.ApplyConfChange.spec (GF := etcdDistGF) (hG := hG))
    -- (2026-10-30, the repair) the fresh `MemoryStorage`'s methods `StartNode`'s `bootStorage` runs
    -- (`srvMem_bootStorage`; until then `node.ApplyConfChange.dynamicSpec`)
    (h86d : MemoryStorage.InitialState.spec (GF := etcdDistGF) (hG := hG))
    (h86e : MemoryStorage.LastIndex.spec (GF := etcdDistGF) (hG := hG))
    (h86f : MemoryStorage.FirstIndex.spec (GF := etcdDistGF) (hG := hG))
    (h86g : MemoryStorage.Term.spec (GF := etcdDistGF) (hG := hG))
    (h86h : MemoryStorage.Entries.spec (GF := etcdDistGF) (hG := hG))
    -- (D21 M2) the inbound path: raft's `Step` and reports, the server's `Process` and co.
    (h87 : ∀ γr : SrvRaft, letI := srvStor (GF := etcdDistGF) γr; node.Step.spec (GF := etcdDistGF) (hG := hG))
    (h88 : ∀ γr : SrvRaft, letI := srvStor (GF := etcdDistGF) γr;
      node.ReportUnreachable.spec (GF := etcdDistGF) (hG := hG))
    (h89 : ∀ γr : SrvRaft, letI := srvStor (GF := etcdDistGF) γr;
      node.ReportSnapshot.spec (GF := etcdDistGF) (hG := hG))
    (h90 : EtcdServer.Process.spec (GF := etcdDistGF) (hG := hG))
    (h91 : EtcdServer.IsIDRemoved.spec (GF := etcdDistGF) (hG := hG))
    (h92 : EtcdServer.ReportUnreachable.spec (GF := etcdDistGF) (hG := hG))
    (h93 : EtcdServer.ReportSnapshot.spec (GF := etcdDistGF) (hG := hG))
    -- (leases T3, 2026-10-25) the backend's delete, for the lessor's in the store's contract
    (h94 : backend.batchTxBuffered.UnsafeDelete.spec (GF := etcdDistGF) (hG := hG))
    -- (the lease-revoke plan, 2026-10-31) the lessor's `Revoke`, for `isApplyLessor`'s clause
    (h95 : lease.lessor.Revoke.specDomain (GF := etcdDistGF) (hG := hG))
    -- (2026-11-01, J8a-5) the alarm store's `Get` with no alarm, for the uber-applier's construction
    (hAG : v3alarm.AlarmStore.Get.spec (GF := etcdDistGF) (hG := hG))
    -- (R-D1, 2026-11-04) the error paths' `b.Close()` (until then `bootOk`'s `#Hclose`)
    (hBSC : bootstrappedServer.Close.spec (GF := etcdDistGF) (hG := hG))
    -- (M2) the compacting store's backend contract's specs, and the compactor's run precondition's (the
    -- server's `Rev` and `Compact`, `CompactEnv.lean`); unconditional since the `cmp` removal's Stage B′
    (hLSR : backend.backend.LockForSafeRangeDelete.spec (GF := etcdDistGF) (hG := hG))
    (hUSR : backend.backend.UnlockForSafeRangeDelete.spec (GF := etcdDistGF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := etcdDistGF) (hG := hG))
    (hCmpS : EtcdServer.Compact.spec (GF := etcdDistGF) (hG := hG))
    -- (the import tiers, 2026-11-18) the node's start composed over raft's linked results
    (hNodeStart : raftNode_of_StartNode.law (GF := etcdDistGF) (hG := hG))
    -- (keepfix (c), sub-goal 1; pending until the bootlaw merge) `bootstrap`'s contract's `srvTermPos`
    (hTermPos : srvTermPos_of_cluster.law (GF := etcdDistGF))
    -- (cluster-writers, 2026-12-08) the cluster's remaining apply rows, proved (until then `bootOk`'s `Hisc`)
    (hClR : clusterRestLaw.spec (GF := etcdDistGF) (hG := hG))
    -- (2026-12-11) `Members()` of the apply thread's members (the AddPeer loop; `members_wp_dir`)
    (hMem : membership.RaftCluster.Members.specMem (GF := etcdDistGF) (hG := hG))
    (hBSCM : bootstrappedServer.Close.specTag (GF := etcdDistGF) (hG := hG))
    (hLend : Perennial.EtcdGrove.etcd_dist.Skel.codeR_lend.law R SdL Rc Rn L),
    ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
      (id : w64) (ctxs : List (List w8)) (ρ : ReqNames) (E₀ : apply.AEnv etcdDistGF) (N : Nat)
      (Φs : w64 → w64 → List w8 → GName → IProp etcdDistGF)
      (γn : NetNames etcdDistGF) (dir : w64 → List GoString)
      (γd : GName)
      (m : lease.Mode)
      -- (F7 step 2) the member's lessor name, the caller's
      (γl : GName)
      -- (#50 F7 S2, P-A1) the member's auth names, the caller's
      (γa : auth.AuthNames)
      -- (G2) the skeleton's names: the unborn stores, the member invariant's, the fresh cell's and the code's tokens,
      -- the vacancy's arm, the boot share's data state
      (γw γds γc γmt γma γh γp γcl γst γil : GName) (x : CrashNames) (dd0 : Perennial.EtcdGrove.etcd_dist.Skel.DA)
      -- (I-S, I-W; W45 Addendum 7, P1.b′) the server's own-snapshot hook (`RNNames.sdo`, `newRaftNode`'s `sdO`), the
      -- caller's: the seam's `K.Sd` at the floor the data store pinned
      (Sd : w64 → IProp etcdDistGF)
      -- (I-S, I-W; WAL lead 17, ledger "W02's `hWh`: P1 fails …", A) the floor the data store pinned: `Sd` is the lend's
      -- hook at it, and raft's lend's receipt `Rc` names it (the fresh keep's handover reads the WAL store's records at it)
      (γf : GName),
    let KPin := X04.memberPinnedSeam cn dep bl i π a L γw γds γf
    Sd = SdL L γf →
    id ≠ W64 0 →
    ρ.rd.raft = ⟨γ, [], W64 0⟩ →
    γ = { (memberDataNU cn dep bl i).γ with reg := γ.reg } →
    γ.rule = srvRule (W64 0) γ.boot →
    (clusterNoSnap γ.cl → 2 ^ 48 ≤ uint.Z cfg.SnapshotCatchUpEntries') →
    ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain true false false →
    ρ.rd.kv.log0 = [[], []] →
    mvcc.batchLimitOk cfg.CompactionBatchLimit' →
    v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes') →
    v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps') →
    v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' ρ.rd.kv.cret →
    E₀.Nx = srvApi.kvNx ρ.rd →
    threadBound etcdDistGF ≤ backend.rdPoolN →
    receiptBound etcdDistGF ≤ 2 ^ 48 → receiptBound etcdDistGF ≤ N + 1 →
    γ.boot.length ≤ 2 ^ 60 →
    ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) → Φs ρ.ids.pfx = srvFloorFact E₀ →
    (∃ p : Loc, p ≠ null ∧ cfg.ServerFeatureGate' = interface.mkOk
      (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #p) →
    netDirOk dir →
    peerURLsDir dir id U.peer →
    etcdURLsFit U.peer → etcdURLsFit U.client → cfg.Name'.length < 2 ^ 20 →
    raftNode.bootCfg cfg → lease.minTTLCfg ρ.rd.kv.lt.D ρ.rd.kv.lt.mt cfg → rafthttp.bootCfg dir γ.vs →
    cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧ uint.Z cfg.TokenTTL' < 2 ^ 32 →
    lease.bootCfg (GF := etcdDistGF) ρ.rd.kv.lm m ρ.rd.kv.au →
    bootCfgOk cfg → bootCfgFresh cfg U → N + 7 + bootWB ≤ backend.wbInit →
    R.cl = γ.cl → R.id = id →
    R.cfgOk cfg → R.dataNamesOk L γ.cl N γn.N.img γd → Perennial.EtcdGrove.etcd_dist.Skel.bootFreshOk cfg U γ → id = bootGo.id cfg U → ctxs = bootGo.ctxs U cfg.InitialClusterToken' →
    dir = bootGo.dir U cfg.InitialClusterToken' →
    memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken' → T cfg.PeerTLSInfo' →
    letI : MemStorReg etcdDistGF := ⟨γ.reg⟩
    {{ "#Hbnet" ∷ (∃ H : http.HttpNet etcdDistGF, bootNetOk H cfg U) ∗ -- (#50 F7 S2, P-A1; no-mode N3 m5a: every server) `γa`'s fresh authorities (`srvAuthNamesFresh`)
        "Hγa" ∷ srvAuthNamesFresh γa ∗
        -- (F7 step 2) half of `γl`'s ghost map authority at `∅` and the slot holding the other half
        "Hlslot" ∷ (ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl) ∗
        "#Hpkg" ∷ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        "Htok" ∷ threadTok ∗
        "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
        "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
        -- (G2) `codeFresh`'s pieces (the unborn stores, the member invariant, the boot share, the fresh cell, the code's tokens)
        "Hws" ∷ (R.FW L).walProbeU γw ∗ "Hds" ∷ (R.FD L).isDataStoreU γds ∗
        "#Hmi" ∷ Perennial.EtcdGrove.etcd_dist.Skel.memberInvU R.K
          (Perennial.EtcdGrove.etcd_dist.Skel.RHf (G := hG.goose_globalGS) R L γw γp γst) (R.WH L γw) (R.U L γw) ((R.FD L).preFinU γds) R.cl R.id γw γds γc γmt γma ∗
        "Hbpre" ∷ Perennial.EtcdGrove.etcd_dist.Skel.bootPreU γds γc dd0 ∗
        "#Hcell" ∷ Perennial.EtcdGrove.etcd_dist.Skel.freshCell (G := hG.goose_globalGS) R L γw γds γma γh γp γcl γst ∗
        "Hth" ∷ token (GF := etcdDistGF) γh ∗ "Hts" ∷ token (GF := etcdDistGF) γst ∗
        "#HpinF" ∷ bornPinD γds γf ∗ "#HrowsF" ∷ □ R.rows L ∗
        "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
        "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := etcdDistGF)⌝ ∗
        "#Hcfgro" ∷ bootCfgRO cfg U ∗ "Hrauth" ∷ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        -- (d4-hsc core) raft's boot token and the vacancy armed at the kit's arm (`compK` `.fresh`'s); raft's durable
        -- state and the WAL's history are lent (`rnFreshLendK`), made from `bootstrap`'s extra post
        "Hnboot" ∷ (nodeBoot γ.cl srvClusterN γ.vs ctxs id ∗ nodeVacantA γ.cl id x) ∗
        "#Hsrl" ∷ srvRaftLogInv ρ.rd.raft ∗
        "#Hidc" ∷ idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
        "#Hpfxi" ∷ idPfxInv ρ.ids.gen ρ.ids.pfx ∗
        "#Hidk" ∷ idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ "#HNZ0" ∷ idNoZero ρ.ids ∗
        "#Hpmint" ∷ srvPropMint ρ.rd.raft ρ.ids ∗ "#Hrdctx" ∷ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
        "Hids" ∷ idShare ρ.ids ∗
        "Hwtok" ∷ idWaitTok ρ.ids ∗
        "Hspw" ∷ (⌜ρ.rd.kv.lm = .revocable⌝ -∗
          ∃ b, spLive ρ.rd.raft ρ.rd.kv id b (memberDataNU cn dep bl i).γr 0) ∗
        "Hkvs" ∷ srvApi.newServerStoreFreshA E₀.γs ∗
        "Hcok" ∷ ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗
        "Hrev" ∷ ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
        "Hrd" ∷ srvReadNamesFreshNK ρ.rd ∗
        "Hlw" ∷ srvLateFresh ρ ∗
        "HilFlag" ∷ dghostVar γil (DFrac.own 1) false ∗
        "#Hkvinv" ∷ kvInv ρ.rd.raft ρ.rd.kv ∗
        "#Hnet" ∷ netHttpOk γn id ∗ "#Hpao" ∷ peerAddrsOk γn ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
        "%Hsloc" ∷ ⌜γ.snapLoc id = some γd⌝ ∗
        -- (I-S, I-W; ledger "the fresh core starts raft at the seam's snapshot hook") the received-snapshot row at the
        -- seam's hook `Sd` (`NodeStartSpec`'s `#Hsdr`, `seamRecvRow`), from receipt 0 and the opened data store, which
        -- it gives back
        "#Hsdr" ∷ □ (Perennial.EtcdGrove.etcd_dist.Skel.snapAvailR (GF := etcdDistGF) γma 0 -∗ (R.FD L).isDataStoreO γds -∗
          (R.FD L).isDataStoreO γds ∗
          □ (∀ j : w64, □ (∀ γd' : GName, ⌜γ.snapLoc id = some γd'⌝ -∗ snapSaved γd' j) -∗
            £ 1 -∗ |NC={⊤}=> □ Sd j)) ∗
        "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
        "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
        "#Hcci" ∷ context.isClosedchanInit }}
      (App (Val (@! NewServer)) (Val #cfg))
    {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err); (
        (⌜srv = null⌝ ∗ Er err ∗ threadTok) ∨
        ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
          ∃ (gBoot : GName) (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp etcdDistGF) (E : apply.AEnv etcdDistGF)
            (γrn : RNNames etcdDistGF) (b : GoInterface) (γk : GName) (τ : SrvTr etcdDistGF) (i0 : Fs.Ino) (h : WalH etcdDistGF) (p key : GName),
            ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧ mvcc.api.mvccLeases E.γ = γl ∧
              γrn.wal.h = h ∧ γrn.id = id⌝ ∗
            dghostVar γil DFrac.discard true ∗
            (KPin γA p).Qo γrn ∗ (KPin γA p).Qs i0 h ∗
            srvServePooled srv E ∗ srvWatchBuilt srv E ∗ etcd_dist.server.srvLiveDf srv E ∗
            backend.SnapshotPipe.snapshotReady γ E ∗
            srvBuiltRCL (some (X04.memberPinModeFor cn dep bl i π a L γw γds γf none γA p srv γrn.commit0 key
              (X04.pinSlot L cn dep bl i γds γf key))) (.on γa) srv γA ci TM E ρ ρ.rd ρ.rd.raft.raft.boot.length
              (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk) true)
              γrn b (W64 0) (W64 0) (W64 0) bootKVOn N (rnWalTokLK γrn (srvRAddr srv))
              (crLink ρ.rd ρ.lw ρ.rd.raft.raft.boot.length γil)
              (srvPrI ρ.rd ρ.rd.raft.raft.boot.length γA.ph.ls) (some (1 : Qp).half.half)
              (crFreshTMt ρ.lw (fun _ _ => iprop(True)) (fun _ _ _ => iprop(True)) ρ.rd.raft.raft.cl none)
              (hookWithNames γA (crHookAt (freshCITriple ρ.lw) (1 : Qp).half.half))
              (ciSavedFreshAt gBoot ρ.lw ρ.rd.raft.raft.cl)
              (crRestartMSt gBoot ρ.rd ρ.lw γil ρ.rd.raft.raft.boot.length (freshBootSeed gBoot ρ.lw)
                ρ.rd.raft.raft.cl γA γrn)
              crRestartChan (crRestartRow p ρ.lw backend.backend.wp_Snapshot).be
              (crFreshTMht ρ.lw (fun _ _ => iprop(True)) (fun _ _ _ => iprop(True)) ρ.rd.raft.raft.cl none) ∗
            srvServeBuilt srv E cfg ∗
            srvSVRes srv E ∗
            srvMonitorCfg srv cfg ∗
            -- (#99 boot5) what the corruption checks take (`srvCorruptRaw`)
            srvCorruptRaw srv E dir ∗
            srvReadyCloser srv E ∗
            srvNetMember γn srv id τ ∗ srvTrTok γn τ ∗
            srvServeSlots γn τ ∗
            lease.srvInv srv E m ∗
          □ (⌜m = .revocable⌝ -∗ etcd_dist.server.memberTag E ρ.rd) ∗
            srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
            □ srvAuthStoreOn srv E.authMode E.RD ∗ tokRegistry ρ.rd.raft γa.tok ∗ srvRootAuth srv γa ∗
            srvStop.keepL srv cfg E γrn γk (KPin γA p).RD) }} := by
  intro L R SdL Rc Rn
  have hL : L.goose_go_local_context = lctx := rfl
  letI : GooseLocalGS etcdDistGF := L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h10d h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 hTP hKit Hp
    Hr hsh hRS hRevOf hRevP hCR h27 h28 h29 h31 h32 h33 hLLC h35 h36 h37 hRCV h38 h39 h41 hPeerStop hRemoteStop
    h42 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71
    h72 h73 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84 h85 h86 h86d h86e h86f h86g h86h h87 h88 h89 h90 h91 h92
    h93 h94 h95 hAG hBSC hLSR hUSR hUP hCmpS hNodeStart hTermPos hClR hMem hBSCM hLend
  haveI := Hp.1
  haveI : ∀ e, Persistent (Er e) := hA.pers
  intro cfg U γ id ctxs ρ E₀ N Φs γn dir γd m γl γa γw γds γc γmt γma γh γp γcl γst γil x dd0 Sd γf KPin HSdL Hidnz HρRaft HregPin Hrule Hscum Hc0 Hch0 Hlog0 Hcbl Hmrb Hmto Hcb HNx0
    Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC HnmF Hrnc Hmtc Hdirs Hauthcfg Hlbc Hbco Hbcf Hbwb HRcl HRid Hcfg0 Hdn0 HbFok Hid0 Hctx0 Hdir0 Hmem0 HT
  -- (2026-11-04, the lease-expiry plan's Part C) what the construction takes of the lease slot
  have Hslg : ∃ m' : lease.Mode, lease.runCfg (GF := etcdDistGF) ρ.rd.kv.lm m' := ⟨m, lease.bootCfg_run Hlbc⟩
  replace Hbnd : threadBound etcdDistGF ≤ 2 ^ 28 := Hbnd
  -- (srvloops2, 2026-11-21) `tickMu`'s pool of reader slots (the installer's)
  have HtickB : threadBound etcdDistGF ≤ 2 ^ 29 := by omega
  letI : MemStorReg etcdDistGF := ⟨γ.reg⟩
  wp_start
  imod machineClockLb_min with #Hmclk
  iNamed Hpre
  -- (D19r (C)) the raft status's mutex, from the package's facts
  ihave #Hrs : rnRaftStatusOk (GF := etcdDistGF) $$ []
  · ihave Hsi0 : (srvInit : IProp etcdDistGF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    iunfold srvInit at Hsi0
    icases Hsi0 with ⟨⟨-, -, -, -, -, -, -, #HRS⟩, -⟩
    iunfold rnRaftStatusOk
    iexact HRS
  -- (D19r (D)) `closec` closed, from `pkg/wait`'s facts
  ihave #Hwci : waitClosecInit (GF := etcdDistGF) $$ []
  · iapply waitClosecInit_of_pkg
    iPkgInit
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave #Hzpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  -- (G2) the server's late slot: half as the boot part of the server's link `srvLink γ ρ.lw`
  iunfold srvLateFresh at Hlw
  ihave ⟨HlwB, HlwK⟩ := dghostVar_halves ρ.lw (none : Option SrvLate) $$ Hlw
  ihave ⟨HilB, HilK⟩ := dghostVar_halves γil false $$ HilFlag
  -- (keepfix (c)) the contract's `srvTermPos γ.cl`, from the server's raft names (`srvRaftLogInv`)
  ihave #Htp : srvTermPos (GF := etcdDistGF) γ.cl $$ []
  · iapply (srvRaftLogInv_termPos hTermPos ⟨γ, [], W64 0⟩)
    rw [← HρRaft]; iexact Hsrl
  haveI : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨HtickB⟩
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by omega⟩
  let kF := ρ.rd.raft.raft.boot.length
  let LkF := crLink (GF := etcdDistGF) ρ.rd ρ.lw kF γil
  let IrF := fun _ : backend.BNames => (iprop(True) : IProp etcdDistGF)
  let QF := fun (_ : backend.BNames) (_ : w64) => (iprop(True) : IProp etcdDistGF)
  let C := memberDataNU cn dep bl i
  have hra : ρ.rd.raft = ⟨{ C.γ with reg := ρ.rd.raft.raft.reg }, [], W64 0⟩ := by
    rw [HρRaft]
    exact congrArg (fun z => (⟨z, [], W64 0⟩ : ServerRaftNames)) HregPin
  ihave %hmtF := kvInv_mt ρ.rd.raft ρ.rd.kv $$ Hkvinv
  have hkvF : kvPin C.γ ρ.rd.kv :=
    ⟨Hc0, Hch0, Hlog0, hmtF.trans (by rw [hra])⟩
  have hclF : (R.FD L).cl = γ.cl := Hdn0.1.symm
  have hWalk := hWalkE ρ.lw γil E₀.γs
    cfg U γ N ρ.rd kF IrF γw γds γc γmt γma γp γst dd0 hra hkvF Hcfg0 hclF HbFok HT
  ihave HLB : LkF.B $$ [HlwB HilB]
  · simp only [LkF, crLink, writerLink, writeLink, revisionLink, srvLink_B, ilTLink]
    iframe HlwB HilB
  wp_apply hWalk $$ [Htok Hws Hds Hbpre Hrauth HLB HlwK] as %b %err Hpost
  · iframe Htok Hzlg Hvoff Hcfgro Hrauth Htp Hbnet Hsrl
    iframe HLB HlwK Hws Hds Hmi Hbpre
    isplitr
    · ipureintro; exact ⟨Hbco, Hbcf, Hbwb, Hdisk.1, Hdisk.2⟩
    isplitr
    · iright; iexact Hfg
    iintro %_; itrivial

  icases Hpost with ⟨Htok, Hb⟩
  icases Hb with (#HerrE | ⟨%Herr, HbK⟩)
  · -- `bootstrap` failed
    ihave %Herr := hA.ne err $$ HerrE
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    wp_auto
    wp_apply h1 as %f -
    wp_apply wp_slice_literal (l := [f])
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply h0
    · iexact Hzlg
    iapply HΦ
    ileft
    iframe Htok HerrE
    ipureintro; rfl
  subst Herr
  icases HbK with ⟨%gr, HcoldPub, HlwPub, %bs, %sto, %bw, %bc, %bv, %bkl, %wh, %ss, %beF,
    Hb, Hsto, Hbw, Hbc, Hbv, %Hrec, #Hprt, Hrr, Hcr, HclBe, Hfin, HkD, Hwalk, Hsn,
    #Hss, Hwh, HwA, #H0⟩
  obtain ⟨Hbkl, HwrecF, Hssq, hok⟩ := Hrec
  obtain ⟨-, -, HwF, -⟩ := HwrecF
  subst bkl ss wh
  let cid := bootGo.cid U cfg.InitialClusterToken'
  let cid0 := cid
  let ps := bootGo.ps U cfg.InitialClusterToken'
  let rms : List Loc := []
  have Hrms0 : rms = [] := rfl
  iapply (wp_notCrashed_acc _ _ rfl)
  iintro Hnc
  have hWl := X04.fresh_walRows cn dep bl i (X04.pinInputs a) L hL
  isimp only [← Hid0] at HwA
  ihave HwhR : (R.FW L).walHandleU γw bw.w' $$ [Hwh]
  · iExactEq Hwh; rfl
  imod (hWl cfg id cid γw bw.w' Hcfg0) $$ Hnc HwhR HwA with
    ⟨Hnc, %hw, Hwal, Harea, HWL, HhoW, HkA⟩
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  ihave Hwarea : iprop(∃ qp, walAreaHeld hw.toWalA qp) $$ [Harea]
  · iexists (1 : Qp); iexact Harea
  ihave HkW : iprop(∃ hl : Loc, (R.FW L).walHandleHoU γw hl) $$ [HhoW]
  · iexists bw.w'; iexact HhoW
  iunfold freshWalkRows at Hwalk
  isimp only [↓reduceIte] at Hwalk
  icases Hwalk with ⟨%γt, %g, %γo, %i0, %rF, %γcD, %ρw, %γA, %gBoot, %bk, %cil, %d,
    %D0, %gic, %gout, %Hk, #Hpin, %hgn, #Hstore, Hph, HcloseG, #HmoveCell, HtmpDf, Hlwh, #Hseal, #Hbk,
    %hpF, Hrows, Hck, HrDirs, %HHk, Hticket, #HBSg, #HSCg, Hleft, Hreserve, Hhook,
    HrboF, HrdF, HdlF, #Hhv0, HsrF, HclaimF, HnOk0, #Hrel⟩
  icases Hticket with ⟨Hticket, Hsnapshot⟩
  obtain ⟨HnullF, HdataF⟩ := hpF
  let D := bootGo.withMemBkts D0
  obtain ⟨hm0, hrk0, HD, HDr, HmEmpty⟩ := bootBackendData_withMemBkts γA d D0 HdataF
  have Hm0 : metaIs D γA.m0 ∧ metaRaftTermOf D = γA.rk0 := ⟨hm0, hrk0⟩
  let PrF := freshRestPr (GF := etcdDistGF) ρ.rd kF γA.ph.ls ρ.lw gr
  let TMF := freshClaimRow γ.cl none ρ.lw IrF QF
  let TMhF := heldClaimRow (freshRtMeta γ.cl none ρ.lw) ρ.lw IrF QF
  let Pk := batchLockInv γA (TMF γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))
  let Pkh := batchLockInv γA (TMhF γA γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))
  let Gate := openingGate (GF := etcdDistGF) 2 g.γb γA
  have hclRows : γ.cl = (memberClD cn dep bl).γ.cl := Hdn0.1
  have hNF : N = 2^48 - 1 := Hdn0.2.1
  have hFD : R.FD L = FDB C (X04.image cn dep bl) X04.sameImage
      ⟨(memberClD cn dep bl).γ.cl, 2^48 - 1⟩ L (X04.seamLbStar cn dep i L) := rfl
  iunfold finB at Hfin
  icases Hfin with ⟨HfinShot, %bk0, #Hbk0, %hbeF⟩
  icombine Hbk Hbk0 gives %hbk
  have heq : bk = bk0 := hbk
  subst bk0
  ihave HkDO : isDataStoreOB C (X04.image cn dep bl) X04.sameImage L γds
      (X04.seamLbStar cn dep i L) $$ [HkD]
  · iExactEq HkD; rfl
  iunfold isDataStoreOB at HkDO
  icases HkDO with ⟨%γt2, %g2, #Hpin2, %hgn2, -, #Hsi⟩
  ihave %heqf := bornPinD_agree γds γt γt2 $$ Hpin Hpin2
  subst γt2
  ihave HkD : (R.FD L).isDataStoreO γds $$ []
  · simp only [hFD, FDB]
    iunfold isDataStoreOB
    iexists γt, g
    iframe Hpin Hstore Hsi
    ipureintro; exact hgn
  ihave #Hsdir : snapDirInvL (config.snapDirOf cfg.DataDir') γd γn.N.img
      ((R.FD L).Rm γds γt) $$ []
  · have hdd : C.dd = cfg.DataDir' := Hcfg0.1.symm
    rw [← hdd, Hdn0.2.2.1, Hdn0.2.2.2]
    iExactEq Hsi; rfl
  generalize hRmD : (R.FD L).Rm γds γt = RmD
  ihave #HGall := openingGate_release 2 g.γb γA $$ Hrel
  ihave Hclose := bkCloseBG_release L Gate sto.backend' d.γB $$ [$HcloseG $HGall]
  iunfold bkCloseB at Hclose
  icases Hclose with ⟨%bkX, %PX, %WX, %PkX, %PrX, %beX, %tX, #HbkX, %HbeX, #HBX, #HSCX, HoF⟩
  iunfold bootBackendRowsQGTM at Hrows
  iNamed Hrows
  icases Hpath with ⟨#Hcmt, Hpath⟩
  ihave #Hcons := gatedLink_release 2 γA TRow.triv (writeLink (revisionLink ρ.rd ρ.lw))
    ρ.rd kF γil g.γb $$ Hcons Hrel
  icases Hbh with ⟨%lghF, #HbhG⟩
  ihave #Hbh : iprop(∃ lgh : Loc, storage.isBackendHooks bk.beHooks'
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #cil⟩ lgh) $$ []
  · iexists lghF
    iapply storage.isBackendHooksG_release (monoNatLbOwn g.γb 2) bk.beHooks' _ lghF $$ HbhG []
    imodintro; iexact Hrel
  have hptr : d.be = beF := go.intoVal_inj ((interface_mkOk_inj _ _ _ _).1 (Hbe.1.symm.trans hbeF)).2
  subst beF
  have hpc : (⟨(memberClD cn dep bl).γ.cl, 2^48 - 1⟩ : BackendPU etcdDistGF).cl = γ.cl := hclRows.symm
  have hcn : cn.γ.cl = γ.cl := hclRows.symm
  try isimp only [hcn, hpc, ← hclRows] at HisCI
  try isimp only [hcn, hpc, ← hclRows] at HmetaSnap
  try isimp only [hcn, hpc, ← hclRows] at Hsnapshot
  try isimp only [hcn, hpc, ← hclRows] at HBSg
  try isimp only [hcn, hpc, ← hclRows] at HSCg
  try isimp only [hcn, hpc, ← hclRows] at Hreserve
  try isimp only [hcn, hpc, ← hclRows] at Hcmt
  ihave #HBS := backend.isBackendSG_release Gate d.γB d.P (mvcc.api.mvccW d.gx)
    Pk Pkh iprop(True) d.be PrF Hk $$ HBSg HGall
  ihave #HSC := backend.isStopChansMG_release Gate d.γB d.P (mvcc.api.mvccW d.gx)
    Pk d.be (some i0) PrF $$ HSCg HGall
  ihave #HB := backend.isBackendS_isBackend d.γB d.P _ _ _ _ d.be _ $$ HBS
  iunfold bootRaftRows at Hrr
  icases Hrr with ⟨HrbF, %HvsF, %hlogF⟩
  iunfold bootRaftBuilt at HrbF
  iNamed HrbF
  obtain ⟨hcfgF, hhbF, hlgF, hidF⟩ := Hraft
  obtain ⟨-, hndF, hnzF, hinF⟩ := hok
  have Hrid : cv.ID' = id := hidF.trans Hid0.symm
  have Hrmem : cv.ID' ∈ ps := by rw [hidF]; exact hinF
  iunfold bootClusterRows at Hcr
  iNamed Hcr
  obtain ⟨Hnid, HrmF⟩ := Hbc
  have Hid : bc.nodeID' = id := Hnid.trans Hid0.symm
  ihave #Hrms : bc.remotes' ↦*□ rms $$ []
  · rw [HrmF]; iapply ownSlice_nil
  ihave #Hrmsi : iprop([∗list] m ∈ rms, memberRO dir m) $$ []
  · iapply BigSepL.bigSepL_nil.2; itrivial
  isimp only [← Hmem0] at Hmembers HclBe Hmem
  isimp only [← Hdir0] at Hmembers Hrcd
  isimp only [← Hctx0] at Hctx

  -- (G2) the backend record's field is read-only (`bootOkKP`): its fields, for the loads below
  ihave #HbkF := Hbk
  iStructNamedSuffix HbkF "K"
  -- (prove-ps2-bootstage1, 2026-11-23, #34 stage 1) the cluster's contracts `bootOk` held as trusted
  -- rows until then, proved of its lock (`Hrc`, with the version slot) and its id (`Hcid`)
  ihave #Hpmem0 : isPkgInit (PROP := IProp etcdDistGF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Hclok := clusterOk_of hRCV bc.cl' $$ []
  · iframe #
  ihave #Hcvm := clusterVersionMono_ex hRCV bc.cl' Hclnn $$ []
  · iframe #
  -- (premise fixes 5) the Key bucket's size bound, proved (until then `bootOk`'s `#Hsz`)
  ihave #Hsz := mvcc.keySized_at (GF := etcdDistGF) d.P
  icases wal.bootOkL_elim _ _ _ _ _ $$ Hwal with ⟨%Hhw, Hwalo, Hwmeta, Hwpurge, %HwDir, %Hwgeo⟩
  icases Hwmeta with #Hwmeta
  -- `bootOk` names two rows `Hmeta`: the storage's hard state, and the backend's
  irename : (memStorMeta bv.storage' γs (HardStateM.mk (W64 0) (W64 0) (W64 0)) : IProp etcdDistGF) =>
    Hmsmeta
  -- (2026-11-01, "bootOk's boot metadata") the fresh file's meta keys: `γA.m0 = (0, 0)`, no
  -- compaction recorded, the apply thread at `0`
  replace Hci : bk.ci' = ciIface cil ∧ γA.m0 = (W64 0, W64 0) := ⟨Hci, m0_of_metaEmpty HmEmpty Hm0.1⟩
  have HnoCmp : mvcc.noCmpData D := noCmpData_of_metaEmpty HmEmpty
  isimp only [Hci.2] at Hthr
  iStructNamed Hbc
  -- (WAL lead 11) three credits: raft's lend's (the mark's crash token) and the fresh keep's handover's two (`Hho`:
  -- the member invariant, raft's lender)
  wp_auto_lc 3
  ihave #Hmpkg : isPkgInit (PROP := IProp etcdDistGF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Hspkg : isPkgInit (PROP := IProp etcdDistGF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v2stats $$ []
  · iPkgInit
  ihave #Htpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  wp_apply h2
  · iexact Hzlg
  -- (2026-12-28) the cluster's members, for `String`: the directory's, at most `peersMax`
  icases Hmem with ⟨Hmem, Hvt⟩
  wp_apply h5 $$ [Hmem] as %cls Hmem
  · isplitr
    · iexact Hrc
    isplitr
    · iexact Hcid
    isplitl [Hmem]
    · iexact Hmem
    icases Hmembers with %Hmd5
    ipureintro
    have hl5 := rafthttp.bootCfg_len Hdirs
    rw [HvsF] at hl5
    have hs5 := membersDirOk_size Hmd5
    try rw [List.length_take] at hs5
    unfold peersMax at hl5
    omega
  icombine Hmem Hvt as Hmem
  wp_apply h4 as %sstats ⟨%Hssnn, #HssI⟩
  (try wp_auto)
  wp_apply h7 as %ids -
  wp_apply h6 as %lstats ⟨%Hlsnn, #Hlsi, Hlsf⟩
  (try wp_auto)
  -- the server's literal: `readych`, `lgMu`, `errorc`, the raft wrapper
  wp_apply chan.wp_make1 (V := Unit) as %rdc %γrdc ⟨#Hrdc, %Hrdcap, Hrdo⟩
  (try wp_auto)
  wp_apply chan.wp_make2 (V := GoInterface) (W64 1) as %errc %γec ⟨#Herrc, %Herrcap, Herro⟩
  · ipureintro; word
  -- `errorc`: nothing is sent on it in the runs covered (D19m)
  imod start_bag (V := GoInterface) (fun _ => iprop(False)) _ errc γec (by trivial) $$ Herrc Herro
    with #Herrb
  (try wp_auto)
  -- `b.raft.newRaftNode(b.ss, b.storage.wal.w, b.cluster.cl)`: raft's node started
  -- (`NodeStartSpec`, `raftNode_of_StartNode`)
  have hNS := hNodeStart h8 h86d h85 h86e h86f h86g h86h h9 h10 h11 h10d h12 h87 h88
    h89 h78 h86
  have Hrcfg := hcfgF
  have Hrhb := hhbF
  have Hrlg := hlgF
  have Hrnodup : ps.Nodup := hndF
  have Hr0 : W64 0 ∉ ps := hnzF
  have Hrvs : γ.vs = ps := HvsF
  have Hrbok : srvBootLogOk ps γ.boot := hlogF

  -- (premise-fixes-6) the wrapper's logger the configuration's (`bootOk`'s `Hraft`), a zap logger
  ihave #Hrzl : zapLoggerOk bv.lg' $$ []
  · rw [Hrlg]; iexact Hzlg
  -- (2026-11-03, the whole-`bootOk` review, K) from the directory's bound (`Hdirps`); until then a
  -- conjunct of `bootOk`'s `Hraft`
  -- (2026-11-03, the final whole-`bootOk` review's M2) the directory's facts, from the
  -- transport's slot `rafthttp.bootCfg` (until then `bootOk`'s `Hdirps`)
  have Hdirps : (∀ f, dir f ≠ [] ↔ f ∈ ps) ∧ ps.length ≤ 2 ^ 20 :=
    ⟨fun f => by rw [← Hrvs]; exact rafthttp.bootCfg_mem Hdirs f,
      by rw [← Hrvs]; exact Nat.le_trans (rafthttp.bootCfg_len Hdirs) (by decide)⟩
  have Hrpslen : (ps.length : Int) < 2 ^ 62 := by have := Hdirps.2; omega
  -- (rafthttp stage 6d) the raft loop's key to the transport's `Send` (`srvTrKey`), its name
  -- allocated now: the raft node's environment is built before the transport
  imod (srvSendKey_alloc (GF := etcdDistGF)) with ⟨%γk, Hk⟩
  -- (G2) raft's lend from the pre-handover arm (`codeR_lend.law`: FIX's `fresh_startNode`, `CodeR` lend-shaped), at the
  -- vacancy's arm `x`
  -- (ruling (C), WAL lead 6) with the code's half of the WAL's abstract state: raft's durability is allocated handed
  -- (WAL lead 11; ruling 1) with the vacancy, the cluster, `notCrashed` and a credit: the lender at the vacancy's arm
  ihave #HclL : isCluster (GF := etcdDistGF) γ.cl srvClusterN $$ []
  · ihave #Hsrl' := Hsrl
    iunfold srvRaftLogInv at Hsrl'
    icases Hsrl' with ⟨-, #Hcl0, -⟩
    iunfold srvClusterOk at Hcl0
    icases Hcl0 with ⟨#Hc, -⟩
    iExactEq Hc
    rw [HρRaft]
  icases Hnboot with ⟨HnbB, HvacA⟩
  iapply (wp_notCrashed_acc _ _ rfl)
  iintro Hnc
  subst HSdL
  imod (hLend γ id hw x γw γds γc γmt γma γh γp γcl γst γf cid0 N γn.N.img γd HRcl HRid Hdn0 Hsloc) $$ Hmi Hcell Hth Hts H0 HWL HkA HclL HvacA
      Hnc Hlc1
    with ⟨%Qr, %Qa, Hwrec, HkT, HvacA, Hnc, #HQaU⟩
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  ihave Hnboot : iprop(nodeBoot γ.cl srvClusterN γ.vs ctxs id ∗ nodeVacantA γ.cl id x) $$ [HnbB HvacA]
  · iframe HnbB HvacA
  ihave Hnboot' : iprop(nodeBoot γ.cl srvClusterN ps ctxs cv.ID' ∗
      rnStartVac γ cv.ID' (some ⟨x, Qr, Qa⟩)) $$ [Hnboot]
  · rw [← Hrvs, Hrid]; simp only [rnStartVac]; iexact Hnboot
  -- (2026-11-09, Q8 stage 0) the cluster untraced (`srvClusterOk`'s)
  ihave %HtrC : ⌜Cluster.trace γ.cl = none⌝ $$ []
  · ihave #Hsrl' := Hsrl
    iunfold srvRaftLogInv at Hsrl'
    icases Hsrl' with ⟨-, #Hcl0, -⟩
    iunfold srvClusterOk at Hcl0
    icases Hcl0 with ⟨-, -, -, -, -, -, -, -, -, -, %H⟩
    ipureintro; simpa [HρRaft] using H.1
  -- (I-N; member-start lead 13) the boot log's members are the voters (`NodeStartSpec`'s premise)
  ihave %Hids0 : ⌜srvMemIds (W64 0) γ.boot γ.boot.length [] = γ.cfg⌝ $$ []
  · ihave %H := srvMemIds_boot_cfg _ _ (Nat.le_refl _) $$ Hsrl
    ipureintro; simpa [HρRaft] using H
  -- (d6 (3b) step 2; ledger "the fresh core starts raft at the seam's snapshot hook") the received snapshot's row at
  -- the seam's hook `Sd` (`NodeStartSpec`'s premise), from the caller's `#Hsdr` at receipt 0 and the opened store
  icases Hsdr $$ H0 HkD with ⟨HkD, #Hsdr1⟩
  ihave #Hsdr0 : □ (∀ j : w64, □ (∀ γd' : GName, ⌜γ.snapLoc cv.ID' = some γd'⌝ -∗ snapSaved γd' j) -∗
      £ 1 -∗ |NC={⊤}=> □ (SdL L γf) j) $$ []
  · rw [Hrid]; iexact Hsdr1
  -- (d4-hsc core) raft's lend, from `bootstrap`'s extra post (`Hlend`): `rnBootWal` at `some l`
  ihave Hwrec : rnBootWal γ cv.ID' hw (SdL L γf) (some ⟨x, Qr, Qa⟩) .fresh $$ [Hwrec]
  · simp only [rnBootWal]; rw [Hrid]; iexact Hwrec
  wp_apply (hNS γ (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk) true) bs.raft'
    bs.ss' bw.w' bc.cl' (config.snapDirOf cfg.DataDir') (DFrac.own 1) bv cv lok γs hw pv ps ctxs ρ.ids.issued
    (SdL L γf) (SdL L γf) (some ⟨x, Qr, Qa⟩))
    $$ [Hbv Hc Hfresh Hmsmeta Hend Hpeers Hnboot' Hwrec]
    as %r ⟨%γrn, %rvr, %Hrnames, #Hsws, Hrd1, Hrd2, Hr, Hrtm, #HstepI, #Hsfresh, Happly, Hrunh, Hinst, Hbv, -, #Hminv, Hmsmeta, Hrsc, #Hdur, #Hbcw, Hwapp, Hown⟩
  · iframe Hbv Hc Hfresh Hmsmeta Hend Hpeers Hnboot' Hwrec
    -- (perf, 2026-12-16) `Hmlock` restated here before it is framed: `iframe #` framing it directly
    -- against the spec's `memStorLock` cost the kernel 40s (the two sides' `HeapGS` instances are built
    -- differently); restated, the frame is checked in 2s
    ihave #Hmlk : memStorLock bv.storage' γs $$ [Hmlock]
    · iexact Hmlock
    iframe Hmlk
    iframe #
    -- the pure premises: `bootOk`'s `Hraft` (`rnStartCfg`, its peers' facts), the heartbeat
    -- (`raftNode.bootCfg`), the directory's bound, the WAL read and the receipt bound
    ipureintro
    exact ⟨⟨Hrcfg, by rw [Hrhb]; exact raftNode.bootCfg_heartbeat cfg Hrnc, Hrnodup, Hr0,
      Hrpslen, Hrvs, by rw [Hhw], by omega, HtrC, Hids0⟩, Hγsz⟩
  clear Hrcfg
  -- (hNS H4) the solo start's loop token, stop and crash tokens (`rnStartOwn` at `none`)
  iunfold rnStartOwn at Hown
  icases Hown with ⟨Hloop, %HwkX, HQa⟩
  icases HQaU $$ HQa with ⟨#HnU, #HRc, #HRn⟩
  let γpF := γp

  (try wp_auto)
  -- the configuration, field by field from here on
  iStructNamed cfg
  -- (prove-ps2-misc, 2026-11-21) the field and the URLs, read-only (`bootCfgRO`)
  ihave #HcU : cfg.ClientURLs' ↦*□ U.client $$ []
  · iunfold bootCfgRO at Hcfgro
    icases Hcfgro with ⟨-, #H, -⟩
    iexact H
  wp_apply (h13 cfg.ClientURLs' U.client (fun u hu => ((‹etcdURLsFit U.client›).2 u hu).1)) as %cus ⟨%cuss, Hcus, %Hcuss⟩
  · iframe #
  -- (prove-ps2-srvgoroutines, 2026-11-24) the attributes' URLs, read-only for good (`srvAttrsRO`)
  ipersist Hcus
  (try wp_auto)
  -- the request ids' generator, the notifiers
  ihave #Hipkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.pkg.v3.idutil $$ []
  · iPkgInit
  ihave #Hnpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.pkg.v3.notify $$ []
  · iPkgInit
  wp_apply (time.wp_Now _) $$ [$Hmclk] as %now -
  -- (D21e (A), stage M4) over the cluster's claims, at the member's prefix
  -- (R2c) at the member's key: the claims' facts the server's family at its store's index
  wp_apply (h14 ρ.ids _ now srvFloorFacts E₀.γs.slog (by rw [Hpfx]; congr 1; rw [← Hid]))
    $$ [Hids] as %gen #Hgen0
  · iframe Hidc Hidk Hpfxi; iframe Hids
  ihave #Hgen : idGen ρ.ids gen (srvFloorFact E₀) $$ []
  · rw [show srvFloorFact (GF := etcdDistGF) E₀ = srvFloorFacts E₀.γs.slog from rfl]
    iexact Hgen0
  (try wp_auto)
  wp_apply h15 as %fcn ⟨#Hfcn, Hfcnr⟩
  wp_apply h15 as %cvn ⟨#Hcvn, Hcvnr⟩
  (try wp_auto)
  -- the server `s`, field by field
  generalize hsrv : «$r0_ptr» = s
  irename «$r0» => Hs
  iStructNamed Hs
  -- (prove-ps2-srvgoroutines, 2026-11-24) `s.attributes`, read-only for good (`srvAttrsRO`: `publishV3`'s)
  iStructNamedSuffix attributes "A"
  ipersist NameA
  ipersist ClientURLsA
  -- the metrics
  ihave Hsi : (srvInit : IProp etcdDistGF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  iunfold srvInit at Hsi
  icases Hsi with ⟨⟨-, -, -, -, -, ⟨%gvf, #Hgvf, %Hgvfl⟩, ⟨%gvi, #Hgvi, %Hgvil⟩, -⟩, -⟩
  (try wp_auto)
  wp_apply h16 $$ []
  · iframe Hgvf Hfg; ipureintro; exact Hfgp
  ihave #Hppkg : isPkgInitSome (PROP := IProp etcdDistGF)
      pkg_id.github_com.prometheus.client_golang.prometheus $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply h7 as %ids2 %Hids2
  (try wp_auto)
  wp_apply wp_map_make1 (K := GoString) (V := GoString) as %lbl Hlbl
  wp_apply wp_mapInsert go.string lbl _ _ _ $$ [$Hlbl] as Hlbl
  (try wp_auto)
  wp_apply Hgvil.2 lbl _ _ $$ [Hlbl] as %gsi ⟨%gi, %Hgi, #Hgset, -⟩
  · iframe #; iframe Hlbl; ipureintro
    exact (prometheus.labelMapOk_one _ _ (utf8Valid_of_ascii _ (Hids2 ▸ types.idStr_ascii _)))
  subst Hgi
  (try wp_auto)
  wp_apply Hgset
  (try wp_auto)
  -- (audit B4a) the cluster's `versionChanged` field, owned, then read-only
  wp_apply h18 $$ [Hvcn] as Hvcn
  · iframe Hrc; iframe Hvcn
  ipersist Hvcn
  -- (cluster-writers, 2026-12-08) the cluster's apply contract (`clusterApplyOk`), proved of the writers' specs
  -- (`hCR`) and the field's notifier (until then of `bootOk`'s trusted `Hisc`)
  ihave #Hpsch0 : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hclg0 := Hclg
  icases Hclg0 with ⟨%lgc0, #Hclgf0, #Hlgcz0⟩
  ihave #HiscR := hClR bc.cl' cid lgc0 Hclnn $$ []
  · iframe #
  ihave #Hisc := clusterApplyOk_of hRCV h37 bc.cl' cid _ $$ []
  · iframe #
  (try wp_auto)
  -- `lgMu`'s readers (`Logger()`)
  ipersist lg
  ipersist lgMu
  imod sync.init_RWMutex (fun _ => iprop(True)) (E := ⊤) «$v2_ptr» $$ [] «$v2» with Hlgrs
  · inext; itrivial
  ihave Hlgrs := replicate_map _ (srvLgReader s) (srvLgMuAddr s ↦□ «$v2_ptr») _
    (by iintro ⟨#H, Hm⟩; iunfold srvLgReader; iexists _; iframe Hm; iexact H) $$ [$lgMu $Hlgrs]
  -- `srv.Cfg`, field by field
  ihave ⟨Cfg, %HCfgnn⟩ := typedPointsto_not_null_dup _ _ _ $$ Cfg
  iStructNamedSuffix Cfg "S"
  ipersist ElectionTicksS
  ipersist TickMsS
  ipersist ServerFeatureGateS
  have hMR : 2 ^ 29 + 2 ^ 28 + 100 ≤ Int.toNat sync.rwmutex.actualMaxReaders := by
    rw [sync.rwmutex.actualMaxReaders_unseal]; decide
  have hM1 : 1 ≤ Int.toNat sync.rwmutex.actualMaxReaders := by omega
  -- (D21 M2; rafthttp stage 6d) the transport's `lgMu` reader slots, one per concurrent call into
  -- the server's `Raft` (`Process`'s `Logger()`): `httpProcSlots` for the requests the member's raft
  -- handler serves
  have hHP : http.httpProcSlots = 2 ^ 29 := rfl
  icases replicate_takeN _ http.httpProcSlots _ (by omega) $$ Hlgrs with ⟨HlgServe, Hlgrs⟩
  -- (J8a-6, 2026-11-01, the user's decision; until then `2 ^ 23` slots for the peers' goroutines,
  -- eight each, and `2 ^ 22` for the remotes', four each, which the snapshots' `AddPeer`s consumed)
  -- `2 ^ 28` for the transport's pool (`raftPool`, a thread pool: `threadBound etcdDistGF ≤ 2 ^ 28`), which
  -- the peers' receiving goroutines borrow from with their thread tokens
  icases replicate_takeN _ (2 ^ 28) _ (by omega) $$ Hlgrs with ⟨HlgPool, Hlgrs⟩
  imod raftPool_init (srvLgReader s) ⊤ (2 ^ 28) (by omega) $$ HlgPool with #HrPool
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨Hlr1, Hlgrs⟩
  wp_apply h19 $$ [Hlr1] as ⟨-, Hlr1⟩
  · iframe lg; iframe Hlr1; iexact Hzlg
  (try wp_auto)
  ihave #Htmpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.time $$ []
  · iPkgInit
  ihave #Hmapkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.math $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply h22 as %secs %Hsecs
  wp_apply h23 as %ceil %Hceil
  (try wp_auto)
  -- `int64(math.Ceil(...))`: the truncation, which fits (`wp_float64_to_int64`)
  -- (`Float64Semantics.convert_float64_to_integer`; until 2026-11-10 the repository's own
  -- `Float64ToInt64Semantics`, which contradicted it: premise fixes 1)
  wp_apply wp_float64_to_int64 as %minTTLsecs %Hmts
  -- (2026-12-09, coordinator-E #84 7553499780; r40) the lessor's minimum in `[0, MaxLeaseTTL]`:
  -- `minTTLsecs = ⌈minTTL/1s⌉` (`lease.minTTLCfg`, `ieee754.float64Trunc_ceil_seconds`)
  have Hmtb : 0 ≤ sint.Z minTTLsecs ∧ sint.Z minTTLsecs ≤ 946080000 := lease.minTTLsecs_le cfg Hmtc
    (by obtain ⟨s, m, h0, h1, h2, h3, -⟩ := Hsecs; exact ⟨s, m, h0, h1, h2, h3⟩) Hceil Hmts
  -- (#90 pg58 (3), pg57 (3)) and it is the cluster's `mt` exactly (`lease.minTTLsecs_eq`)
  have Hmteq : minTTLsecs = ρ.rd.kv.lt.mt := lease.minTTLsecs_eq cfg Hmtc Hsecs Hceil Hmts
  (try wp_auto)
  ihave #Hfg' := Hfg
  iunfold isFeatureGate at Hfg'
  icases Hfg' with ⟨%fgi, %K, %Hfgi, ⟨%HKs, -⟩, #Hen, -⟩
  rw [Hfgi]
  (try wp_auto)
  wp_apply +noauto Hen $$ [] as %ckpp -
  · ipureintro; exact HKs _ (by simp [serverFeatures])
  -- (prove-ps2-newlessor3) a time receipt, at the resolution of `srv.Cfg.ReqTimeout()`, for
  -- `NewLessor`'s second write-back token, of the write budget's stock (`wbSupply_of_stock`)
  wp_take_receipt as Hrk0
  wp_apply h20 $$ [] as %reqto -
  · iframe TickMsS ElectionTicksS
  (try wp_auto)
  -- the backend, from `backend.New`'s postcondition (`bootBackend_of_newPost`)
  obtain ⟨Hbe0, HbP, Hci0, HhP, HPwf, HPlim, HlP, HalB, HauB, HauUB, HauRB, HmB, HmrB, HcB⟩ := Hbe
  ihave #Hstpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  ihave #Hbkpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hscpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hcipkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  ihave #Hlspkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  -- (R6, 2026-11-07, the `lean` merge) the store's storage over mvcc's API (`BootStore.boot_storage`):
  -- the backend's current-backend variable `γbe` at the store's instance (the API's backend, in
  -- compaction mode: `{ d with cm := true }`, `d`'s names and parameters), half `bemu`'s, a quarter
  -- the apply thread's, a quarter the write budget's; the budget, whose stock backs the storage's
  -- write-back supply; the storage at the empty history; the client's rest
  imod (dghostVar_alloc (GF := etcdDistGF) (bkKey ({ d with cm := true } : mvcc.KBReal))) with ⟨%γbe, Hγbe⟩
  -- (2026-12-05, `/version`'s item 1) the server's live flag `γlv`, at `false`: the apply thread's (`srvBeOwn`),
  -- which `Cleanup` flips once it closed the backend (`bemuP`'s closed case)
  imod (dghostVar_alloc (GF := etcdDistGF) false) with ⟨%γlv, Hlv⟩
  icases (dghostVar_fractional (GF := etcdDistGF) γlv false).fractional (1 : Qp).half (1 : Qp).half |>.1 $$ [Hlv] with ⟨Hlv, HlvS⟩
  · rw [Qp.half_add_half]; iexact Hlv
  icases (dghostVar_split (GF := etcdDistGF) γbe (bkKey ({ d with cm := true } : mvcc.KBReal))
      (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)) $$ [Hγbe] with ⟨Hγbm, Hγbe⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hγbe
  icases (dghostVar_split (GF := etcdDistGF) γbe (bkKey ({ d with cm := true } : mvcc.KBReal))
      (DFrac.own (1 : Qp).half.half) (DFrac.own (1 : Qp).half.half)) $$ [Hγbe] with ⟨HγbA, HγbW⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hγbe
  have Hkey0 : ∀ k, backend.dget D mvcc.keyName k = none := fun k => by
    have h := mvcc.dget_of_keyView HbP HD k
    simpa using h
  ihave #Hhv : backend.hvV d.γB true $$ [Hhv0]
  · iExactEq Hhv0; rw [backend.hvWInit_of_wf (KBReal_hvWfD_of_metaIs d HdataF.1 (svKeyOk_of_metaEmpty HdataF.2.2.2.2))]
  ihave HnOk : backend.okCl d.γB d.P D $$ [HnOk0]
  · unfold D; rw [bootGo.okCl_withMemBkts]; iexact HnOk0
  ihave Hrbo : backend.rbOwn d.γB (backend.rbData d.P D) $$ [HrboF]
  · iunfold backend.rbOwn
    iapply backend.rbOwnIn_part d.γB (fun _ => True) (backend.rbData d.P D)
    unfold D
    iapply (backend.rbOwnIn_congr d.γB (fun _ => True)
      (backend.rbData d.P (bootGo.withMemBkts D0)) (schema.withMemBkts (backend.rbData d.P D0))
      (fun n _ => bootGo.rbData_withMemBkts d D0 n)).2
    iexact HrboF
  have hkD0 : ∀ k, backend.dget D0 mvcc.keyName k = none := fun k => by
    have h := mvcc.dget_of_keyView HbP HdataF.2.2.1 k
    simpa using h
  have hncD0 : mvcc.noCmpData D0 := noCmpData_of_metaEmpty HdataF.2.2.2.2
  imod (mvcc.api.mvccApi_mvccImage_fresh_law_holds (GF := etcdDistGF) D0 hkD0 hncD0.1 hncD0.2)
    with #HimD0
  ihave HwN7 : ownToks d.γB.wb (N + 7) $$ [Hleft]
  · rw [hNF]; iExactEq Hleft; rfl
  icases (backend.bOpen_one_pool d.γB).1 $$ HoF with ⟨Hopen, Hop, Hos⟩
  have hS := backend.rdStockN_val
  rw [show backend.rdStockN = ((backend.rdStockN - 2) + 1) + 1 by omega]
  icases (backend.bigSepL_replicate_add _ ((backend.rdStockN - 2) + 1) 1).1 $$ Hos with ⟨Hos, HoA⟩
  icases (backend.bigSepL_replicate_add _ (backend.rdStockN - 2) 1).1 $$ Hos with ⟨Hos, HoM⟩
  rw [List.replicate_one]
  icases BigSepL.bigSepL_cons.1 $$ HoA with ⟨HoA, -⟩
  icases BigSepL.bigSepL_cons.1 $$ HoM with ⟨HoM, -⟩
  imod bootRdToks_split Hbnd ⊤ d.γB d.P d.be $$ HrdF with ⟨#HnPool, HrtM, HnRA, HnRT⟩
  rw [show N + 7 = N + (2 + 5) by omega]
  icases (ownToks_add (2 + 5) N d.γB.wb).1 $$ HwN7 with ⟨HwN, Hw7⟩
  icases (ownToks_add 5 2 d.γB.wb).1 $$ Hw7 with ⟨Hw2, Hw5⟩
  icases (ownToks_add 1 1 d.γB.wb).1 $$ Hw2 with ⟨Hwa, HwbStore⟩
  let dkF := ({ d with cm := true } : mvcc.KBReal)
  let E₂ : apply.AEnv etcdDistGF := { E₀ with γbe := γbe, BkTie := srvBkTie dkF }
  imod srvWTPool_alloc E₂ N ⊤ HrbN $$ [HγbW HwN HrtM HoM] with
    ⟨%γp, #HpoolF, #HWA0, ⟨%d0, %Hd0, #Hstock⟩, HWreg⟩
  · iunfold srvWTStock
    iexists dkF
    iframe HγbW HwN
    isplitr
    · ipureintro; rfl
    isplitl [HrtM HoM]
    · iunfold apply.bkRT
      isplitl [HrtM]
      · iExactEq HrtM; rfl
      iExactEq HoM; rfl
    iunfold srvWTBk
    isplitr
    · iexists _, _, _; iExactEq HB; rfl
    ipureintro; exact HbP.2.1
  have hd0 : d0 = dkF := srvBkTie_inj d0 dkF Hd0.symm
  subst d0
  ihave #HWBp : iprop(□ ∀ E : apply.AEnv etcdDistGF, ⌜E.γbe = γbe⌝ -∗ srvWTPool E γp) $$ []
  · iintro !> %E %hE
    rw [srvWTPool_congr E E₂ γp hE]
    iexact HpoolF
  ihave #HsupF := wbSupply_of_stock E₂ γp dkF $$ [$HpoolF $Hstock]
  ihave ⟨HbkP, HoX, HoB⟩ := backend.bkRPool_intro d.γB d.P d.be $$ [$HnPool $Hop]
  icases bkRPool_rdPool _ _ _ $$ HbkP with ⟨HbkP, #Hrdp⟩
  ihave HrdA : iprop(backend.rdAuth d.γB d.P d.be ∗ backend.rbClaimToks d.γB d.P (fun _ => True))
      $$ [HnRA HclaimF]
  · iframe HnRA HclaimF
  ihave Hwb : ownToks d.γB.wb 5 $$ [Hw5]
  · iexact Hw5

  rw [show (5 : Nat) = 1 + 4 from rfl]
  icases (ownToks_add 4 1 d.γB.wb).1 $$ Hwb with ⟨Hwl, Hwb⟩
  -- (prove-ps2-newlessor3) `NewLessor`'s second write-back token, from the write budget's stock
  ihave #HpoolA := HWBp $$ %({ E₀ with γbe := γbe } : apply.AEnv etcdDistGF) []
  · ipureintro; rfl
  ihave #Hsup := wbSupply_of_stock ({ E₀ with γbe := γbe } : apply.AEnv etcdDistGF) γp
    ({ d with cm := true } : mvcc.KBReal) $$ [$HpoolA $Hstock]
  imod Hsup $$ Hrk0 with Hwk0
  ihave Hwl : ownToks d.γB.wb 2 $$ [Hwl Hwk0]
  · iunfold backend.wbTok at Hwk0
    iapply (ownToks_add 1 1 d.γB.wb).2; iframe Hwl Hwk0
  -- `lease.NewLessor`
  rw [Hbe0]
  -- the grant guard `srvGrantGuard` at the cluster's lease mode and the auth mode (D19n; the
  -- lease-grant plan's D1, until then `False`, D45): the lessor's `expiredC` delivers only in a
  -- granting cluster with auth off (the lease-expiry plan's X1)
  -- (D22, 2026-10-23) the rest buckets: the tracked buckets' half, at the fresh file's
  have hDl : ∀ n ∈ mvcc.restBuckets, ((backend.rbData d.P D).lookup n).getD ∅ = ∅ :=
    fun n hn => by rw [rbData_real_lookup d D n hn]; exact HDr.1 n hn
  -- (mvccfull's Freeze, 2026-11-10) `NewLessor.spec` over a bucket of records, at none: the fresh
  -- file's `Lease` bucket is empty
  have hLe : ((backend.rbData d.P D).lookup go!"lease").getD ∅ = ∅ := hDl go!"lease" (by decide)
  have hrecs : backend.bktEnts (((backend.rbData d.P D).lookup go!"lease").getD ∅) =
      ([] : List (w64 × w64 × w64)).map lease.leaseRecEnc := by
    rw [hLe]; simp [backend.bktEnts]
  -- (I-L; G1, D67 lead 18) the lessor's lease-bucket creation keeps the installed `srvPr`: before the auth revision,
  -- in the boot window (`srvPr_rbUpdS_bootWin`), every rest bucket empty after it
  ihave HU0 := freshRestPr_rbUpdS_bootWin (GF := etcdDistGF) ρ.rd kF γA.ph.ls ρ.lw gr (fun _ => True)
    (backend.rbData d.P D)
    ((backend.rbData d.P D).insert go!"lease" (((backend.rbData d.P D).lookup go!"lease").getD ∅)) trivial
    (by rw [hDl go!"auth" (by decide)]; first | rfl | simp)
    (fun n hn _ => bootBkOk_of_getD_empty n (by
      by_cases hnl : n = go!"lease"
      · subst hnl; rw [GMap.lookup_insert, hLe]; rfl
      · rw [GMap.lookup_insert_ne _ _ (Ne.symm hnl)]; exact hDl n hn))
  wp_apply (h24 cfg.Logger' _ _ d (mvcc.api.mvccW d.gx) Pk (1 : Qp).half
      (srvGrantGuard ρ.rd.kv.lg ρ.rd.kv.au) (fun _ => True) (backend.rbData d.P D) (decide (m = .mono))
      [] (fun _ => W64 0) [] γl
      (srvWl ρ.rd.kv) (srvWlp ρ.rd.kv) (srvWlg ρ.rd.kv) (srvWlt ρ.rd.kv) (srvWls ρ.rd.kv) PrF trivial HlP hrecs (by simp) (List.Perm.refl _) (by simp) (by simp) Hmtb)
    $$ [$HU0 Hopen Hwl Hrbo Hlslot]
    as %l ⟨Hopen, Hrbo, %lp, %Hl, #Hlinv, #Hlmode, #Hlcfg, #Hlmt0, #Hlexp, #Hlgd, Hlrd, HlPA, Hlown, HlWt, HlEv, Hlrvk, Hro, HleOn, #Hlbe, Hlstop, -, -, Hleh, #Hlee, #Hlpins, #HltPin, #HlsPin⟩
  · iframe HB Hclok
    -- (2026-11-02, the backend-auth-split stage) at every bucket: `rbOwn` is `rbPart ⊤`, and the
    -- lessor gives the boot its tracked buckets idle (`rbOwnIn ⊤`)
    iunfold backend.rbOwn at Hrbo
    iframe Hopen Hwl Hrbo
    isplitr; · iright; iexact Hzlg
    isplitr; · ipureintro; left; simp
    isplitr
    · imodintro; rw [List.map_nil]; iapply BigSepL.bigSepL_nil.2; itrivial
    isplitr
    · imodintro; iintro %_ %_ %_ %hm; simp at hm
    isplitr
    · ipureintro; exact Nat.le_trans Hbnd (by decide)
    iexact Hlslot
  rw [List.map_nil]
  ihave Hrbo : backend.rbOwnIn d.γB (fun _ => True) ((backend.rbData d.P D).insert go!"lease" ∅)
    $$ [Hrbo]
  · iExactEq Hrbo
    first
    | exact congrArg (fun v => backend.rbOwnIn (GF := etcdDistGF) d.γB (fun _ => True)
        ((backend.rbData d.P D).insert go!"lease" v)) hLe
    | exact (congrArg (fun v => backend.rbOwnIn (GF := etcdDistGF) d.γB (fun _ => True)
        ((backend.rbData d.P D).insert go!"lease" v)) hLe).symm
  -- The lessor has finished creating or restoring the lease bucket.
  -- Keep its client share with the rest of the server's buckets.
  imod srvLeaseProtect d.γB ((backend.rbData d.P D).insert go!"lease" ∅)
      (by simp [mvcc.leaseName, go_etcd_io.etcd.server.v3.storage.schema.leaseName]) $$ Hrbo
    with ⟨#Hprotected, HleaseCell, Hrbo⟩
  ihave #HU := mvcc.rbProtected_for d.γB PrF $$ Hprotected
  iunfold freshStorageReserve at Hreserve
  imod Hreserve $$ %(mvcc.api.mvccStart.log) %(mvcc.api.mvccStart.crev) %false
      [HnRT HdlF HsrF Hlate Hwa HwbStore Hos] with ⟨#HprOpen, HstoF, HrtAm, HrtXm⟩
  · rw [mvcc.api.etcdStorage_rest]
    iframe HimD0
    isplitr
    · imodintro; iExactEq Hsz; rfl
    isplitr
    · iExactEq HB; rfl
    isplitr; · iExactEq HnPool; rfl
    isplitl [HnRT]; · iExactEq HnRT; rfl
    isplitl [HdlF]; · iExactEq HdlF; rfl
    isplitl [HsrF]; · iExactEq HsrF; rfl
    isplitl [Hlate]; · iExactEq Hlate; rfl
    isplitr; · iExactEq HU; rfl
    isplitl [Hwa]; · iExactEq Hwa; rfl
    isplitl [HwbStore]; · iExactEq HwbStore; rfl
    isplitr; · imodintro; iExactEq HsupF; rfl
    iExactEq Hos; rfl
  ihave HrtA : apply.bkRT dkF $$ [HrtAm HoA]
  · iunfold apply.bkRT; iframe HrtAm HoA
  ihave HrtX : apply.bkRT dkF $$ [HrtXm HoX]
  · iunfold apply.bkRT; iframe HrtXm HoX
  -- (the lease-grant stage, 2.13) the lessor's live set's ghost variable at `[]`: one half to the
  -- boot's `leasesLive`, the other to the apply thread's image (`srvRest`'s leased arm, 3b)
  imod (ghostVar_alloc (GF := etcdDistGF) ([] : List w64)) with ⟨%γlt, Hlt⟩
  -- (the lease-expiry plan's E3 (c)) the lessor's history starts empty: its first snapshot
  ihave #Hlrdinv : lease.lessorRdInv (GF := etcdDistGF) γl $$ []
  · ihave #Hli := Hlinv
    iunfold lease.lessorInv at Hli
    icases Hli with ⟨-, -, -, #H⟩
    iexact H
  imod (lease.lessorAt_empty γl ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hlrdinv $HlEv]
    with ⟨#Hl0, HlEv⟩
  ihave ⟨Hlt1, HltS⟩ := (ghostVar_split_half (GF := etcdDistGF) γlt 1 ([] : List w64)).1 $$ Hlt
  (try wp_auto)
  -- `auth.NewTokenProvider`
  ihave #Hapkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  -- (auth-schema-fix S1 option A) the token provider's readiness cell, pending (its other half to
  -- `start`, `srvTpPend`, with the variable `srv` read-only once `NewServer` returns): the index
  -- waiter's closure reads `srv.applyWait`, which `start` sets
  -- (#50 F7 S2, P-A1) with auth on, the cell is the auth names' (`srvAuthNamesFresh γa`, the caller's)
  imod (srvTpInv_allocA (GF := etcdDistGF) s srv_ptr true γa) $$ [Hγa] with ⟨%γy, %Hγy, Htpp, #Htpinv, Hγa⟩
  · iintro -; iexact Hγa
  wp_func_lits
  wp_apply (hTP _ _ _ _ γy γa) $$ [Hγa] as %tp %terr ⟨%Htp, #HterrE, Hkit⟩
  · iframe Hzlg Hγa
    isplitr
    · ipureintro
      exact fun _ => ⟨Hauthcfg.1, tokenTTL_pos _ Hauthcfg.2.1 Hauthcfg.2.2⟩
    isplitr
    · -- the index waiter `func(index) { return srv.applyWait.Wait(index) }`, once the cell is shot
      iintro !> %_hon %idx %Φw !> #Hshot HΦw
      wp_auto_lc 1
      imod (srvTpInv_read s srv_ptr γy) $$ [$Htpinv $Hshot $Hlc1] with ⟨#Hsrvp, %wt, %Pw, #Hwf, #Hwt⟩
      (try wp_auto)
      iunfold isWaitTime at Hwt
      icases Hwt with ⟨%wi, %Hwi, #HWait, -⟩
      subst Hwi
      (try wp_auto)
      wp_apply HWait as %ch ⟨%Qw, #Hb, -⟩
      (try wp_auto)
      iapply HΦw
      iapply waitBcast_anyRecv $$ Hb
    ipureintro; exact Hγy
  clear Hauthcfg
  (try wp_auto)
  cases terr with
  | ok ei =>
    -- the token provider failed: the error returned, `b` closed by the deferred function
    ihave #HterrE := errOrNil_ne Er (GoInterface.ok ei) (by simp) $$ HterrE
    wp_auto
    wp_apply h1 as %f -
    wp_apply wp_slice_literal (l := [f])
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto_lc 1
    wp_apply h3
    · iexact Hzlg
    -- (R-D1) `b.Close()` (deferred): the backend's whole open token, from the constructors' half,
    -- the pool's shares and the stock's (R8, 2026-11-07: the storage's, which no store took,
    -- `mvccStorageFor_rest.law`; the apply thread's read token's; the write budget's, no one
    -- registered, `srvWTPool_reclaim`)
    -- (2026-11-29, the meta-read fix) with the meta reader's share, its slot not yet paid
    iunfold apply.bkRT at HrtX
    icases HrtX with ⟨-, HoX⟩
    ihave HbkP := backend.bkRPool_shares _ _ _ $$ [HbkP HoX HoB]
    · iframe HbkP HoX HoB
    icases HbkP with ⟨-, HoPs⟩
    ihave Hst : mvcc.api.storageRest (mvcc.api.etcdStorage dkF) $$ [HstoF]
    · rw [mvcc.api.etcdStorage_rest]
      iunfold mvcc.api.mvccStorageForPre at HstoF
      icases HstoF with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, Hshares⟩
      iExactEq Hshares; rfl
    iunfold apply.bkRT at HrtA
    icases HrtA with ⟨-, HoA⟩
    imod srvWTPool_reclaim ({ E₀ with γbe := γbe } : apply.AEnv etcdDistGF) γp _ _ $$ [Hlc1 HWreg HγbA]
      with HoW
    · iframe Hlc1 HWreg
      isplitr
      · iapply HWBp; ipureintro; rfl
      iexact HγbA
    ihave HoW : backend.bOpen (GF := etcdDistGF) d.γB backend.rdOpen $$ [HoW]
    · iExactEq HoW; rfl
    have hS := backend.rdStockN_val
    ihave Hshares := rep_cons1 (backend.bOpen (GF := etcdDistGF) d.γB backend.rdOpen) (backend.rdStockN - 2)
      $$ [Hst] HoA
    · iExactEq Hst; rw [mvcc.api.etcdStorage_rest]
    ihave Hshares := rep_cons1 _ _ $$ Hshares HoW
    ihave Hshares := rep_cast _ _ backend.rdStockN $$ Hshares []
    · ipureintro; omega
    ihave HoO1 : backend.bOpen (GF := etcdDistGF) d.γB 1 $$ [Hopen HoPs Hshares]
    · iapply (backend.bOpen_one_pool d.γB).2
      iframe Hopen HoPs Hshares
    ipersist Hb
    ipersist Hsto
    wp_apply (hBSCM b bs sto bk d.γB d.P (mvcc.api.mvccW d.gx) Pk PrF
      d.be (some i0)) $$ [HoO1]
    · iframe Hb Hsto Hbk HB HSC HoO1
      ipureintro; exact Hbe0
    iapply HΦ
    ileft
    iframe Htok HterrE
    ipureintro; rfl
  | nil => ?_
  have Htpnn := Htp rfl
  -- (the auth plan's E2i) the auth mode and the auth store's construction in it
  ihave Hkit := Hkit $$ []
  · ipureintro; rfl
  -- (the mode's equation kept in the Iris context: `word` would substitute `on` in the Lean one)
  imod Hkit with ⟨%M, #HM, #HtpExact, Hkit⟩
  ihave %HM0 := HM
  -- (#89 1d.2) the server's off mode is at the fixed names (`apply.AEnv.authOff`)
  -- (no-mode N3 m5a) the mode `on` at `γa` (`HM0`); the env's `authOff` vacuous
  have hMoff : apply.offFixed M := fun h => by rw [HM0.1] at h; cases h
  iunfold authStoreKitH at Hkit
  icases Hkit with ⟨%K, HK, #HKt⟩
  (try wp_auto)
  -- `mvcc.New` over the storage `boot_storage` opened (R8, 2026-11-07: `mvcc.api.New.spec`, in place of
  -- `server_kv_watchable_ofM`): the watchable store at the boot instance `{ d with cm := true }`, its
  -- state at `mvccStart`, its open token, its backend's whole share, its reader tokens, the range
  -- deleter
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨Hlr2, Hlgrs⟩
  wp_apply h19 $$ [Hlr2] as ⟨-, Hlr2⟩
  · iframe lg; iframe Hlr2; iexact Hzlg
  (try wp_auto)
  subst Hl
  ihave #Hmvpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
  · iPkgInit
  ihave #Hisl := lease.isLessor_of_lessorInv h49 h50 h51 h52 lp γl $$ [$Hlspkg $Hlinv]
  -- the lessor's reader slots: one for the store, one for the apply thread's lease owner (D14i)
  icases replicate_take1 _ _ (by omega) $$ Hlrd with ⟨Hlrd, Hlrds⟩
  icases replicate_take1 _ _ (by omega) $$ Hlrds with ⟨Hlrd2, Hlrds⟩
  -- (the lease-src plan) the rest in the lessor's reader pool, which the lease service's calls
  -- borrow from with their thread tokens (`threadBound etcdDistGF ≤ 2 ^ 28`)
  imod lease.lessorRdPool_init γl ⊤ _ (by omega) $$ [$HlPA $Hlrds] with #HlPool
  have HstN := backend.rdStockN_val
  have hsv : mvcc.api.storageVal (mvcc.api.etcdStorage ({ d with cm := true } : mvcc.KBReal)) =
      srvBeIface d.be := mvcc.api.etcdStorage_val _
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 48) := ⟨by omega⟩
  -- (mvccfull's Freeze, 2026-11-10) `New.spec` on any image, here the fresh one (`mvccStart`, no
  -- unfinished compaction): the lessor's owner part (`Hlown`, no lease) lent and given back
  let IrR := IrF
  let QR := QF
  let TMr := TMF
  let ThR := TMhF
  let LkW := LkF
  let dR := ({ d with cm := true } : mvcc.KBReal)
  let PkMV := Pk
  ihave HhandoffR := freshPhaseTicket_handoff ρ.rd γA.ph dR D0 E₀.γs ρ.lw gr ρw $$ Hticket
  have hNew := fun c r0 => mvcc.api.mvccApi_New_wp_proofT (GF := etcdDistGF) (hG := hG)
    cfg.Logger' (lease.lessorIface lp) c ({ d with cm := true } : mvcc.KBReal) D0 PkMV γl r0
    mvcc.api.mvccStart false [] (DFrac.own 1) func.nil iprop(True) iprop(True)
    iprop(True) iprop(True) iprop(True) (⊤ ∖ ↑incomingN)
    (fun γm r_t => iprop(freshPhaseTicket ρ.rd γA.ph dR D0 E₀.γs ρ.lw gr ρw (.pending γm r_t) ∗
      □ mvcc.api.TimerSlot.readRule γm dR r_t))
  simp only [hsv] at hNew
  ihave #HbkPkgR : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #HschPkgR : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  icases srvDf_openKeys dkF PkMV mvcc.api.mvccStart.log mvcc.api.mvccStart.crev false D0
      $$ HstoF with ⟨HstoF, #HdfKeys, #HdfPool⟩
  wp_apply (hNew _ _) $$ [HstoF Hlrd Hro Hlown HhandoffR]
    as %ws ⟨%γm, %r_t, %g_t, %Hγl, #HisKV, Hopn, HmB, HobsR, ⟨HstR, #HreadT⟩,
      #HretR, Hrds, HrevL, Hrdat, Hlown, #HrcA, -⟩
  · iframe #; iframe HstoF Hlrd Hro Hlown HhandoffR
    isplitr
    · iapply zapLoggerOk_orNil; iexact Hzlg
    isplitr
    · ipureintro; exact ⟨Hcbl, .start, rfl⟩
    isplitr
    · ipureintro; intro it lid hl; rw [mvcc.api.pendItems_mvccStart] at hl; cases hl
    simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  first | rw [mvcc.api.pendItems_mvccStart] | rw [show mvcc.pendItems [[], []] [] = ∅ from mvcc.api.pendItems_mvccStart]
  clear hNew hsv
  haveI : ThreadBoundLe etcdDistGF mvcc.api.mvccRevN := ⟨Hbnd⟩
  haveI := hRevP γm
  imod (hRevOf γm) $$ HrevL with ⟨#HrevT, -⟩
  imod (token_alloc (GF := etcdDistGF)) with ⟨%γlk, Hlk⟩
  ihave #Hrlb0 : srvRLogLb ρ.rd.raft [] $$ []
  · ihave #Hsrl' := Hsrl
    iunfold srvRaftLogInv at Hsrl'
    icases Hsrl' with ⟨-, -, #H, -⟩
    iexact H
  haveI : Persistent (srvApi.kvStoreInv (GF := etcdDistGF) (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws) γm ρ.rd false E₀.γs) := by
    rw [srvApi.kvStoreInv_eq]; exact srvApi.kvStoreInvG_persistent Hp _ _ _ _ _
  haveI hCpP : ∀ c, Persistent (kvCpAt (GF := etcdDistGF) ρ.rd c) := fun c => by
    infer_instance
  haveI hCpT : ∀ c, Timeless (kvCpAt (GF := etcdDistGF) ρ.rd c) := fun c => by
    infer_instance
  haveI := srvApi.kvStoreInvG_persistent Hp (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws) γm (srvApi.kvNx ρ.rd)
      (kvCpAt ρ.rd) E₀.γs
  imod freshPhaseTicket_to_kvs Hp ρ.rd γA.ph dR D0 E₀.γs ρ.lw gr ρw
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws)
      γm PkMV r_t g_t Hlog0
      $$ [HstR Hkvs]
      with ⟨HstR, #HkvS, #HtimerR, Hst4, HcrBoot, HretWR⟩
  · iframe HstR HreadT HisKV Hkvs Hrlb0 HretR
    iExactEq HrcA; rfl

  -- (R8) the store's reader tokens, split: the stop's (`srvKeepRdN`), (per-type stage B2) the gRPC
  -- run pool's raw stock (`srvRevokePoolN`, `srvServeStock`), the compactor's or the stop's 1, the
  -- apply thread's 1 (until per-type stage B3 also the request slots' 64 and the watch service's 64)
  have hRN : mvcc.api.mvccReaderN = srvKeepRdN + srvRevokePoolN + 1 + 1 := by
    -- (`srvRevokePoolN` an atom: no `Nat.sub` of a large literal is evaluated)
    have hP : srvRevokePoolN = 268435455 := by unfold srvRevokePoolN backend.rdPoolN; omega
    have := backend.rdStockN_val
    rw [mvcc.api.mvccReaderN_eq]
    unfold srvKeepRdN
    omega
  ihave Hrds : mvcc.api.mvccReaders γm (srvKeepRdN + srvRevokePoolN + 1 + 1) $$ [Hrds]
  · rw [← hRN]; iexact Hrds
  icases (hRS γm _ 1).1 $$ Hrds with ⟨Hrds, HrdApp⟩
  icases (hRS γm _ 1).1 $$ Hrds with ⟨Hrds, HrdC⟩
  icases (hRS γm _ srvRevokePoolN).1 $$ Hrds with ⟨HrdKeep, HrdP⟩
  -- `newCorruptionChecker(lg, srv, srv.kv.HashStorage())`
  wp_apply (h28 ⟨by have := Hbnd; omega⟩ ws γm) $$ [] as %hst ⟨#Hans, #Hhs⟩
  · iframe #
  wp_apply h27 as %cc ⟨#Hcc, Hccr⟩
  (try wp_auto)
  ipersist corruptionChecker
  -- `auth.NewAuthStore(srv.Logger(), schema.NewAuthBackend(srv.Logger(), srv.be), tp, …)`
  icases replicate_take2 _ _ (by omega) $$ Hlgrs with ⟨Hlr3, Hlr4, Hlgrs⟩
  wp_apply +noauto h19 $$ [Hlr3] as ⟨-, Hlr3⟩
  · iframe lg; iframe Hlr3; iexact Hzlg
  -- (alarm-noax, 2026-12-05) a time receipt, at the resolution of the second `srv.Logger()`, for
  -- `restoreAlarms`' second write-back token (`restore`'s `ForceCommit`), of the write budget's
  -- stock (`wbSupply_of_stock`)
  wp_take_receipt as Hrk3
  imod Hsup $$ Hrk3 with Hwal2
  wp_apply +noauto h19 $$ [Hlr4] as ⟨-, Hlr4⟩
  · iframe lg; iframe Hlr4; iexact Hzlg
  -- (auth-schema-fix F1) two time receipts, at the resolutions of `schema.NewAuthBackend` and
  -- `auth.NewAuthStore`, for the boot's two write-back tokens beyond the kit's (`authKitIn`'s), of
  -- the write budget's stock (`wbSupply_of_stock`)
  wp_take_receipt as Hrk1
  wp_apply +noauto h29 as %ab ⟨%abl, %Hab, #Hablg, #Habbe⟩
  wp_take_receipt as Hrk2
  imod Hsup $$ Hrk1 with Hwk1
  imod Hsup $$ Hrk2 with Hwk2
  ihave Hwk1 : backend.wbTok d.γB $$ [Hwk1]
  · iExactEq Hwk1; rfl
  ihave Hwk2 : backend.wbTok d.γB $$ [Hwk2]
  · iExactEq Hwk2; rfl
  rw [show (4 : Nat) = 2 + 2 from rfl]
  icases (ownToks_add 2 2 d.γB.wb).1 $$ Hwb with ⟨Hwb, Hwa⟩
  -- (the auth-on snapshot plan's P5) the auth buckets idle to the kit, the others kept; in the mode
  -- `on` a quarter of the open token and the auth share of the reader slots to the kit too
  -- (`authKitIn`), the apply thread keeping `srvOpenQ M`
  icases (rbOwnIn_auth_split_protected (GF := etcdDistGF) d.γB _).1 $$ Hrbo with ⟨HrbA, Hrbo⟩
  -- (alarm-noax, 2026-12-05) the boot's claim tokens: the auth buckets' to the kit, the alarm
  -- bucket's to `restoreAlarms` (`restore`'s `GetAllAlarms`), the rest dropped
  icases HrdA with ⟨HrdA, HtokAll⟩
  -- (mrm-noax, 2026-12-05, coordinator-E #50 7433436655) the members buckets' made permanent (`rbNoClaim`,
  -- for the backend's facts `srvBeRO`), until then dropped
  ihave HtokAll := (backend.rbClaimToks_set d.γB d.P (fun _ => True)
    (fun n => membership.memberBkts n ∨ ¬ membership.memberBkts n)
    (fun n => ⟨fun _ => Classical.em _, fun _ => trivial⟩)).1 $$ HtokAll
  icases (backend.rbClaimToks_split d.γB d.P membership.memberBkts (fun n => ¬ membership.memberBkts n)
    (fun _ h1 h2 => h2 h1)).1 $$ HtokAll with ⟨HtokM, HtokAll⟩
  imod backend.rbClaimToks_noClaim d.γB d.P membership.memberBkts _ $$ HtokM with #HnoC
  ihave HtokAll := backend.rbClaimToks_sub d.γB d.P (fun n => ¬ membership.memberBkts n)
    (fun n => authBkts n ∨ n = go!"alarm") (fun n h => by
      simp only [authBkts, auth.authBkts, membership.memberBkts] at h ⊢
      rcases h with (rfl | rfl | rfl) | rfl <;> decide) $$ HtokAll
  icases (backend.rbClaimToks_split (GF := etcdDistGF) d.γB d.P authBkts (· = go!"alarm")
    (fun n h1 h2 => by subst h2; exact (by simp [authBkts, auth.authBkts] : ¬ authBkts go!"alarm") h1)).1 $$ HtokAll with ⟨HtokA, HtokAl⟩
  icases authKitIn_take M d $$ [Hopen HrdA HtokA Hwk1 Hwk2] with ⟨HkIn, Hopen⟩
  · iframe Hopen Hwk1 Hwk2; iunfold authRdSlots
    iframe HrdA HtokA
  ihave HKt' := HKt $$ %cfg.Logger' %ab %abl %d %(mvcc.api.mvccW d.gx)
    %PkMV %(srvOpenQ M) %((backend.rbData d.P D).insert go!"lease" ∅)
    %_ %PrF %([auth.bootState, auth.bump auth.bootState] : List auth.AuthState) %(auth.bump auth.bootState)
  ihave #HkWin := freshRestPr_authKitWin (GF := etcdDistGF) ρ.rd kF γA.ph.ls ρ.lw gr
  wp_apply HKt'
    $$ [HK Hopen Hhook Hwa HrbA HkIn]
    as %ast ⟨#HstExact, Hopen, Hhook, HkOut, %RD, %astl, %Hastl, HauthOn, HRDs, #HisReq, #HisAuth,
      #HstL, #HstLb, #HstPub, #HbBk, HAres, HcapM, #HAb, #HauR, #HauC, #HauSK, #Hbc⟩
  · iframe Habbe Hablg HB HkWin
    iframe Hapkg HK Hopen Hhook Hwa HrbA HkIn Hzlg
    -- (auth-schema-srv A7) the realization's package initialization
    isplitr
    · iPkgInit
    isplitr
    · iPkgInit
    ipureintro
    refine ⟨by omega, Htpnn, Hab, Or.inl ⟨?_, ?_, ?_, rfl, rfl⟩, HauB, HauUB, HauRB⟩
    · rw [GMap.lookup_insert_ne _ _ (by decide)]; exact Or.inl (hDl go!"auth" (by decide))
    · rw [GMap.lookup_insert_ne _ _ (by decide)]; exact hDl go!"authUsers" (by decide)
    · rw [GMap.lookup_insert_ne _ _ (by decide)]; exact hDl go!"authRoles" (by decide)
  (try wp_auto)
  ihave HleaseCell := rbCell_authBucketsAfter d.γB _ $$ HleaseCell
  ihave Hrbo := authKitOut_join_protected M d _ $$ [Hrbo HkOut]
  · iframe Hrbo HkOut
  -- (E3u) the start's auth state published, for the applied index's invariant
  imod authApplyResPre_publish M astl _ _ RD $$ HstPub HAres with ⟨HAres, #Hpub0⟩
  -- the compactor (`if num := cfg.AutoCompactionRetention; num != 0 { srv.compactor, err =
  -- v3compactor.New(…, srv.kv, srv) … }`): off, none; on (M2), `v3compactor.New`'s (in revision
  -- mode, no error), over the server's KV and itself, the resource its calls borrow `srvCompactR`'s
  -- (at the names here: the environment is built below)
  ipersist Logger
  ipersist AutoCompactionMode
  ipersist num
  ipersist kv
  wp_join iprop(err_ptr ↦ GoInterface.nil ∗ srv_ptr ↦ s ∗ ∃ cpv : GoInterface,
      s.[EtcdServer, go!"compactor"] ↦ cpv ∗ compactorOk cpv ∗
      (⌜cpv = GoInterface.nil⌝ ∨ ⌜cfg.AutoCompactionRetention' ≠ W64 0⌝ ∗
        -- (K1, 2026-11-04) the mode's permit, from the compactor's slot where it is built
        ⌜if cfg.AutoCompactionMode' = go!"revision" then
            0 ≤ sint.Z cfg.AutoCompactionRetention' ∧
              ((ρ.rd.kv.cret : Nat) : Int) ≤ sint.Z cfg.AutoCompactionRetention'
          else ρ.rd.kv.cret = 0⌝ ∗ ∃ (T : IProp etcdDistGF) (γf : GName),
        v3compactor.compactorOk cpv T (v3compactor.runPre
          ⟨srvRevLb ({ E₀ with kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, Nx := srvApi.kvNx ρ.rd, RD := RD } : apply.AEnv etcdDistGF), interface.mkOk (go.GoType.PointerType
              go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws,
            interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s,
            srvCompactR s ({ E₀ with kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, Nx := srvApi.kvNx ρ.rd, RD := RD } : apply.AEnv etcdDistGF)⟩
          (v3compactor.modePermit cfg.AutoCompactionMode' (srvRevLb ({ E₀ with kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, Nx := srvApi.kvNx ρ.rd, RD := RD } : apply.AEnv etcdDistGF))
            (sint.Z cfg.AutoCompactionRetention') γf)) ∗ T))
    with [err srv compactor] as ⟨err, srv, %cpv, compactor, #Hcpok, Hcpt⟩
  · -- `num == 0`: no compactor
    iframe err srv
    iexists _
    iframe compactor
    isplitr
    · iunfold compactorOk; ileft; ipureintro; rfl
    ileft; ipureintro; rfl
  · -- `num != 0`: by the compactor's slot (`v3compactor.bootCfg_build`), `v3compactor.New` in
    -- revision or periodic mode, and the mode's permit (at any compaction mode since the `cmp`
    -- removal's Stage B)
    obtain ⟨Hmode', hPer, Hcrm⟩ := v3compactor.bootCfg_build Hcb
      (by first | exact Hif | simpa using Hif | (intro h; exact Hif (by simp [h])))
    ihave #Hcppkg : isPkgInit (PROP := IProp etcdDistGF)
        pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3compactor $$ []
    · iPkgInit
    have hNew := h31 cfg.Logger' cfg.AutoCompactionMode' cfg.AutoCompactionRetention'
        ⟨srvRevLb ({ E₀ with kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, Nx := srvApi.kvNx ρ.rd, RD := RD } : apply.AEnv etcdDistGF), interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws,
          interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s,
          srvCompactR s ({ E₀ with kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, Nx := srvApi.kvNx ρ.rd, RD := RD } : apply.AEnv etcdDistGF)⟩
        hPer
    simp only at hNew
    wp_apply hNew $$ [] as %cp %cperr Hcp
    · iframe #; iapply zapLoggerOk_orNil; iexact Hzlg
    icases Hcp with (⟨%Hcpe, %T, %γf, #Hcpo, HT⟩ | %Hcpe)
    rotate_left
    · rcases Hmode' with h | h
      · exact absurd h Hcpe.2.2
      · exact absurd h Hcpe.2.1
    subst Hcpe
    (try wp_auto)
    isplitr
    · ipureintro; rfl
    iframe err srv
    iexists cp
    iframe compactor
    isplitr
    · iunfold compactorOk; iright; iexists T, _; iexact Hcpo
    iright
    isplitr
    · ipureintro
      first | exact Hif | simpa using Hif | (intro h; exact Hif (by simp [h]))
    isplitr
    · ipureintro; exact Hcrm
    iexists T, γf
    iframe Hcpo HT
  -- the auth store's reader slots: one for the auth applier (2026-11-01, J8a; since P6.2 the apply
  -- thread's auth row's, what the store's `Recover` reads a snapshot's backend with), one for the
  -- KV's (D14i)
  -- (P1/N4) of the auth store's supply, `authRdN - 1` tickets
  have hAN : backend.authRdN = 2 ^ 28 + 128 := rfl
  iunfold authRdSupply at HRDs
  icases replicate_take1 _ _ (by omega) $$ HRDs with ⟨HRD, HRDs⟩
  icases replicate_take1 _ _ (by omega) $$ HRDs with ⟨HRD2, HRDs⟩
  -- (M2) one for the compactor's calls (`srvCompactR`) (until per-type stage B3 also 64 for request
  -- goroutines: the gRPC runs borrow the revocation's inner pool)
  icases replicate_take1 _ _ (by omega) $$ HRDs with ⟨HRDC, HRDstock⟩
  -- `srv.restoreAlarms()`
  isimp only [show (2 : Nat) = 1 + 1 from rfl] at Hwb
  icases (ownToks_add 1 1 d.γB.wb).1 $$ Hwb with ⟨Hwb, Hwal⟩
  ihave Hrbo := backend.rbOwnIn_part (GF := etcdDistGF) _ _ _ $$ Hrbo
  -- (D67 lead 23, codex-1 #92 7681585391) the open's alarm observation, at the auth resource of the mode `on γa` (`HM0`)
  -- and the raft log's empty lower bound (`Hrlb0`); it gives the auth resource back with the backend's handover part
  ihave HAresO : authApplyResPre (.on γa) astl (auth.bump auth.bootState) d RD $$ [HAres]
  · rw [← HM0.2.1 trivial]; iexact HAres
  ihave #HlogC : srvRLogLb ⟨C.γ, [], W64 0⟩ [] $$ []
  · iExactEq Hrlb0; rw [hra] <;> rfl
  ihave HleaseCell : backend.rbCell true d.γB mvcc.leaseName restBootBk $$ [HleaseCell]
  · rw [← restBootBk_of_fresh d D HDr]
    iapply (backend.rbCell_congr true d.γB mvcc.leaseName
      (authBucketsAfter ((backend.rbData d.P D).insert go!"lease" ∅))
      ((authBucketsAfter ((backend.rbData d.P D).insert go!"lease" ∅)).insert go!"alarm" ∅)
      (by symm; exact GMap.lookup_insert_ne _ _ (by decide))).1 $$ HleaseCell
  ihave HaK := fresh_alarm_obs C (X04.image cn dep bl) X04.sameImage L γds γt g
      (γo, i0, rF, γcD) ρw (X04.seamLbStar cn dep i L γt) d γ.cl ρ.lw gr γA
      iprop(True ∗ batchWrites ρ.lw γA.ph.q γA.ph.m0.1) Pkh ρ.rd kF gic gout γo Hk
      (srvOpenQ M) γa astl RD mvcc.api.mvccApi_mvccImage_fresh_law_holds hkvF
      (by rw [HρRaft]) Hci0 (schema.kb_RB d)
      $$ Hstore Hph Hrel [] HlogC HAresO HcoldPub HleaseCell
  · iExactEq Hcmt; rfl
  -- The alarm commit lends the MVCC writer to both observations. Keep
  -- the registration for Snapshot and pass the writer on to fresh activation.
  let regPost := iprop(mvcc.api.mvccBackend (GF := etcdDistGF) γm mvcc.api.TimerSlot.callerShare
    (mvcc.api.etcdStorage dkF) PkMV ∗ □ mvcc.api.mvccRegd dkF)
  let alarmPost := iprop(authApplyResPre (GF := etcdDistGF) (.on γa) astl (auth.bump auth.bootState) d RD ∗
    ghostVar g.γv (1 : Qp).half (BornPh.running none none 0 (γo, i0, rF, γcD) false (some ρw)) ∗
    bootClosed g.γb ∗ freshRestHot gr ∗ backend.rbCell true d.γB mvcc.leaseName restBootBk)
  wp_apply (h32 s cfg.Logger' d (mvcc.api.mvccW d.gx) PkMV (srvOpenQ M) _
      (DFrac.own 1) (fun n => kitSet M n ∧ n ≠ mvcc.leaseName) (((((backend.rbData d.P D).insert go!"lease" ∅).insert go!"auth" authBoot).insert
        go!"authUsers" ∅).insert go!"authRoles" ∅)
      PrF
      iprop(regPost ∗ alarmPost)
      [] ⟨kitSet_of M _ (by simp [authBkts, auth.authBkts]), by decide⟩ HalB CorruptionCheck.noSpaceOnly_nil)
    $$ [Hopen Hwal Hwal2 HtokAl alarmStore be Hrbo HbkP Htok HaK HmB]
    as %aerr ⟨%Haerr, Hopen, HbkP, Htok, Hrbo, ⟨HregPost, HalarmPost⟩, HtokAl, be, %alst, %Halnn, alarmStore, #HalS, HalOn, #HalA⟩
  · iframe #
    unfold backend.wbTok
    rw [← Hbe0]
    -- (2026-11-02, the backend-auth-split stage) at every bucket (P5: the mode's, `kitSet`), with
    -- the backend's reader pool and the constructing thread's token, given back; (alarm-noax) the
    -- second write-back token and the alarm bucket's claim tokens, given back
    iframe Hopen Hwal alarmStore be Hrbo HbkP Htok HtokAl
    isplitl [Hwal2]
    · iExactEq Hwal2; rfl
    have hal : ((((((backend.rbData d.P D).insert go!"lease" ∅).insert go!"auth" authBoot).insert
        go!"authUsers" ∅).insert go!"authRoles" ∅).lookup go!"alarm").getD ∅ = alarmBk [] ∧ ([] : AlarmSet).Nodup := by
      rw [GMap.lookup_insert_ne _ _ (by decide), GMap.lookup_insert_ne _ _ (by decide),
        GMap.lookup_insert_ne _ _ (by decide), GMap.lookup_insert_ne _ _ (by decide)]
      exact ⟨hDl go!"alarm" (by decide), List.nodup_nil⟩
    isplitr
    · ipureintro; exact hal
    isplitr
    · iapply freshRestPr_rbUpdS_alarm ρ.rd kF γA.ph.ls ρ.lw gr _ _
        ⟨kitSet_of M _ (by simp [authBkts, auth.authBkts]), by decide⟩
    rw [alarmBk_nil, restBootBk_of_fresh d D HDr]
    ihave HaK : backend.alarmSyncObs d.γB d.P (mvcc.api.mvccW d.gx) PkMV PrF d.be
        (srvOpenQ M) (fun n => kitSet M n ∧ n ≠ mvcc.leaseName) restBootBk alarmPost $$ [HaK]
    · iExactEq HaK
      rw [HM0.2.1 trivial] <;> rfl
    iunfold backend.alarmSyncObs at HaK
    iunfold backend.alarmSyncObs
    iintro Hidle
    ihave HaK := HaK $$ Hidle
    iunfold backend.batchSyncObs at HaK
    iunfold backend.batchSyncObs
    iintro %st %tx %db %hfin Hphys Hghost HW HPk HPr Ho Hnc
    imod mvcc.api.mvccApi_mvccRegd_open_law_holds
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws)
      γm mvcc.api.TimerSlot.callerShare dkF PkMV $$ [$HisKV $HmB $HW] with ⟨HmB, HW, #Hreg⟩
    imod HaK $$ %st %tx %db %hfin Hphys Hghost HW HPk HPr Ho Hnc with
      ⟨Hphys, Hghost, HW, HPk, HPr, Ho, Hnc, Hidle, Hfresh⟩
    imodintro
    unfold regPost
    iframe Hphys Hghost HW HPk HPr Ho Hnc Hidle HmB Hreg Hfresh
  icases HregPost with ⟨HmB, #HregSnapshot⟩
  ihave HobsSnap : iprop(⌜∃ voter, γ.vs = [voter]⌝ -∗
      backend.SnapshotPipe.observedBackend dkF restore.bootImage) $$ [Hsnapshot]
  · iintro %hok
    have he : ∃ id, ρ.rd.raft.raft.vs = [id] := by rw [HρRaft]; exact hok
    isimp only [freshSnapshot, ite_eq_left he] at Hsnapshot
    iunfold snapshotAtOpen at Hsnapshot
    ihave #Hsnapshot := Hsnapshot
    iapply Hsnapshot $$ %d.be [] []
    · iintro !>; iExactEq HregSnapshot; rfl
    iExactEq HB; rfl
  unfold alarmPost
  icases HalarmPost with ⟨HAresO, Hph, #Hclosed, #Hhot, HleaseCell⟩

  ihave HAres : authApplyResPre M astl (auth.bump auth.bootState) d RD $$ [HAresO]
  · rw [HM0.2.1 trivial]; iexact HAresO
  -- the rest buckets after the constructors: the boot state's
  rw [alarmBk_nil, restBootBk_of_fresh d D HDr]
  clear hDl HDr
  -- (2026-11-02, the backend-auth-split stage) `NewAlarmStore` returns no error (the alarm bucket
  -- is empty), so `restoreAlarms` does not; the tracked buckets idle, as the rest resource holds
  -- them below
  subst Haerr
  (try wp_auto)
  -- `srv.uberApply = srv.NewUberApplier()`: its contract given once the hook is installed
  ipersist alarmStore
  ipersist authStore
  ipersist lessor
  ipersist cluster
  ipersist consistIndex
  ipersist QuotaBackendBytesS
  ipersist WarningApplyDurationS
  -- (prove-ps2-promote) the bounds `Promote`'s sort needs, from the construction's
  have Hb30 : threadBound etcdDistGF ≤ 2 ^ 30 - 1 := by omega
  ihave #Hlok : lessorOk ρ.rd.kv ρ.rd.kv.lg ρ.rd.kv.au (lease.lessorIface lp) $$ []
  · iapply lessorOk_of_lessorInv h57 h58 h59 Hb30 Hrb lp γl ρ.rd.kv ρ.rd.kv.lg ρ.rd.kv.au
    iframe Hlexp Hlcfg Hlinv Hlspkg HlPool
  -- (lease timing S5 stage B, 2026-12-06) the claim fields' invariant (`srvLeaseClaimInv`): no claim
  -- applied, the lessor not promoted by one; `LeasePromoteExtension` read-only (`bootCfgOk`'s)
  -- (the claim tie's ghost, ledger 2026-12-07) the claim ghost `γcl` at `0`: half in the invariant, half the
  -- apply thread's (`loadLeaseClaim`'s, then `srvRest`'s)
  -- Keep the fresh-cell name for the handover before allocating the claim ghost.
  let γclF := γcl
  imod (dghostVar_alloc (GF := etcdDistGF) (W64 0)) with ⟨%γcl, Hcl⟩
  icases (dghostVar_split (GF := etcdDistGF) γcl (W64 0) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)) $$ [Hcl]
    with ⟨HclI, HclA⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hcl
  imod (inv_alloc srvLeasePrimaryN ⊤ iprop(∃ (pl : Loc) (m c : w64),
      sync.atomic.ownPointer (T' := leaseClaim) (srvClaimLatestAddr s) (DFrac.own 1) pl ∗ claimPtrAt pl c ∗
      dghostVar γcl (DFrac.own (1 : Qp).half) c ∗
      sync.atomic.ownUint64 (srvClaimMineAddr s) (DFrac.own 1) m ∗ claimMineTie ρ.rd.kv s m)) $$ [leaseClaimLatest leaseClaimMine HclI]
    with #Hlcinv
  · inext; iexists null, W64 0, W64 0
    isplitl [leaseClaimLatest]
    · rw [sync.atomic.ownPointer_unseal]; unfold sync.atomic.ownPointerDef
      iExactEq leaseClaimLatest; first | rfl | simp
    isplitr
    · iunfold claimPtrAt; ileft; ipureintro; exact ⟨rfl, rfl⟩
    iframe HclI
    isplitl [leaseClaimMine]
    · rw [sync.atomic.ownUint64_unseal]; unfold sync.atomic.ownUint64Def
      iExactEq leaseClaimMine; first | rfl | simp
    -- (#90 r46) the own claim `0`: its tie holds trivially
    iunfold claimMineTie; ileft; ipureintro; rfl
  imod sync.init_Mutex iprop(True) ⊤ _ $$ leasePrimaryMu [] with #Hlpm
  · inext; itrivial
  ipersist LeasePromoteExtensionS
  ihave #Hlci : srvLeaseClaimInv (GF := etcdDistGF) s γcl ρ.rd.kv $$ []
  · iunfold srvLeaseClaimInv
    iframe Hlcinv Hlpm
    iexists _
    iframe LeasePromoteExtensionS
    -- (pg52, ledger 2026-12-11 pg51 (2)) the extension is the cluster's `D` (`lease.minTTLCfg_D`)
    ipureintro; exact ⟨Hbco.2.2.2.2.2.2.2, lease.minTTLCfg_D cfg Hmtc⟩
  -- `srv.loadLeaseClaim(srv.be)` (the fork's): its read through the backend's shared read transaction
  -- (`bk_metaReadTxAnyX`), on the meta reader's token (`HrtX`, lent and given back)
  ihave #Hschpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  -- (claim tie step 4, G1(a) part 2) the client's half of the backend's open-value keys' flag at `0`, with the
  -- open's record (the constructor's, `boot_storage`'s): lent to the loader's reader with its token
  ihave HnOk : backend.okCl (GF := etcdDistGF) d.γB d.P D $$ [HnOk]
  · iExactEq HnOk; rfl
  iunfold backend.okCl at HnOk
  icases HnOk with ⟨HokO, #HokP⟩
  -- (the claim tie's ghost) the claim loaded is the empty log's (the fresh file's meta keys `γA.m0 = (0, 0)`)
  wp_apply (hLLC none s ρ.rd.kv γcl ρ.rd.kv.lg ρ.rd.kv.au _ _ iprop(mvcc.bkRTx d.γB d.P d.be ∗ backend.okOwn d.γB 0) (W64 0) ρ.rd []
      (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes)
      (by rw [claimNum_metaEmpty HmEmpty, srvClaimM_pre_nil _ _ (by rw [HρRaft])]; rfl))
      $$ [HrtX HokO HclA] as ⟨⟨HrtX, HokO⟩, HclA⟩
  · dsimp only
    iframe # HclA
    isplitl [HrtX HokO]
    · iframe HokO; iunfold mvcc.bkRTx; iunfold apply.bkRT at HrtX; iExactEq HrtX; rfl
    iintro !> %Φ' !> - HΦ'
    wp_apply (h61 d.γB d.P _ _ PrF d.be) $$ [$HB] as %rt #Hrtf
    iapply HΦ'
    iapply (bk_claimReadTxV h69 h70 h71 h46 h47 h48 d (by first | exact Hci0 | exact HhP) _ _ d.be rt D PrF)
    iframe Hbkpkg Hschpkg HB Hrtf HokP
  ihave HclA : dghostVar (GF := etcdDistGF) γcl (DFrac.own (1 : Qp).half) (srvClaimM ρ.rd []) $$ [HclA]
  · iexact HclA
  ihave HrtX : apply.bkRT (GF := etcdDistGF) ({ d with cm := true } : mvcc.KBReal) $$ [HrtX]
  · iunfold apply.bkRT; iunfold mvcc.bkRTx at HrtX; iExactEq HrtX; rfl
  (try wp_auto)
  -- (2026-11-01, J8a-5) the store at the start's alarm set: `Get` answers of it under the user's half
  ihave #Hv3apkg : isPkgInit (PROP := IProp etcdDistGF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm $$ []
  · iPkgInit
  ihave #Hget := alarmGetIs_st hAG alst d.be [] $$ [$Hv3apkg $HalS]
  ihave #HquotaBe := apply.quotaBackend_of_isBackend _ _ _ _ _ PrF $$ HB
  wp_apply (h33 s cfg.Logger' alst bc.cl' _ _ _ _ _ _ cfg.QuotaBackendBytes'
      cfg.WarningApplyDuration' (DFrac.own 1) (alarmSt alst d.be []) []) $$ [be HalOn]
    as %ua ⟨be, HalOn, %up, %uopts, %Hua, %Huopts, Hulate⟩
  · iframe #; iframe be HalOn
  (try wp_auto)
  -- the checkpointer: none, the `LeaseCheckpoint` feature off (`Hlcp`; stage B3, 2026-11-12)
  wp_apply (h21 _ _ _ (some false)) as %fe %Hfe
  · iframe ServerFeatureGateS Hfg Hlcp; ipureintro; simp [serverFeatures]
  obtain rfl := Hfe false rfl
  (try wp_auto)
  -- the post-lock hook: `srv.be.SetTxPostLockInsideApplyHook(srv.getTxPostLockInsideApplyHook())`
  ihave #HsCI : isServerCI s γA cil γ.cl TRow.triv LkW (ciSavedFreshAt gBoot ρ.lw γ.cl) $$ []
  · iunfold isServerCI
    rw [← Hci.1]
    iframe consistIndex HbtEnd
    isplitr; · iExactEq HisCI; rfl
    iExactEq Hcons; rfl
  wp_apply (EtcdServer.wp_compactionPostLockFresh gBoot (1 : Qp).half.half s γA cil γ.cl
      (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))) ρ.rd ρ.lw kF γil
      (freshClaimRow_access γ.cl none ρ.lw IrR QR γA d.γB d.P iprop(True) (fun _ => iprop(True))))
    as %hook ⟨%Hhknn, #HhksF⟩
  · iExactEq HsCI; rfl
  ihave #HhksR : hookWithNames γA (crHookAt (freshCITriple ρ.lw) (1 : Qp).half.half)
      γA cil γ.cl (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))) ρ.lw #hook $$ []
  · simp only [hookWithNames, ↓reduceIte]
    iexact HhksF
  (try wp_auto)
  wp_apply (h35 d.γB d.P (mvcc.api.mvccW d.gx) PkMV PrF d.be (srvOpenQ M) func.nil hook)
    $$ [Hopen Hhook Hwb] as ⟨Hopen, Hhook⟩
  · iframe HB
    unfold backend.wbTok
    iframe Hopen Hhook Hwb
  imod (backend.plHook_persist (GF := etcdDistGF) d.γB hook) $$ Hhook with #Hhook

  ihave #Hhooks : backend.plHookRO ({ d with cm := true } : mvcc.KBReal).γB hook $$ []
  · iExactEq Hhook; rfl
  (try wp_auto)
  -- the transport
  ihave #Hcfgpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hmbpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Hrhpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp $$ []
  · iPkgInit
  ipersist ElectionTicks
  ipersist TickMs
  wp_apply h36 as %pdt -
  · iframe TickMs ElectionTicks
  (try wp_auto)
  wp_apply h37 as -
  · iframe Hcid
  (try wp_auto)
  obtain ⟨Hrn1, Hrn5, Hrn6, Hrn7, Hrn8, Hrnν, Hrnsd, Hrnsdo, Hrnss, Hrna0, Hrnt0, HrnSnapZero, HrnK0, Hrn10, Hrn11, Hrn12, Hrn13, Hrn14⟩ := Hrnames
  -- (2026-10-27) the cluster's kind, at the wrapper's names
  ihave #Hkind : srvClusterOk γrn.srv $$ []
  · ihave #Hsrl' := Hsrl
    iunfold srvRaftLogInv at Hsrl'
    icases Hsrl' with ⟨-, #Hcl0, -⟩
    rw [srvClusterOk_congr γrn.srv ρ.rd.raft (by simp [Hrn1, HρRaft])]
    iexact Hcl0
  -- (D21 M2) what the transport's calls into the server read (`srvProcOk`): the wrapper's
  -- fixed fields split off its struct (the node's among them), the member id, the stats
  imod rnFixed_split (srvRAddr s) rvr $$ r with ⟨#Hfix, Htrf, HlatestTs, Hreplay⟩
  ihave #HNodeC : rnNodeAddr (srvRAddr s) ↦□ rnNodeIface γrn $$ []
  · rw [← Hrn14]
    iunfold rnFixed at Hfix
    iNamed Hfix
    iexact NodeC
  -- (2026-10-31) the WAL's open token (`bootOk`'s) at the wrapper's storage, split: the raft
  -- loop's half and the apply side's
  ihave Hwt : rnWalTok γrn (srvRAddr s) 1 $$ [Hwalo]
  · iunfold rnFixed at Hfix
    iNamed Hfix
    iunfold rnWalTok
    iexists rvr.raftNodeConfig'.storage'
    iframe storageC
    rw [Hrnν]; iexact Hwalo
  icases rnWalTok_split γrn (srvRAddr s) $$ Hwt with ⟨Hwth, Hwtl⟩
  -- (2026-11-03, R2b-1 stages 5-6) the shares: the apply side's with its token and the
  -- durability invariant, the loop's with the stop's claim, the metadata and the purge's right
  -- (wal-link L3) with the storage's contract and a reader token each (`NewStorage`'s)
  -- (I-W; WAL lead 80) the floor raise's witness from a non-empty handed log: trivial here
  ihave #Hhnw : □ (∀ l : List LogEntry, walCommitLb γrn.wal l -∗ ⌜l ≠ []⌝ -∗ (True : IProp etcdDistGF)) $$ []
  · iintro !> %l - -; itrivial
  -- (2026-12-28) a crash-mode member's directory is kept open for good (`snapDirInvL`)
  ihave #Hkpt := snapDirInvL_kept _ _ _ _ $$ Hsdir
  -- (2026-12-28) the member's snapshot directory, by raft's names for the wrapper
  have HslN : γrn.node.snapLoc γrn.id = some γd := by
    have h : γrn.id = id := by first | rw [Hrn5, Hrid] | rw [Hrn5, Hrid, Hid]
    rw [h, Hrn1]; first | exact Hsloc | (rw [Hid]; exact Hsloc) | (rw [← Hid]; exact Hsloc)
  -- a crash-mode member's directory is kept open for good: its shares are free
  ihave HshA := rnSnapShrOf_kept γrn.node γrn.id γd HslN $$ Hkpt
  ihave HshT := snapDirKeptD_shr γd (1 : Qp).half.half.half $$ Hkpt
  ihave #Hsdir := snapDirInvL_H _ _ _ _ $$ Hsdir
  ihave Hwth : rnWalTokA γrn (srvRAddr s) (1 : Qp).half (SdL L γf) $$ [Hwth Hwapp Hrd2 HshA]
  · iunfold rnWalTok at Hwth
    icases Hwth with ⟨%st0, #Hst0, Hwo⟩
    iunfold rnWalTokA
    iexists st0
    iframe Hst0 Hwo
    iunfold rnFixed at Hfix
    iNamed Hfix
    icombine storageC Hst0 gives %Hsteq
    have Hsteq' : st0 = rvr.raftNodeConfig'.storage' := by
      first | exact Hsteq.symm | exact Hsteq.2.symm
    rw [Hsteq']
    iframe Hrd2 HshA Hsws
    iframe Hwapp Hdur Hbcw Hhnw
    -- (d6 (3b) step 2; W45 Addendum 7) the own snapshot's evidence the caller's hook `Sd`, the WAL's hook trivial
    isplitr
    · iintro !> %j Hj; rw [Hrnsd, ← Hrnsdo]; iexact Hj
    isplitr; · ipureintro; exact Hrnsdo
    iintro !> %j -
    itrivial
  -- (CS-6) the loop's share without the stop's token (`rnWalTokLK`): the token goes to the keep row
  ihave Hwtl : rnWalTokLK γrn (srvRAddr s) $$ [Hwtl Hwpurge Hrd1]
  · iunfold rnWalTokLK
    iframe Hwtl Hbcw
    iunfold rnFixed at Hfix
    iNamed Hfix
    iexists rvr.raftNodeConfig'.storage', _
    iframe storageC Hrd1
    rw [Hrnν]
    -- (R2b-3b) the metadata names the member, the wrapper's id
    have hidr : γrn.id = id := by first | rw [Hrn5, Hrid] | rw [Hrn5, Hrid, Hid]
    rw [hidr]
    iframe Hwmeta Hwpurge
  ipersist memberID
  ipersist beHooks
  ipersist stats
  ihave #Hprocok : srvProcOk γn s id γd $$ []
  · iunfold srvProcOk
    iexists cfg.Logger', bc.cl', sstats, γrn
    rw [← Hid]
    iframe stats memberID HNodeC cluster lg HstepI Hrc Hkind Hzlg HssI
    ipureintro
    exact ⟨by rw [Hrn5, Hrid, Hid], Hssnn, by rw [Hγn.1, Hrn1],
      by rw [Hrn1]; (first | (rw [Hid]; exact Hsloc) | (rw [← Hid]; exact Hsloc) | exact Hsloc)⟩
  -- (D22 S-i) the member's snapshot directory, empty (a fresh data directory), for the
  -- transport's snapshot handler; no removal yet (`applySnapshot`'s, S-j); (2026-10-26, D22 J2) at
  -- the names raft's names give the member (`RaftNames.reSnapLoc`, `snapDir_init`)
  -- (2026-10-26, D22 J1a) with the member's removal fact (`snapRmM`, restart S6a; J0 item 3's
  -- `srvSnapRm` until then), over the member's removal counter `γt`, allocated here at `0`
  -- (restart S6a, M1) its ghost map named by the directory's right (`bootOk`'s `Hsdo`)
  -- (D6-T6) and the (open: F1 option 2) handle; the crash token's invariant (`snapDirKeep`) is the crash frame's,
  -- which this generation-0 proof does not thread yet (T7)
  -- (d4-hsc core, D5) `snapDir_init`'s inputs, from code's halves of the data directory's claims (`bootOkK`'s crash
  -- `HrDirs`) through the kit's law `Hsdir`, which leaves the stop image's directory row `Kl.RD`; the snapshot directory's
  -- crash token goes to the post (the plain start's keep row is the lender's)
  iclear Hsn
  -- (G2, F-B2 (a)) the snapshot directory's open handle is the data store's (the seam's post); the stop image's
  -- directory row is code's share `dataHalfKA` (`HrDirs`, D30 route (A))
  ihave #Hnro := srv_netRaftOk h90 h91 h92 h93 γn γd s id $$ [$Hpkg $Hprocok]
  generalize htr : «$r0_ptr» = t
  -- (rafthttp stage 6d) the member's URLs, read-only; it is a member of the directory (raft's peer)
  ihave #HpU : cfg.PeerURLs' ↦*□ U.peer $$ []
  · iunfold bootCfgRO at Hcfgro
    icases Hcfgro with ⟨#H, -⟩
    iexact H
  have Hdid : γn.dir id ≠ [] := by
    rw [Hγn.2]; exact (Hdirps.1 id).2 (Hrid ▸ Hrmem)
  -- (D22 J-T, 2026-10-27; D43 M5c until then: no pool, the transport frozen) the transport's pool
  -- of `R`s: four for each other member (`ps.filter (· ≠ id)`), the one remote a handler may add
  -- for it (W8: a member not a peer between the snapshot path's `RemoveAllPeers` and `AddPeer`s)
  have HLnd : (ps.filter (· ≠ id)).Nodup := Hrnodup.filter _
  have HLmem : ∀ f, f ∈ ps.filter (· ≠ id) ↔ f ∈ ps ∧ f ≠ id := by
    intro f; simp [List.mem_filter]
  have Hturls : trURLsOk (netRh γn) id U.peer :=
    trURLsOk_of_dir γn dir Hγn.2 Hdirok ps Hdirps.1 id (Hrid ▸ Hrmem) U.peer HpU HfU
  wp_apply (h38 γn t _ (srvLgReader s) γd RmD (config.snapDirOf cfg.DataDir') U.peer (ps.filter (· ≠ id))
      (1 : Qp).half.half.half)
    $$ [«$r0» Hlsf HshT] as %terr Htres
  · iframe «$r0»
    simp only
    rw [Hid]
    iframe Hnro Hss Hsdir HpU Hnet Hlsi Hlsf HrPool Hzlg HssI HshT
    isplitr
    · ipureintro; refine ⟨Hssnn, Hlsnn, ?_, ?_, Hdid, HLnd, Hturls, Hbco.2.2.2.2.2.1⟩ <;> first | rfl | trivial
    · ipureintro; exact HT
  icases Htres with (#HterrE | ⟨%Hterr, %c, %Hc, Htlive, Htoks, #HtrNet, #Htrr, -⟩)
  · -- the transport could not start: the error returned, the store and `b` closed
    ihave %Hterr := hA.ne terr $$ HterrE
    cases terr with
    | nil => exact absurd rfl Hterr
    | ok ei => ?_
    wp_auto_lc 1
    -- (R8) `kv.Close()` over mvcc's API (`KV.Close.contract`): the open token for the closed store
    wp_apply (h42 ws γm) $$ [Hopn] as Hcld
    · iframe #; iframe Hopn
    (try wp_auto)
    -- (R-D1; R8 over mvcc's API) `b.Close()` (deferred, after `kv.Close()`): the backend's whole
    -- open token, by the census (`stop_census_open`): every reader token of the store back, with
    -- the closed store and its backend share, gives the storage's shares; the apply thread's read
    -- token's share, the write budget's (no one registered, `srvWTPool_reclaim`)
    ihave Hrds : mvcc.api.mvccReaders γm (srvKeepRdN + srvRevokePoolN) $$ [HrdKeep HrdP]
    · iapply (hRS γm _ _).2; iframe HrdKeep HrdP
    ihave Hrds : mvcc.api.mvccReaders γm (srvKeepRdN + srvRevokePoolN + 1) $$ [Hrds HrdC]
    · iapply (hRS γm _ _).2; iframe Hrds HrdC
    ihave Hrds : mvcc.api.mvccReaders γm (srvKeepRdN + srvRevokePoolN + 1 + 1)
        $$ [Hrds HrdApp]
    · iapply (hRS γm _ _).2; iframe Hrds HrdApp
    ihave Hrds : mvcc.api.mvccReaders γm mvcc.api.mvccReaderN $$ [Hrds]
    · rw [hRN]; iexact Hrds
    iunfold apply.bkRT at HrtA
    icases HrtA with ⟨-, HoA⟩
    imod srvWTPool_reclaim ({ E₀ with γbe := γbe } : apply.AEnv etcdDistGF) γp _ _ $$ [Hlc1 HWreg HγbA]
      with HoW
    · iframe Hlc1 HWreg
      isplitr
      · iapply HWBp; ipureintro; rfl
      iexact HγbA
    -- the auth store abandoned: with every reader's ticket and the apply thread's resources, the
    -- realization's share of the open token back (`authAbandonM`), the constructors' half again
    ihave HRDa := rep_cons1 _ _ $$ HRDstock HRDC
    ihave HRDa := rep_cons1 _ _ $$ HRDa HRD2
    ihave HRDa := rep_cons1 _ _ $$ HRDa HRD
    ihave HRDa := rep_cast _ _ (backend.authRdN - 1) $$ HRDa []
    · ipureintro; rw [hAN]
    ihave HRDa : authRdSupply RD $$ [HRDa]
    · unfold authRdSupply; iexact HRDa
    iunfold authAbandonM at HAb
    imod HAb $$ %(auth.bump auth.bootState) HRDa HAres with HAo
    ihave Hhalf := authOpenM_join M d $$ [Hopen HAo]
    · iframe Hopen HAo
    -- (2026-11-29, the meta-read fix) with the meta reader's share, its slot not yet paid
    iunfold apply.bkRT at HrtX
    icases HrtX with ⟨-, HoX⟩
    ihave HbkP := backend.bkRPool_shares _ _ _ $$ [HbkP HoX HoB]
    · iframe HbkP HoX HoB
    icases HbkP with ⟨-, HoPs⟩
    ihave Hcen := stop_census_open hCR γm ({ d with cm := true } : mvcc.KBReal) mvcc.api.TimerSlot.callerShare
      PkMV $$ [HoA HoW Hhalf HoPs]
    · iframe HoA Hhalf HoPs
      iExactEq HoW; rfl
    imod Hcen $$ [Hcld Hrds HmB] with ⟨HoO1, -⟩
    · iframe Hcld Hrds HmB
    ipersist Hb
    ipersist Hsto
    wp_apply (hBSCM b bs sto bk d.γB d.P (mvcc.api.mvccW d.gx) PkMV PrF
      d.be (some i0)) $$ [HoO1]
    · iframe Hb Hsto Hbk HB HSC HoO1
      ipureintro; exact Hbe0
    iapply HΦ
    ileft
    iframe Htok HterrE
    ipureintro; rfl
  subst Hterr
  (try wp_auto)
  -- `for _, m := range b.cluster.remotes { if m.ID != b.cluster.nodeID { tr.AddRemote(…) } }`
  ihave %Hrmsl := ownSlice_len _ _ _ $$ Hrms
  ihave IH : iprop(∃ (n : w64) (mm : Loc), "i" ∷ i_ptr ↦ n ∗ "m" ∷ m_ptr ↦ mm ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z bc.remotes'.len⌝) $$ [i m]
  · iexists W64 0, _
    iframe i m
    ipureintro
    constructor
    · decide
    · have := Hrmsl.2; word
  -- the blank fields' leftovers (`"_" ∷ True`, anonymous) cleared, so `wp_for` can name the context
  rw [named_blank_clear (iprop(True) : IProp etcdDistGF)]
  iNamed
  wp_for IH
  have hEmpty : ¬ sint.Z n < sint.Z bc.remotes'.len := by
    have hl : (BitVec.toInt bc.remotes'.len).toNat = 0 := by
      unfold sint.nat at Hrmsl
      rw [← Hrmsl.1, Hrms0]; rfl
    have hle : sint.Z bc.remotes'.len ≤ 0 := Int.toNat_eq_zero.mp hl
    have := Hn.1
    omega
  wp_if_destruct
  · exact False.elim (hEmpty (by first | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)))
  try rw [if_pos (decide_eq_true Hif)]
  try wp_auto
  -- `for _, m := range b.cluster.cl.Members() { … tr.AddPeer(…) }`: (D21 M2) the members'
  -- records, each naming its member's own URLs (`bootOk`'s `Hmembers`, the directory `dir`)
  -- (2026-12-11) of the apply thread's members (`Hmem`), the boot members, the directory's (`Hmembers`)
  ihave %HmdB : iprop(⌜membersDirOk (memBoot γ.boot) ps dir⌝ : IProp etcdDistGF) $$ []
  · iexact Hmembers
  ihave #Hmbpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  icases Hmem with ⟨Hmem, Hvt⟩
  wp_apply (members_wp_dir hMem bc.cl' (memBoot γ.boot) ps dir HmdB) $$ [Hmem]
    as %msl ⟨%mps, %Hmps, Hmsl, Hmso, Hmem⟩
  · iframe #; iframe Hmem
  icombine Hmem Hvt as Hmem
  ihave %Hmsll := ownSlice_len _ _ _ $$ Hmsl
  simp only [List.length_map] at Hmsll
  have Hpsl : mps.length ≤ 2 ^ 20 := by
    have h := congrArg List.length Hmps
    simp only [List.length_map] at h
    omega
  obtain ⟨Hcl, Hcd, HcR, HcL, Hcq⟩ := Hc
  simp only at Hcl
  rw [Hid] at Hcl
  -- (rafthttp stage 6d) the loop's invariant: the ids `AddPeer` was called for (`L`, with the
  -- transport's live state), each other member's so far
  -- The peer loop binds L to the list of active IDs.
  let Lgen := L
  ihave IH2 : iprop(∃ (n : w64) (mm : Loc) (L : List w64), "i" ∷ i_ptr ↦ n ∗ "m" ∷ m_ptr ↦ mm ∗
      "Htlive" ∷ trLive γn t c L ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z msl.len ∧ L.length ≤ (sint.Z n).toNat⌝ ∗
      "%Hcov" ∷ ⌜∀ (k : Nat) (p : Loc × w64), k < (sint.Z n).toNat → mps[k]? = some p →
        p.2 ≠ id → p.2 ∈ L⌝) $$ [i m Htlive]
  · iexists W64 0, _, []
    iframe i m Htlive
    ipureintro
    refine ⟨⟨by decide, by have := Hmsll.2; word, by simp⟩, fun k p hk _ _ => ?_⟩
    exact absurd hk (by simp)
  -- the result's ghost state is allocated at the end (`wp_fupd`)
  iapply wp_fupd
  -- the loop gets what it reads only (`wp_for` generalizes the whole context into its invariant,
  -- and `wp_for_post` reframes it at every iteration); the rest waits after it, with the ids added
  wp_join (iprop(∃ (L : List w64),
      "b" ∷ b_ptr ↦ b ∗ "Hb" ∷ b ↦ bs ∗
      "nodeID" ∷ bs.cluster'.[bootstrappedCluster, go!"nodeID"] ↦ bc.nodeID' ∗ "tr" ∷ tr_ptr ↦ t ∗
      "Hmsl" ∷ msl ↦* List.map Prod.fst mps ∗
      "Hmso" ∷ ([∗list] p ∈ mps, memberDirIs dir p.fst p.snd) ∗
      "Htlive" ∷ trLive γn t c L ∗
      "%Hcov" ∷ ⌜∀ f, (netRh γn).member f → f ≠ id → f ∈ L⌝))
    at (App (App (App (Val doFor) _) _) _) with [b Hb nodeID tr Hmsl Hmso IH2]
    as ⟨%L, b, Hb, nodeID, tr, Hmsl, Hmso, Htlive, %Hcov⟩
  · wp_for IH2
    wp_if_destruct
    all_goals (try rw [if_pos (decide_eq_true Hif)])
    all_goals (try wp_auto)
    all_goals (try (replace Hif : sint.Z n < sint.Z msl.len := of_decide_eq_true (go.intoVal_inj Hif)))
    · obtain ⟨px, Hpx⟩ : ∃ px, mps[(sint.Z n).toNat]? = some px :=
        ⟨_, List.getElem?_eq_getElem (by unfold sint.nat at Hmsll; word)⟩
      have Hmx : (mps.map Prod.fst)[(sint.Z n).toNat]? = some px.1 := by
        rw [List.getElem?_map, Hpx]; rfl
      have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z msl.len := ⟨Hn.1, Hif⟩
      have Hn1 : (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 := by
        unfold sint.nat at Hmsll; word
      have Hpxps : px.2 ∈ ps := by
        rw [← Hmps]; exact List.mem_map.2 ⟨px, List.mem_of_getElem? Hpx, rfl⟩
      simp only [Hbnd, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index _ (sint.Z n) _ _ px.1 Hn.1 $$ [Hmsl] as Hmsl
      · iframe Hmsl; ipureintro; exact Hmx
      icases (BigSepL.bigSepL_lookup_acc_impl
          (Φ := fun _ (p : Loc × w64) => memberDirIs (GF := etcdDistGF) dir p.1 p.2) Hpx)
        $$ Hmso with ⟨Hmo, Hmso⟩
      iunfold memberDirIs at Hmo
      icases Hmo with ⟨%Hmnn, %mpu, %mcu, %mil, %mnm, %mpus, %mcus, Hmid, Hmpu, Hmil, Hmnm, Hmcu, Hmpus, Hmcus, %Hmok⟩
      (try wp_auto)
      wp_if_destruct
      · ihave Hmso : iprop([∗list] p ∈ mps, memberDirIs (GF := etcdDistGF) dir p.1 p.2)
            $$ [Hmso Hmid Hmpu Hmil Hmnm Hmcu Hmpus Hmcus]
        · ihave Hmso := Hmso $$ %(fun (_ : Nat) (p : Loc × w64) => memberDirIs (GF := etcdDistGF) dir p.1 p.2)
          iapply Hmso
          · iintro !> %k %y %_ %_ H; iexact H
          · iunfold memberDirIs
            isplitl []
            · ipureintro; exact Hmnn
            iexists mpu, mcu, mil, mnm, mpus, mcus
            iframe; ipureintro; exact Hmok
        have Hpid : px.2 = id := by rw [← Hid]; simpa using Hif
        wp_for_post
        iframe
        iexists n + W64 1, _, L
        iframe
        ipureintro
        refine ⟨⟨by word, by word, by omega⟩, ?_⟩
        rw [Hn1]
        exact membersCov_step mps id L L _ px Hpx Hcov (fun _ h => h) (fun h => absurd Hpid h)
      · have Hpid : px.2 ≠ id := by rw [← Hid]; simpa using Hif
        obtain ⟨Hne, Hpl, Hown, Hpm⟩ :=
          addPeer_dir γn dir Hγn.2 Hdirok ps Hdirps.1 px.2 Hpxps mpus Hmok
        wp_apply (h41 γn t c L px.2 mpu (DFrac.own 1) mpus Hne Hpl Hown
            (by rw [Hcl]; exact fun h => Hpid h.symm) Hpm) $$ [Htlive Hmpus]
          as ⟨Htlive, Hmpus⟩
        · iframe Htlive Hmpus
        (try wp_auto)
        ihave Hmso : iprop([∗list] p ∈ mps, memberDirIs (GF := etcdDistGF) dir p.1 p.2)
            $$ [Hmso Hmid Hmpu Hmil Hmnm Hmcu Hmpus Hmcus]
        · ihave Hmso := Hmso $$ %(fun (_ : Nat) (p : Loc × w64) => memberDirIs (GF := etcdDistGF) dir p.1 p.2)
          iapply Hmso
          · iintro !> %k %y %_ %_ H; iexact H
          · iunfold memberDirIs
            isplitl []
            · ipureintro; exact Hmnn
            iexists mpu, mcu, mil, mnm, mpus, mcus
            iframe; ipureintro; exact Hmok
        wp_for_post
        iframe
        iexists n + W64 1, _, L ++ [px.2]
        iframe
        ipureintro
        refine ⟨⟨by word, by word, by simp only [List.length_append, List.length_singleton]; omega⟩, ?_⟩
        rw [Hn1]
        exact membersCov_step mps id L (L ++ [px.2]) _ px Hpx Hcov
          (fun x hx => List.mem_append_left _ hx) (fun _ => List.mem_append_right _ (by simp))
    · wp_join_done
      iexists L
      iframe
      ipureintro
      exact membersCov_done γn dir Hγn.2 ps Hdirps.1 mps Hmps id L (sint.Z n).toNat
        (by have h1 : mps.length = (sint.Z msl.len).toNat := Hmsll.1; omega) Hcov
  -- `srv.r.transport = tr`; the result
  have hU64 : ∀ u : Loc, u ↦ (zero_val Perennial.sync.atomic.Uint64) ⊢
      sync.atomic.ownUint64 (GF := etcdDistGF) u (DFrac.own 1) (W64 0) := by
    intro u; rw [sync.atomic.ownUint64_unseal]; unfold sync.atomic.ownUint64Def; exact .rfl
  have hHalves : ∀ (γg : GName) (n : Nat), ghostVar (GF := etcdDistGF) γg 1 n ⊢
      ghostVar γg (1 : Qp).half n ∗ ghostVar γg (1 : Qp).half n := by
    intro γg n
    have h := ghostVar_split (GF := etcdDistGF) γg n (1 : Qp).half (1 : Qp).half
    rw [Qp.half_add_half] at h
    exact wand_entails h
  -- the transport, started: (rafthttp stage 6d) frozen, every other member a peer; the network's
  -- transport, its `Send` with the raft loop's key (fixed to it now)
  -- (D22 J-T, 2026-10-27: until then frozen here, D41) the transport stays live, the apply
  -- thread's (`srvApRes`). (Until J8a-7, 2026-11-01, opened here and the no-remote tokens
  -- collected, `srvTrTok`'s.)
  ihave #Hst : trState γn t c $$ [Htlive]
  · iunfold trLive at Htlive; icases Htlive with ⟨#H, -⟩; iexact H
  have HcLm : ∀ f, f ∈ c.L ↔ f ∈ ps ∧ f ≠ id := by
    intro f; rw [HcL, List.mem_filter]; simp
  ihave #Htrall0 := HtrNet
  imod (srvSendKey_fix γk s t c) $$ Hk with #Hkx
  ihave #Htrall : netTransport γn id (transportIface t) (srvTrKey γn γk) iprop(False) $$ []
  · rw [← Hcl]
    iapply netTransport_noStop
    iapply (netTransport_of_key γn c.lid (transportIface t) γk s t c HcR) $$ Hkx Htrall0
  -- the transport's reader tokens: the raft loop's key, `CutPeer`'s and `MendPeer`'s, and the
  -- requests' its handler serves
  icases replicate_take1 _ _ (by omega) $$ Htoks with ⟨HtokS, Htoks⟩
  icases replicate_take1 _ _ (by omega) $$ Htoks with ⟨HtokP, Htoks⟩
  icases replicate_takeN _ http.httpProcSlots _ (by omega) $$ Htoks with ⟨HtokServe, HtokRest⟩
  -- (rdslot, 2026-11-22) two more for the server's transport slots (`srvTrReader`): the
  -- compactor's (`srvCompactR`) and `adjustTicks`'s (`srvMonitorRes`); the rest for the inner pool
  icases replicate_take1 _ _ (by have := hMR; have := hHP; omega) $$ HtokRest with ⟨HtokC, HtokRest⟩
  icases replicate_take1 _ _ (by have := hMR; have := hHP; omega) $$ HtokRest with ⟨HtokA, HtokRest⟩
  ihave Hsend : srvTrKey γn γk $$ [HtokS]
  · iapply srvTrKey_of_trTok γn γk s t c HcR $$ [HtokS]
    iframe #
    iexact HtokS
  ihave HServe : srvServeSlots γn ⟨t, c⟩ $$ [HlgServe HtokServe]
  · unfold srvServeSlots srvServeRes
    simp only
    rw [HcR]
    iapply replicate_sep $$ [HlgServe HtokServe]
    iframe
  -- the read names
  iunfold srvReadNamesFreshNK at Hrd
  icases Hrd with ⟨Hcursor, Hap, Hcm, Hnot, Hlogs, Hpend, Hkhi⟩
  icases hHalves _ _ $$ Hkhi with ⟨Hkhi1, Hkhi2⟩
  ihave #Hrlb := Hrlb0
  ihave #HkvSG : srvApi.kvStoreInvG (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws) γm (srvApi.kvNx ρ.rd)
      (kvCpAt ρ.rd) E₀.γs $$ []
  · iExactEq HkvS; rw [srvApi.kvStoreInv_eq]; rfl
  ihave ⟨Hck, HckSl⟩ := apply.ckHalf_split γA.ph.ck _ $$ Hck
  ihave #Hcons : inv applyN (consInv γA TRow.triv (crLink ρ.rd ρ.lw kF γil)) $$ []
  · iExactEq Hcons; rfl
  imod freshPhaseTicket_publish Hp ρ.rd γA dR D0 E₀.γs ρ.lw gr ρw
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws)
      γm (1 : Qp).half.half kF γil ⟨W64 0, W64 0, W64 0, false⟩
      (by rw [HρRaft]) rfl rfl Hlog0
      $$ [$HstR $HkvS $HtimerR $Hhot $Hcons $HlwPub $HilK $Hthr $HbtEnd $Hrlb $HckSl $Hlwh $HcrBoot]
      with ⟨⟨%nmP, #HpubP, %HnmP⟩, HlhP, HlendW, HubP, #HilInst, Hthr, Hcr0, Hw0⟩
  ihave #HswF := fresh_selected_writer C γcD g.γb ρw gr rF γA d.γB d.P
      (mvcc.api.mvccW d.gx) PkMV Pkh PrF i0 (kbStageIC C g.γb) gic gout γo Hk
      $$ []
  · iframe Hhot
    iExactEq Hcmt; rfl
  rw [HρRaft] at HnmP
  imod applyRegd_of_threadQ (Rw := TRow.triv) γA (1 : Qp).half.half
      ⟨W64 0, W64 0, W64 0, false⟩ LkW $$ Hcons Hthr with ⟨Hthr, #HregPin⟩
  icases freshRestPr_published ρ.rd kF γA.ph.ls ρ.lw gr nmP $$ [$Hhot $HpubP] with ⟨#HtoPr, #HfromPr⟩
  ihave #HprReg := mvcc.api.prStamp_transport d.gx PrF (srvPrI ρ.rd kF γA.ph.ls)
    $$ [HprOpen HtoPr HfromPr]
  · isplitr; · iExactEq HprOpen; rfl
    iframe HtoPr HfromPr
  icases freshRest_backend ρ.rd kF γA.ph.ls ρ.lw gr nmP d.γB d.P (mvcc.api.mvccW d.gx)
      PkMV Pkh iprop(True) d.be Hk (some i0)
      $$ [$Hhot $HpubP $HBS $HSC] with ⟨#HBS, #HSC⟩
  ihave #HB := backend.isBackendS_isBackend d.γB d.P (mvcc.api.mvccW d.gx)
      PkMV Pkh iprop(True) d.be (srvPrI ρ.rd kF γA.ph.ls) $$ HBS
  ihave #HBs : backend.isBackend dR.γB dR.P (mvcc.api.mvccW d.gx) PkMV dR.be (srvPrI ρ.rd kF γA.ph.ls) $$ []
  · iExactEq HB; rfl
  ihave #HfzC : srvFreezeCert γA d.P (srvPrI ρ.rd kF γA.ph.ls) Hk $$ []
  · rw [HHk]
    iapply freshRest_freezeCert ρ.rd kF ρ.lw γil g.γb γA d.γB d.P HhP
      $$ [$Hcons $Hsrl $Hrel $HregPin]
  ihave Hw0 : srvApi.wStQ E₀.γs (1 : Qp).half.half.half ([[], []] : mvcc.Log) (-1) $$ [Hw0]
  · iExactEq Hw0; rfl
  imod srvApi.compactFloor_of_share Hp _ γm (srvApi.kvNx ρ.rd) (kvCpAt ρ.rd) E₀.γs
    (1 : Qp).half.half.half mvcc.api.mvccStart.crev $$ HkvSG Hcr0 with ⟨Hcr0, #Hfloor0⟩
  imod srvApi.writer_facts (srvApi.kvNx ρ.rd) (kvCpAt ρ.rd) Hp Hr _ γm E₀.γs [[], []] (-1)
    $$ HkvSG Hw0 with ⟨Hw0, #Hlb0, #Hnx0, -, -⟩
  have h0T : (∅ : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) =
      srvApi.itemsOfLog ([[], []] : mvcc.Log) := GMap.ext fun _ => rfl
  ihave Hlown := (lease.leaseOwn_eq h0T) $$ Hlown
  ihave Hst4 : ghostVar E₀.γs.st (1 : Qp).half.half (([[], []] : mvcc.Log), (none : Option (List mvcc.Change))) $$ [Hst4]
  · iExactEq Hst4; rfl
  imod (srvApi.tie_alloc (srvApi.kvNx ρ.rd)
      (clusterNoSnap ρ.rd.raft.raft.cl → decide (ρ.rd.kv.lm ≠ lease.Mode.none) = false) γl E₀.γs []
      ([[], []] : mvcc.Log) ([[], []] : mvcc.Log) none _ (List.prefix_refl _) rfl)
    $$ [HlWt Hlown Hst4] with ⟨%γwt, %s0, #HwTie, Hlown, HWt⟩
  · iframe Hlrdinv HlWt Hlown Hst4
    isplitr
    · imodintro; iexact Hnx0
    imodintro; iexact Hnx0
  ihave Hwb : |={⊤}=> ∃ wb : Option lease.LWin, ⌜ρ.rd.kv.lg = false → wb = none⌝ ∗
      lease.leaseOwnW γl [] (srvApi.itemsOfLog ([[], []] : mvcc.Log)) wb ∗ srvApi.winTok γwt wb $$ [Hlown HWt]
  · cases hlg : ρ.rd.kv.lg
    · imod (srvApi.tie_free (srvApi.kvNx ρ.rd) _ (fun _ => hlg) γl E₀.γs γwt [] _ _)
        $$ [$HwTie $Hlrdinv $Hlown $HWt] with ⟨Hlown, HWt⟩
      imodintro
      iexists none
      iframe Hlown HWt
      ipureintro; intro _; rfl
    · imodintro
      iexists _
      iframe Hlown HWt
      ipureintro; intro h; cases h
  imod Hwb with ⟨%wb, %Hwb, Hlown, HWt⟩
  let row := if ρ.rd.kv.lm = .revocable then some (liveRow (GF := etcdDistGF) ρ.rd.raft (memberDataNU cn dep bl i).γr ρ.rd.kv) else none
  let Eguard := (({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnAtH true M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := False, γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), lpRow := row, lpForce := srvLPForce s ρ.rd.kv (mvcc.api.mvccLeases γm) row, LE := srvLessorEpochAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, PrB := fun _ => srvPrI ρ.rd ρ.rd.raft.raft.boot.length γA.ph.ls } : apply.AEnv etcdDistGF) : apply.AEnv etcdDistGF)
  have hγs : envAgree (GF := etcdDistGF)
      Eguard E₀ :=
    -- (R8) the stand-in's witness the server's (`specG`'s premise `E₀.Nx = kvNxM ρ.rd`)
    ⟨rfl, HNx0.symm, rfl⟩
  -- (#90 S7b, pg34) T3′'s floor's `¼` of `γcl`, split off the apply thread's half (`loadLeaseClaim`'s), for the
  -- applied index's invariant (`appliedFloor`)
  icases (dghostVar_quarters _ _).2 $$ HclA with ⟨HclA, HclF⟩
  -- the indices
  imod (srvIndices_allocM true s
      Eguard ρ.rd ⊤
      (by rw [HρRaft]) (srvClaimM ρ.rd []))
    $$ [appliedIndex] [committedIndex] [term] Hap Hcm Hlogs Hpend [] Hrlb [] HclF
    with ⟨#Hai, Haown, #Hal0, #Hcmi, Hcmown, #Hti⟩
  · iapply hU64; iexact appliedIndex
  · iapply hU64; iexact committedIndex
  · iapply hU64; iexact term
  · rw [Hlog0]; iexact Hlb0
  · iapply appliedPubM_zero _ ρ.rd (by rw [HρRaft]) $$ Hrlb
    · iExactEq Hfloor0; rfl
    iExactEq Hpub0
    rfl
  -- the KV invariants
  imod (kvCertInvM_alloc true ρ.rd.raft ρ.rd.kv ⊤ (by rw [Hlog0]; simp)) $$ [Hcok] Hkhi1 Hrlb
    with #Hkci
  · iexact Hcok
  -- (m5a, the stop design (c)) the auth store's invariant out of the cap's resource, before the tie takes
  -- it: the stop's closer (`srvCleanupOn`)
  ihave HcapM2 : iprop(authCapM M astl ∗ ∃ R : IProp etcdDistGF, auth.authInv astl R (.on γa)) $$ [HcapM]
  · have hM := HM0.2.1 trivial
    subst hM
    iunfold authCapM at HcapM
    icases HcapM with ⟨Hcap, %R, #Hinv⟩
    isplitl [Hcap]
    · dsimp only [authCapM]
      isplitl [Hcap]
      · iexact Hcap
      · iexists R; iexact Hinv
    · iexists R; iexact Hinv
  icases HcapM2 with ⟨HcapM, %Rau, #HauInv⟩
  imod authHistTie_alloc (Eguard : apply.AEnv etcdDistGF) ρ.rd astl ⊤ $$ HcapM Hrlb
    with #Htie
  -- the mints
  have hργ : ρ.raft.raft = γ := by simp only [ReqNames.raft, HρRaft]
  imod (srvMintInv_alloc ρ ⊤) $$ [] [] with #Hmint
  · iexact Hpmint
  · iexact Hrdctx
  -- `lead`, `leadTimeMu`, `bemu`
  imod leadCell_alloc (srvLeadAddr s) γ.cl bc.nodeID' $$ [lead] with #HleadCell
  · iapply hU64; iexact lead
  ihave #Hlead := leadCell_read s _ _ $$ HleadCell
  ihave #Hsyncpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.sync $$ []
  · iPkgInit
  imod sync.init_RWMutex (leadTimeP s) (E := ⊤) (srvLeadTimeMuAddr s) $$ [leadElectedTime] leadTimeMu
    with Hltslots
  · inext; iunfold leadTimeP; iexists _; iexact leadElectedTime
  icases sync.ownRWMutex_slots_guard _ _ $$ Hltslots with ⟨Hltslots, #Hltg⟩
  -- (M2) one for the compactor's calls (`srvCompactR`)
  icases replicate_take1 _ _ (by omega) $$ Hltslots with ⟨HltC, HltRest⟩
  -- (D22 receiver epochs, S7b) half of `s.be` the apply thread's (`srvBeOwn`); until then (D19i
  -- part 2) kept out of `bemu` for good, the storage version monitor's
  icases (typedPointsto_dfractional (GF := etcdDistGF) (srvBeAddr s) (srvBeIface d.be)).dfractional
      (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) |>.1 $$ [be] with ⟨be, beA⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact be
  ihave #HroR : srvBeRO (GF := etcdDistGF) dR $$ []
  · iunfold srvBeRO
    iexists d.gx, PkMV, srvPrI ρ.rd ρ.rd.raft.raft.boot.length γA.ph.ls
    isplitr; · iexact HBs
    isplitr; · iexact Hhv
    isplitr; · iExactEq Hrdp; rfl
    isplitr; · iExactEq HnoC; rfl
    isplitr
    · ipureintro; exact ⟨HmB, HmrB⟩
    ipureintro; exact Hci0
  -- (#92 row 6b-1) `bemu`'s half of `γbe`: a quarter `bemuP`'s, a quarter the defragmentation cell's (closed)
  icases (dghostVar_split (GF := etcdDistGF) γbe (bkKey ({ d with cm := true } : mvcc.KBReal))
      (DFrac.own (1 : Qp).half.half) (DFrac.own (1 : Qp).half.half)) $$ [Hγbm] with ⟨Hγbm, HγbD⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hγbm
  imod sync.init_RWMutex (bemuP s γbe γlv) (E := ⊤) (srvBemuAddr s) $$ [be Hγbm HoB] bemu with Hbmslots
  · inext; iunfold bemuP; iexists ({ d with cm := true } : mvcc.KBReal)
    iframe be Hγbm
    isplitr [HoB]
    · iexact HroR
    -- (2026-12-05, `/version`'s item 1) `bemu`'s open share, the pool's freed one (`boot_storage`'s)
    ileft; iExactEq HoB; rw [bemuP_QpMul_one]
  imod SnapshotRow.newPin (GF := etcdDistGF) ρw with ⟨%p, HpinR, HpinTicket⟩
  ihave HbkPR : backend.bkRPool dR.γB dR.P dR.be $$ [HbkP]
  · iExactEq HbkP; rfl
  ihave HrtAR : apply.bkRT dR $$ [HrtA]
  · iExactEq HrtA; rfl
  imod freshStorage_to_guardedRow Hp backend.backend.wp_Snapshot s Eguard p ρ.lw ρw g_t dR PkMV rfl
    $$ [$HmB $HobsR $HretWR $HlhP $HlendW $HubP $HpinR $beA $HγbA $HroR $HbkPR $HrtAR $Hlv]
    with ⟨HmB, #HshS, HbeGuard⟩
  ihave HbeStart := guardedRow_to_crRestartRow backend.backend.wp_Snapshot s Eguard p ρ.lw $$ HbeGuard
  icases replicate_take1 _ _ hM1 $$ Hbmslots with ⟨Hbmr, Hbmslots⟩
  -- (D19g (b)) `v3rpc.Server`'s reader slot of `bemu`
  icases replicate_take1 _ _ (by omega) $$ Hbmslots with ⟨Hbmr2, Hbmslots⟩
  -- (per-type stage B2, r5 §3.2's row `bemu`) the gRPC run pool's raw stock (`srvServeStock`)
  have hPv : srvRevokePoolN = 268435455 := by unfold srvRevokePoolN backend.rdPoolN; omega
  icases replicate_takeN _ srvRevokePoolN _ (by rw [hPv]; omega) $$ Hbmslots with ⟨HbmP, Hbmslots⟩
  icases replicate_takeN _ srvRevokePoolN _ (by rw [hPv]; omega) $$ Hbmslots with ⟨HbmV, Hbmslots⟩
  -- (D19i part 2) the storage version monitor's
  icases replicate_take1 _ _ (by rw [hPv]; omega) $$ Hbmslots with ⟨HbmSV, Hbmslots⟩
  -- (#99 boot5) `monitorKVHash`'s (`srvCorruptRaw`)
  icases replicate_take1 _ _ (by rw [hPv]; omega) $$ Hbmslots with ⟨HbmK, -⟩
  -- the raft node, its transport installed
  ihave #Henv : rnEnvOk (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk) true) γrn $$ []
  · iapply (rnEnvOk_of_clusterM ρ E₀ (W64 0) (W64 0) bootKVOn γrn
      (by rw [Hrn1, hργ]) (by rw [Hrn6]; simp only [ReqNames.raft, HρRaft])
      (by rw [Hrn6]; simp [ReqNames.raft, HρRaft]) (by simp only [ReqNames.raft, HρRaft])
      (by rw [Hrn1, Hrule, Hc0]) id (srvTrKey γn γk) (srvTrStopK γk)
      (by rw [Hrn5, Hrid]))
    iframe Hkvinv Hsrl
    iapply clusterWorkloadOkM_of ρ E₀
    iframe Hkvinv Hsrl HNZ0
  -- (R2b-3d stage 5c) the `transport` field read-only before the install: the environment's
  -- `Stop` names it (`srvTrStop`)
  ipersist Htrf
  imod Hinst $$ %(srvRAddr s) %s %(interface.mkOk (go.GoType.PointerType api.rafthttp.Transport.ty) #t)
    [Henv] [Hcmi] [] [] [] [HlatestTs] [Hreplay] [] [Hrtm] %HtickB with ⟨#Hrn, Hrdone, #Hnodef, #Hprop, -⟩
  · iexact Henv
  · iexact Hcmi
  · simp only [srvErM]; iexact Hrdctx
  · iexact Hfix
  · iexact Htrf
  · iexact HlatestTs
  · iexact Hreplay
  · -- (D21 M2) the raft wrapper's messages carry their bundle into the network
    ihave #Htrall' : netTransport γn id (transportIface t)
        (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk) true).S
        (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk) true).ST
        (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk) true).SB $$ []
    · rw [show (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk) true).S = srvTrKey γn γk
        from rfl,
        show (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk) true).ST = srvTrStopK γk
        from rfl]
      -- (R2b-3d stage 5c) its `Stop` at the server's stop right (`srvTrStop`), the apply thread's
      -- live transport (until then `False`, `Htrall`'s)
      iapply (netTransport_srvTrStop hPeerStop hRemoteStop γn id γk (s, t, c.lid, c.γd, c.γs, c.γr, c.γv) s t
        rfl rfl)
      iframe Hrhpkg Hkx Htrf Htrall
      -- (2026-12-28) giving back the directory's share
      iintro !> Hsh
      simp only [srvErM]
      iunfold rnSnapShrOf
      iexists c.γd
      iframe Hsh
      ipureintro; simp only [ReqNames.raft, HρRaft]; rw [Hcd]; first | exact Hsloc | (rw [Hid]; exact Hsloc) | (rw [← Hid]; exact Hsloc)
    iapply isRNTransport_of_net γn id $$ [] Htrall'
    iintro !> %m HM
    simp only [srvErM]
    rw [Hγn.1, ← hργ]
    iapply (srvMsgNet_bundle _ id m) $$ [HM]
    iexact HM
  · iexact Hrtm
  -- (D17d) `run`'s snapshot contract, from the storage's snapshot token
  ihave Hgap : srvBuildGap s γrn ρ.rd.cursor (W64 0) (W64 0) $$ [Hsnone Hcursor]
  · iunfold srvBuildGap
    rw [Hrn8, show γrn.node.reg = MemStorReg.memStorRegName (GF := etcdDistGF) by rw [Hrn1]; rfl]
    ihave Honce := rnSnapOnce_of_tok h85 _ γrn (srvRAddr s) bv.storage' γs Hrn7 HrnSnapZero $$ Hpkg Hrn [] Hsnone [Hcursor]
    · rw [Hrn1]; iExactEq Hminv; rfl
    · iExactEq Hcursor; rfl
    iExactEq Honce; rfl
  ihave #Hrn' := Hrn
  iunfold isRaftNode at Hrn'
  iNamedPrefix Hrn' "N"
  -- the lessor
  -- (the lease-expiry plan's X4) at the environment's grant flag and the deployment's auth setting
  -- (no-mode N3 m5a)
  -- (R8) the lessor's and the auth store's apply contracts at the store's backend and the frozen
  -- hook (`snap_isApplyLessor`, `snap_isAuthStore`, as the snapshot walk's)
  ihave #HlinvM : lease.lessorInv lp (mvcc.api.mvccLeases γm) $$ []
  · rw [Hγl]; iexact Hlinv
  -- (#90 pg57 (3)) the lessor's minimum TTL cell (`NewLessor`'s), at the cluster's `mt` (`Hmteq`)
  ihave #Hlmt : lease.lF go!"minLeaseTTL" lp ↦□ ρ.rd.kv.lt.mt $$ []
  · rw [← Hmteq]
    first | iexact Hlmt0 | (iExactEq Hlmt0 <;> rfl)
  ihave %hprLive := srvPrI_ne_trivial (GF := etcdDistGF) ρ.rd ρ.rd.raft.raft.boot.length γA.ph.ls d
  have hrowMode : row ≠ none ↔ m = .revocable := by
    simp [row, lease.bootCfg_lm Hlbc]
  imod srvTag_boot Eguard ρ.rd [] m γl [] (srvApi.itemsOfLog ([[], []] : mvcc.Log)) wb
    Hγl (by rw [HρRaft]) hrowMode hprLive (fun _ _ => Iff.rfl)
    $$ [$Hlown $Hlrvk $Hlrdinv $Hrlb] with
      ⟨Hlown, Hlhandles, HdomGate, Htag, #HmemberTag⟩
  ihave #Hjournal : srvJournal Eguard ρ.rd $$ []
  · iunfold srvJournal; iintro !> %hm
    ihave Hmt := HmemberTag $$ %(show m = .revocable by rwa [← lease.bootCfg_lm Hlbc])
    iunfold etcd_dist.server.memberTag at Hmt
    icases Hmt with ⟨%hp,#Hmon⟩
    iframe Hmon; ipureintro; exact Or.inl hp.1
  ihave #Hapl := snap_isApplyLessorLegacy Eguard (U := membership.memUrls (memBoot γ.boot)) h49 h50 h51 h52 h53 h54 h55 h56 h95 M alst astl lp bc.cl'
      ({ d with cm := true } : mvcc.KBReal) γm (mvcc.api.mvccW d.gx)
      (PkMV) hook Hhknn HlP (srvPrI ρ.rd ρ.rd.raft.raft.boot.length γA.ph.ls)
    (fun h => False.elim (hprLive h)) $$ [$Hpkg $Hlbe $Hlcfg $Hlmt $HlinvM $HBs $Hhooks]
  ihave #Hast0 := snap_isAuthStoreNoRW M astl RD ({ d with cm := true } : mvcc.KBReal)
      (mvcc.api.mvccW d.gx) (PkMV) hook Hhknn
      (srvPrI ρ.rd ρ.rd.raft.raft.boot.length γA.ph.ls) $$ [$HisAuth $HBs $Hhooks]
  ihave #Hast : apply.isAuthStore ast (fun _ => PkMV) hook
      (srvBkTie ({ d with cm := true } : mvcc.KBReal)) RD M
      iprop(False) $$ []
  · rw [Hastl]; iexact Hast0
  -- the persistent fields
  ipersist reqIDGen
  ipersist firstCommitInTerm
  ipersist clusterVersionChanged
  ipersist errorc
  ipersist compactor
  ipersist MaxRequestBytesS
  ipersist ClientCertAuthEnabledS
  -- (D22 S-h) `s.inflightSnapshots`'s invariant, from the field's zero value
  ihave Hinfl0 : sync.atomic.ownInt64 (GF := etcdDistGF) (srvInflightAddr s) (DFrac.own 1) (W64 0)
    $$ [inflightSnapshots]
  · rw [sync.atomic.ownInt64_unseal]
    unfold sync.atomic.ownInt64Def
    rw [show ({ «_#0'» := zero_val _, «_#1'» := zero_val _, v' := W64 0 } : sync.atomic.Int64) =
      zero_val _ from rfl]
    iexact inflightSnapshots
  imod inv_alloc srvInflightN ⊤
    iprop(∃ n : w64, sync.atomic.ownInt64 (GF := etcdDistGF) (srvInflightAddr s) (DFrac.own 1) n)
    $$ [Hinfl0] with #HinflI
  · inext; iexists _; iexact Hinfl0
  ihave #Hinfl : srvInflight s $$ []
  · iunfold srvInflight; iexact HinflI
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨Hlr5, Hlgrs⟩
  icases replicate_take1 _ _ hM1 $$ Hfcnr with ⟨Hfcr, Hfcnr⟩
  -- (#102 item 11) `monitorClusterVersions`'s slot of the notifier
  icases replicate_take1 _ _ (by omega) $$ Hfcnr with ⟨HfcrM, -⟩
  -- (D19i part 2) the storage version monitor's `lgMu` reader slot
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨HlgSV, Hlgrs⟩
  -- (audit B4a) `monitorDowngrade`'s `lgMu` reader slot, and the monitors' configuration fields
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨HlgMon, Hlgrs⟩
  -- (M2) one for the compactor's calls (`srvCompactR`)
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨HlgC, Hlgrs⟩
  -- (per-type stage B2, r5 §3.2's row `lgMu`) `Start`'s counted stock of two (`srvServeBuilt`)
  icases replicate_take2 _ _ (by omega) $$ Hlgrs with ⟨HlgS1, HlgS2, Hlgrs⟩
  -- (#99 boot5) the corruption checks' five (`srvCorruptRaw`)
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨HlgK1, Hlgrs⟩
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨HlgK2, Hlgrs⟩
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨HlgK3, Hlgrs⟩
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨HlgK4, Hlgrs⟩
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨HlgK5, Hlgrs⟩
  -- (lease timing S5 stage B, 2026-12-07) `leasePrimaryLoop`'s (`srvLeaseLoopRes`)
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨HlgL, -⟩
  ipersist CorruptCheckTimeS
  ipersist DowngradeCheckTimeS
  ipersist MaxWALFilesS
  ipersist InitialElectionTickAdvanceS
  ipersist peerRt
  ihave #HpeerRt : srvPeerRt s $$ []
  · iunfold srvPeerRt
    iexists _
    iframe peerRt
    iexact Hprt
  ihave HMon : srvMonitorCfg s cfg $$ [HlgMon HtokA HfcrM]
  · iunfold srvMonitorCfg; rw [Hfgi]; iframe DowngradeCheckTimeS CorruptCheckTimeS ServerFeatureGateS MaxWALFilesS
    -- (rdslot) `monitorDowngrade`'s `lgMu` slot, `adjustTicks`'s transport slot and switch
    iunfold srvMonitorRes
    iframe HlgMon
    isplitl [HtokA]
    · iapply srvTrReader_of s (interface.mkOk (go.GoType.PointerType api.rafthttp.Transport.ty) #t)
        (transportTok γn t c) $$ [HtokA]
      isplitr; · iExactEq Htrf; rfl
      iframe Htrr HtokA
    isplitr
    · iexists _; iexact InitialElectionTickAdvanceS
    iunfold srvVersionMonitorRes
    iframe HpeerRt
    iexists _; iframe firstCommitInTerm HfcrM
  ipersist LoggerS
  ipersist MaxTxnOpsS
  ipersist WarningUnaryRequestDurationS
  ipersist MetricsS
  ipersist EnableDistributedTracingS
  ipersist TracerOptionsS
  ipersist MaxConcurrentStreamsS
  -- (J8a-3, 2026-11-01) the configuration read-only but for the two fields `start` writes
  -- (`SnapshotCount`, `SnapshotCatchUpEntries`): the rest persisted, and the whole struct back
  -- read-only from those two once `start` has persisted them (`srvSnapRO`'s rebuild)
  ipersist NameS
  ipersist DiscoveryCfgS
  ipersist ClientURLsS
  ipersist PeerURLsS
  ipersist DataDirS
  ipersist DedicatedWALDirS
  ipersist BackendBatchIntervalS
  ipersist BackendBatchLimitS
  ipersist BackendFreelistTypeS
  ipersist InitialPeerURLsMapS
  ipersist InitialClusterTokenS
  ipersist NewClusterS
  ipersist PeerTLSInfoS
  ipersist CORSS
  ipersist HostWhitelistS
  ipersist BootstrapTimeoutS
  ipersist AutoCompactionRetentionS
  ipersist AutoCompactionModeS
  ipersist CompactionBatchLimitS
  ipersist CompactionSleepIntervalS
  ipersist StrictReconfigCheckS
  ipersist AuthTokenS
  ipersist BcryptCostS
  ipersist TokenTTLS
  ipersist InitialCorruptCheckS
  ipersist CompactHashCheckTimeS
  ipersist PreVoteS
  ipersist SocketOptsS
  ipersist ForceNewClusterS
  ipersist LeaseCheckpointIntervalS
  ipersist EnableGRPCGatewayS
  ipersist WatchProgressNotifyIntervalS
  ipersist UnsafeNoFsyncS
  ipersist MemoryMlockS
  ipersist BootstrapDefragThresholdMegabytesS
  ipersist MaxLearnersS
  ipersist LocalAddressS
  ihave #HcfgRb : iprop(□ (∀ (sc scu : w64),
      srvCfgFieldAddr s go!"SnapshotCount" ↦□ sc -∗
      srvCfgFieldAddr s go!"SnapshotCatchUpEntries" ↦□ scu -∗
      srvCfgAddr s ↦□ ({ cfg with SnapshotCount' := sc, SnapshotCatchUpEntries' := scu } :
        go_etcd_io.etcd.server.v3.config.ServerConfig))) $$ []
  · iintro !> %sc %scu #Hsc #Hscu
    iapply typedPointsto_combine _ _ _ HCfgnn
    simp only [TypedPointsto.typedPointstoDef]
    rw [Hfgi]
    iframe #
  -- (2026-10-26, D22 J1a) what the snapshot path takes of the construction (`srvSnapBoot`,
  -- `SnapRO.lean`): its persistent bundle, the snapshot-taken counter's authority (J8a-6: no stock
  -- of `lgMu`'s reader slots any more, the snapshots' `AddPeer`s borrowing from the transport's pool)
  ipersist DataDirS
  ipersist snapshotter
  ipersist beHooks
  ihave %Hstpe := isWalStorage_ptr _ _ _ $$ Hsws
  obtain ⟨stp, Hstp⟩ := Hstpe
  ihave #HsroK : srvSnapROL RmD s cil Eguard ρ.rd $$ []
  · icases Hbh with ⟨%lgh, #Hbh'⟩
    ihave #Hfix' := Hfix
    iunfold rnFixed at Hfix'
    iNamed Hfix'
    iunfold srvSnapROL
    imodintro
    iexists cfg, bs.ss', bk.beHooks', lgh, stp, γd, bc.nodeID', alst, astl, lp, bc.cl', ps, dir, ({ d with cm := true } : mvcc.KBReal)
    simp only
    ihave #HszS := keySized_withCm d true $$ Hsz
    rw [← Hstp, ← Hastl, Hfgi]
    iframe Hclg
    iframe LoggerS Hzlg DataDirS ServerFeatureGateS Hfg Hvoff QuotaBackendBytesS WarningApplyDurationS
    iframe snapshotter Hss beHooks Hbh' storageC memberID alarmStore authStore lessor cluster
    iframe HalS HalA HisAuth HauR HauSK Hlbe Hlcfg Hlmt Hrc Hisc HszS
    isplitr
    · ipureintro
      refine ⟨rfl, Hdisk.1, Hmmap, ?_, Hdirps.1, Hdisk.2, HbP,
        Hci0, HhP, HPwf, HPlim, HlP, ⟨HalB, HauB, HauUB, HauRB⟩, ⟨HmB, HmrB, HcB⟩, by rw [HρRaft]; exact ⟨true, rfl, fun h => (hprLive h).elim⟩, by omega,
        by have := Hbcf.2.2.2.1; omega, Hbco.2.2.2.2.2.2.1⟩
      rw [HρRaft, Hid]; exact Hsloc
    isplitr
    · iExactEq Hsdir
      rw [Hγn.1, HρRaft]; rfl
    isplitr
    · iexists _; iexact Hvcn
    isplitr
    · iexact HlinvM
    isplitr
    ·
      isplitr
      · first | itrivial | (ipureintro; rfl)
      · rw [Hγl, show (decide (ρ.rd.kv.lm = .mono)) = decide (m = .mono) by
          rw [lease.bootCfg_lm Hlbc]]
        iframe Hlmode Hlgd
    isplitr
    · iframe kv HisKV
    iframe HcfgRb
    isplitr
    · iintro !> _
      iunfold srvRevokeReg
      iright
      isplitr; · iExactEq HprReg; rfl
      isplitr; · iExactEq HBs; rfl
      ipureintro; exact HbP
    iexists γrn.wal.h
    rw [← Hrnss]
    iexact Hsws

  -- (S7b) the request path's `bemu` reader slots, at some current backend's ghost variable
  ihave Hbmr2 : srvBemuReader (GF := etcdDistGF) s $$ [Hbmr2]
  · iunfold srvBemuReader; iexists γbe, γlv; iunfold srvBemuReaderAt; iexact Hbmr2
  ihave Hserve : srvServeBuilt s
      (Eguard : apply.AEnv etcdDistGF)
      cfg $$ [Hbmr2 HlgS1 HlgS2]
  · unfold srvServeBuilt srvServeFacts srvServeCfg
    isplitr
    · isplitr
      · iexists ws
        iframe kv HisKV
        ipureintro; rfl
      · iframe MaxConcurrentStreamsS TracerOptionsS EnableDistributedTracingS MetricsS WarningUnaryRequestDurationS MaxTxnOpsS LoggerS QuotaBackendBytesS WatchProgressNotifyIntervalS EnableGRPCGatewayS
        try (ipureintro; exact Hmto)
    iframe Hbmr2 HlgS1 HlgS2
  -- (per-type stage B2, r5 §3.2) the gRPC run pool's raw stock: `srvRevokePoolN` store tokens, each
  -- with a `bemu` slot (at `srvBemuReader` first, then paired at those forms: no bare `iframe` over
  -- these lists)
  ihave HbmP := replicate_mono _ (srvBemuReader (GF := etcdDistGF) s) srvRevokePoolN
    (by iintro H; iunfold srvBemuReader; iexists γbe, γlv; iunfold srvBemuReaderAt; iexact H) $$ HbmP
  ihave HrdP := mvccReaders_rep hRS γm srvRevokePoolN $$ HrdP
  ihave HstkP := replicate_pair (mvcc.api.mvccReaders γm 1) (srvBemuReader (GF := etcdDistGF) s)
    srvRevokePoolN $$ [HrdP HbmP]
  · isplitl [HrdP]
    · iexact HrdP
    · iexact HbmP
  ihave HbmV := replicate_mono _ (srvBemuReaderAt (GF := etcdDistGF) s γbe γlv) srvRevokePoolN
    (by iintro H; iunfold srvBemuReaderAt; iexact H) $$ HbmV
  ihave HstkV := replicate_pair iprop(mvcc.api.mvccReaders γm 1 ∗ srvBemuReader (GF := etcdDistGF) s)
    (srvBemuReaderAt s γbe γlv) srvRevokePoolN $$ [HstkP HbmV]
  · isplitl [HstkP]
    · iexact HstkP
    · iexact HbmV
  -- (D19i part 2) the storage version monitor's read token, with an open share
  -- (D19i part 2) the storage version monitor's backend access
  -- (#99 boot5) what the corruption checks take: the checker, its hasher's storage, five `lgMu` slots,
  -- a `bemu` slot, the compaction check's period
  ihave HCR : srvCorruptRaw s
      (Eguard : apply.AEnv etcdDistGF) dir
      $$ [HlgK1 HlgK2 HlgK3 HlgK4 HlgK5 HbmK Hccr]
  · iunfold srvCorruptRaw
    isplitl [HlgK1 HlgK2 HlgK3 HlgK4 HlgK5 HbmK Hccr]
    · iexists cc, hst
      iframe Hccr Hans Hhs HlgK1 HlgK2 HlgK3 HlgK4 HlgK5
      isplitr
      · iexact corruptionChecker
      isplitr
      · imodintro; iapply Hcc; iexact Hzlg
      isplitl [HbmK]
      · unfold srvBemuReaderAt; iexact HbmK
      iexists _; iexact CompactHashCheckTimeS
    -- (#99 boot5) the server's persistent facts: cluster (directory, id), logger, member id, ticks
    isplitr
    · iexists _, _
      isplitr; · iexact cluster
      isplitr; · iexact Hrcd
      iexact Hcid
    isplitr
    · iexists _; isplitr; · iexact lg
      iexact Hzlg
    isplitr; · iexists _; iexact memberID
    isplitr; · iexists _; iexact ElectionTicksS
    iexists _; iexact TickMsS
  icases replicate_take1 _ _ hM1 $$ Hcvnr with ⟨HcvSV, -⟩
  ihave HSV : srvSVRes s
      (Eguard : apply.AEnv etcdDistGF)
      $$ [HbmSV HlgSV HcvSV]
  · unfold srvSVRes srvBemuReaderAt
    iframe HbmSV HlgSV
    isplitl [HcvSV]
    · iexists _; iframe HcvSV; iexact clusterVersionChanged
    iexists _; iexact NHst
  -- (D21 M5) the server is member `id` of the network: `RaftHandler`'s premise
  ihave #Hnm : srvNetMember γn s id ⟨t, c⟩ $$ []
  · iunfold srvNetMember
    isplitr
    · iexists γd; iexact Hprocok
    simp only
    iframe Htrf
    isplitr
    · ipureintro; exact Hcl
    iframe Hst
    ipureintro
    intro f hf hne
    rw [HcLm]
    refine ⟨?_, hne⟩
    rw [netRh_member, Hγn.2] at hf
    exact (Hdirps.1 f).1 hf
  ihave HtokP : srvTrTok γn ⟨t, c⟩ $$ [HtokP]
  · iunfold srvTrTok; iframe
  -- (2026-10-23) `readych`, as a broadcast channel not yet closed: `publishV3`'s to close
  ipersist readych
  imod alloc_broadcast_chan (E := ⊤) iprop(True) γrdc rdc $$ Hrdc Hrdo with Hrdb
  ihave HrcCh : srvReadyCh s $$ [Hrdb]
  · unfold srvReadyCh
    iexists rdc, γrdc
    iframe readych
    iframe Hrdb
  -- (E3n) the construction's resource at the server's frozen hook, and (C1's A1) the token rights'
  -- empty authority
  -- The batch session is the only writer to the installed backend.
  ihave HABfi := authApplyResB_noAdmin M astl srvAuthSt0 d
      (PkMV) RD hook False (fun h => h) _ _ _ $$ [HAres HRD]
  · isplitl [HAres]
    · iExactEq HAres
      rfl
    -- (P6.2) the auth store's first reader ticket, the apply thread's (`Recover`'s at an install)
    isplitl [HRD]
    · iapply authRdM_of $$ HRD
    -- (I-A, I-L; codex-1 #92 7688566399) the real backend, for the steps' `GetUser` (`authWAtHook`'s second clause)
    iexact HB
  icases HABfi with ⟨HAresB, HFI⟩
  imod guardedTok_install ρ.rd.raft Eguard γa
      (ciEff γA (⟨W64 0, W64 0, W64 0, false⟩ : ApplyState).k) (HM0.2.1 trivial)
    $$ [HFI] with ⟨HTR, #HtokReg, #HrootSource⟩
  · iExactEq HFI; rfl
  ihave #Hroot := srvRootAuth_pack s γa M tp ast (HM0.2.1 trivial)
    $$ [$authStore $HtpExact $HstExact $HrootSource]
  -- (the auth plan's E2k) the auth store's resources for the apply thread
  ihave HAR : srvAuthApplyResB s
      (Eguard : apply.AEnv etcdDistGF) srvAuthSt0 $$ [HAresB]
  · unfold srvAuthApplyResB
    iexists astl, ({ d with cm := true } : mvcc.KBReal), PkMV
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    rw [← Hastl]
    iframe authStore
    isplitl [HAresB]
    · -- (D67 lead 26) the row already at the server's gate (`authApplyResB_noAdmin`)
      rw [authApplyResB_kb_congr _ _ _ d ({ d with cm := true } : mvcc.KBReal)
        _ _ _ rfl rfl rfl False]
      iexact HAresB
    -- (E3l) the equation of the backend names: the write right lends the store's half on `d.be`
    isplitr
    · iapply rwLens_false
    -- (E3n) and so does the rest resource, at the same rest value
    iapply roLends_authBeOnAt true (U := membership.memUrls (memBoot γ.boot))
  -- (authkv's Main) with auth on, the store's cost field; (C1's A4) and its `Authenticate` side
  ihave #HBF : iprop(□ srvAuthStoreOn s M RD) $$ []
  · iintro !>
    ihave ⟨⟨%c, #Hc⟩, #Hau⟩ := Hbc $$ %(by rw [HM0.1])
    iunfold srvAuthStoreOn
    iexists astl, c
    rw [← Hastl]
    iframe authStore Hc Hau
  -- (K7) the lease service's server facts: the peers' round tripper, the lessor's reader side
  ihave #HlessRd : srvLessorRd s (mvcc.api.mvccLeases γm) $$ []
  · iunfold srvLessorRd
    iexists lp
    iframe lessor
    rw [Hγl]; iexact Hlinv
  ihave #HlPool' : lease.lessorRdPool (GF := etcdDistGF) (mvcc.api.mvccLeases γm) $$ []
  · rw [Hγl]; iexact HlPool
  -- (2026-11-04, the lease-expiry plan's Part C) the lease subsystem's slot
  ihave #HLsrv : lease.srvInv s (Eguard : apply.AEnv etcdDistGF) m $$ [HpeerRt HlessRd HlPool']
  · iapply lease.srvInv_intro
    iframe HpeerRt HlessRd HlPool'
    dsimp only [Eguard]
    rw [Hγl]
    iframe Hlmode Hl0
  -- (E3 (c) stage 2) the lease-TTL row's raft part (`leaseTTLRowR`): the member id, the node
  -- `StartNode` made (`nodeStartedFresh`), every committed configuration the boot's
  -- (`srv_confAt_simple`)
  ihave #HttlR : leaseTTLRowR s γ.vs $$ []
  · iunfold leaseTTLRowR
    iexists id, γrn.nl, γ, ctxs
    isplitr
    · ipureintro; rw [Hrvs]; exact Hrid ▸ Hrmem
    isplitr
    · rw [← Hid]; iexact memberID
    isplitr
    · iexact HNodeC
    isplitr
    · rw [Hrvs, ← Hrid]; iexact Hsfresh
    iintro !> %l %k #Hl %hk
    ihave #Hsrl0 : srvRaftLogInv (GF := etcdDistGF) (⟨γ, [], W64 0⟩ : ServerRaftNames) $$ []
    · rw [← HρRaft]; iexact Hsrl
    imod srv_confAt_simple (GF := etcdDistGF) ⟨γ, [], W64 0⟩ l k hk ⊤ (fun _ _ => CoPset.mem_full)
      (fun _ _ => CoPset.mem_full) $$ [$Hsrl0 $Hl] with #Hc
    imodintro
    irevert Hc
    simp only [SrvRaft.cfg]
    iintro #Hc
    iexact Hc
  -- (2026-11-04, R2b-3d) what the stop needs of the construction (the stop's slot, `srvStop.keep`): the raft loop's
  -- stop claim, the registry's authority, the lessor's stop right, the WAL's directory
  -- (2026-11-05, R2b-3d gap 4) the apply thread's reader of the store (`apply.kvOwn`'s, below), and
  -- the rest of the store's readers kept for the stop (until then dropped)
  -- the compactor's reader token, kept for the stop at any retention (M6b-1, 2026-12-10: a compactor
  -- holds the store's `Rev` right instead, `mvccRevTok`; until then kept only when there was no compactor)
  ihave HrdKeep : mvcc.api.mvccReaders γm (srvKeepRdN + 1) $$ [HrdKeep HrdC]
  · iapply (hRS γm _ _).2; iframe HrdKeep HrdC
  ihave HStopK : srvStop.keepL (GF := etcdDistGF) s cfg
      (Eguard : apply.AEnv etcdDistGF)
      γrn γk (Perennial.EtcdGrove.etcd_dist.Skel.dataHalfKA cfg.DataDir') $$ [Hrsc Hrauth Hmsmeta Hlstop HrdKeep Hwarea HrDirs]
  · iunfold srvStop.keepL
    iframe Hrsc
    isplitr
    · iunfold srvTrKeyOf; iexists _; iframe Hkx; ipureintro; exact ⟨rfl, by simp only [Hcd]; exact HslN⟩
    isplitl [Hlstop]
    · iexists lp
      iframe lessor Hlstop
    isplitr
    · -- (m5a, the stop design (c)) the closer's store invariant at `.on γa`
      iunfold srvCleanupOn
      iintro !> %γa' %hγ
      have hγe : γa = γa' := by
        have h := (HM0.2.1 trivial).symm.trans hγ
        cases h; rfl
      subst hγe
      iexists astl, Rau
      rw [← Hastl]
      iframe authStore HauInv
    ihave #HfixS := Hfix
    iunfold rnFixed at HfixS
    iNamed HfixS
    isplitl [HrdKeep]
    · iexact HrdKeep
    -- (the `cmp` removal's Stage A) the configuration's retention, for the stop's scope
    isplitr
    · iexact AutoCompactionRetentionS
    isplitr
    · iexists cpv
      iframe compactor
    isplitl [Hrauth Hmsmeta]
    · rw [show γrn.node.reg = MemStorReg.memStorRegName (GF := etcdDistGF) by rw [Hrn1]; rfl]
      iexists _
      iframe Hrauth
      -- (AR-10 graceful, 2026-12-03) the fresh storage's cell, out of its `memStorMeta` (until then
      -- dropped here), the registry's only key's
      icases memStorMeta_cell _ _ _ $$ Hmsmeta with ⟨%n, HmsCell⟩
      iapply memStorCells_insert _ _ _ n (by simp) $$ [HmsCell]
      iframe HmsCell
      iapply memStorCells_empty
    iframe DataDirS DedicatedWALDirS
    isplitr [Hwarea HrDirs]
    · iexists rvr.raftNodeConfig'.storage'
      iframe storageC
      ipureintro
      rw [Hrnν]; exact HwDir
    -- (AR-10 graceful rows, 2026-12-03) the WAL area's share (`wal.bootOk_startK`'s), at the wrapper's WAL
    isplitl [Hwarea]
    · rw [Hrnν]; iexact Hwarea
    -- (d4-hsc core) the image's directory row, what the kit's law left of code's halves
    iexact HrDirs
  -- (revoke-open, 2026-11-06) the revocation's inner pool: `srvRevokePoolN` of `leadTimeMu`'s rest
  -- and of the auth store's stock of tickets (`authRdN`'s `2 ^ 28`), paired, at level 1
  icases replicate_takeN _ srvRevokePoolN _ (by
      unfold srvRevokePoolN backend.rdPoolN; rw [sync.rwmutex.actualMaxReaders_unseal]; decide)
    $$ HltRest with ⟨HltI, HltRest⟩
  icases replicate_takeN _ srvRevokePoolN _ (by unfold srvRevokePoolN backend.rdPoolN; omega)
    $$ HRDstock with ⟨HRDI, HRDrest⟩
  -- (rdslot, 2026-11-22) and of the transport's reader tokens, as the server's transport slots
  -- (`srvTrReader`, which `srvLeadTimeReader` now holds with `leadTimeMu`'s)
  ihave HtrRs := (BigSepL.bigSepL_impl (Ψ := fun _ _ => srvTrReader (GF := etcdDistGF) s)) $$ HtokRest
  ihave HtrRs := HtrRs $$ []
  · imodintro
    iintro %_ %_ %_ Htk
    iapply srvTrReader_of s (interface.mkOk (go.GoType.PointerType api.rafthttp.Transport.ty) #t)
      (transportTok γn t c) $$ [Htk]
    isplitr; · iExactEq Htrf; rfl
    iframe Htrr Htk
  icases replicate_takeN _ srvRevokePoolN _ (by unfold srvRevokePoolN backend.rdPoolN; have := hMR; have := hHP; omega)
    $$ HtrRs with ⟨HtrI, HtrRest⟩
  -- (2026-11-06) the lists are paired at their elements' own forms (`leadTimeMu`'s slot, not
  -- `srvLeadTimeReader`): no tactic rewrites the goal, no bare `iframe` compares the lists (a
  -- mismatched `[∗list]` unfolds the `List.replicate`; this step reached 80 GB before)
  ihave HIt := replicate_sep (sync.ownRWMutex (srvLeadTimeMuAddr s) (leadTimeP s)) (srvTrReader s)
    srvRevokePoolN $$ [HltI HtrI]
  · isplitl [HltI]
    · iexact HltI
    · iexact HtrI
  ihave HIp := replicate_sep iprop(sync.ownRWMutex (srvLeadTimeMuAddr s) (leadTimeP s) ∗ srvTrReader s) RD
    srvRevokePoolN $$ [HIt HRDI]
  · isplitl [HIt]
    · iexact HIt
    · iexact HRDI
  imod srvRevokeInnerPools_alloc s RD _ (by unfold srvRevokePoolN backend.rdPoolN; omega) $$ HIp with #HIp
  -- (revoke-open, 2026-11-06) the revocation's built part: the inner pool from `leadTimeMu`'s rest
  -- and the auth store's stock of tickets (`authRdN`'s `2 ^ 28`), `raftPool`, the store's pointer
  -- (prove-ps2-srvgoroutines, 2026-11-24) `publishV3`'s resources: the channel, the attributes, and one
  -- more of `leadTimeMu`'s, the transport's and the auth store's slots past the revocation's pool
  icases replicate_take1 _ _ (by unfold srvRevokePoolN backend.rdPoolN; rw [sync.rwmutex.actualMaxReaders_unseal]; omega)
    $$ HltRest with ⟨HltP, HltRest⟩
  icases replicate_take1 _ _ (by unfold srvRevokePoolN backend.rdPoolN; omega) $$ HRDrest with ⟨HRDP, HRDrest⟩
  icases replicate_take1 _ _ (by unfold srvRevokePoolN backend.rdPoolN; have := hMR; have := hHP; omega)
    $$ HtrRest with ⟨HtrP, HtrRest⟩
  -- (lease timing S5 stage B, 2026-12-07) one more of each for `leasePrimaryLoop` (`srvLeaseLoopRes`)
  icases replicate_take1 _ _ (by first | (unfold srvRevokePoolN backend.rdPoolN; have := hMR; have := hHP; omega) | (unfold srvRevokePoolN backend.rdPoolN; rw [sync.rwmutex.actualMaxReaders_unseal]; omega) | (unfold srvRevokePoolN backend.rdPoolN; have := hMR; have := hHP; rw [sync.rwmutex.actualMaxReaders_unseal] at *; omega)) $$ HltRest with ⟨HltL, -⟩
  icases replicate_take1 _ _ (by first | (unfold srvRevokePoolN backend.rdPoolN; have := hMR; have := hHP; omega) | (unfold srvRevokePoolN backend.rdPoolN; rw [sync.rwmutex.actualMaxReaders_unseal]; omega) | (unfold srvRevokePoolN backend.rdPoolN; have := hMR; have := hHP; rw [sync.rwmutex.actualMaxReaders_unseal] at *; omega)) $$ HRDrest with ⟨HRDL, -⟩
  icases replicate_take1 _ _ (by first | (unfold srvRevokePoolN backend.rdPoolN; have := hMR; have := hHP; omega) | (unfold srvRevokePoolN backend.rdPoolN; rw [sync.rwmutex.actualMaxReaders_unseal]; omega) | (unfold srvRevokePoolN backend.rdPoolN; have := hMR; have := hHP; rw [sync.rwmutex.actualMaxReaders_unseal] at *; omega)) $$ HtrRest with ⟨HtrL, -⟩
  ihave Hrc : srvReadyCloser s (Eguard : apply.AEnv etcdDistGF) $$ [HrcCh HltP HtrP HRDP HltL HtrL HRDL HlgL]
  · unfold srvReadyCloser srvLeaseLoopRes srvLeadTimeReader
    iframe HrcCh HltP HtrP HRDP HltL HtrL HRDL HlgL
    iunfold srvAttrsRO
    iexists _, _, _
    iframe NameA ClientURLsA Hcus
    ipureintro; exact ⟨HnmF, HfC.strings Hcuss.1 Hcuss.2⟩
  ihave #Hrvkb : srvRevokeBuilt s (Eguard : apply.AEnv etcdDistGF) $$ []
  · iapply srvRevokeBuilt_intro s _ astl
    isplitr
    · iapply srvRevokeInnerPool_intro s _
      iexact HIp
    iframe HrPool
    rw [← Hastl]
    iframe authStore
    ipureintro; unfold backend.rdPoolN; omega
  -- (per-type stage B2, r5 §4.2) the raw serving stocks (`srvServeStock`): the revocation's built
  -- part, the run pool's store tokens with `bemu` slots (`HstkP`)
  icases (dghostVar_fractional (GF := etcdDistGF) γlv false).fractional
      (1 : Qp).half.half (1 : Qp).half.half |>.1 $$ [HlvS] with ⟨HlvS, HlvSnap⟩
  · rw [Qp.half_add_half]; iexact HlvS
  imod dghostVar_persist γlv (1 : Qp).half.half false $$ HlvSnap with #HliveSnap
  imod backend.SnapshotPipe.reserve γ Eguard dkF (srvOpenQ M) Hbnd
    $$ [$HγbD $Hopen $HliveSnap $HroR $HobsSnap] with ⟨%qd, %hqd, HγbD, Hopen, #HreadySnap⟩
  ihave HsvStk : srvServePooled s (Eguard : apply.AEnv etcdDistGF) $$ [HstkV HlvS]
  · iunfold srvServePooled
    iunfold srvServeStock
    isplitr
    · iexact Hrvkb
    isplitl [HstkV]
    · iexact HstkV
    iexact HlvS
  -- (auth-schema-fix S1 option A) `srv` read-only from here on (it holds `s`): the readiness's
  ipersist srv
  imodintro
  -- (W02, ledger 2026-12-12) the fresh keep's handover at the `return`, the last non-value step
  iapply (wp_notCrashed_acc _ _ rfl)
  iintro Hnc
  -- Hand the running store and writer ticket to the member at the pinned WAL floor.
  icases HkW with ⟨%hl0, HkW⟩
  let K := KPin γA p
  have hSdK : SdL Lgen γf = K.Sd := rfl
  ihave %hfPin := bornPinD_agree γds γt γf $$ Hpin HpinF
  have hRmK : RmD = K.Rm := by
    rw [← hRmD, hfPin] <;> rfl
  ihave HpinBackend : X04.freshPinnedBackend cn dep bl i Lgen γds γA d.γB i0 ρw $$ [Hph]
  · iunfold X04.freshPinnedBackend
    iexists γt, g, (γo, i0, rF, γcD)
    iframe Hpin Hstore Hph Hclosed HswF HmoveCell
    ipureintro; exact ⟨hgn, rfl⟩
  imod (X04.freshPinnedHandover cn dep bl i π a hcw L₀ γw γds γc γmt γma γh γpF γclF γst γf cfg
      hl0 sto.backend' s LkF γA d.γB i0 ρw p γrn hw Hrnν HγB.2.2.2.2 Hcfg0)
    $$ Hmi Hlc2 Hlc3 HnU HRc HrowsF HpinF Hcell HkT H0 HkW HkD HpinBackend HregPin HpinTicket
       DataDirS [] Hnc with ⟨Hnc, HKo⟩
  · rw [← Hrnν]; iexact HRn
  ihave %hbPos := srvRaftLogInv_bootLen_pos ρ.rd.raft $$ Hsrl
  have hbPos' : 0 < γrn.node.cl.bootLen := by rw [Hrn1]; rw [HρRaft] at hbPos; exact hbPos
  icases X04.freshPinnedReturn_lease cn dep bl i π a (atCtx L₀) γw γds γf γA d.γB i0 p s γrn hw hbPos' $$
      HKo with ⟨HKo, #HleaseWal⟩
  iunfold X04.freshPinnedReturn at HKo
  icases HKo with ⟨HQo, HQs, HRDk, Hview, #HcbK, #HhnK, Htk⟩
  icases Hpath with ⟨%J, Hpath⟩
  ihave ⟨Hpermit, HTki⟩ := Htk $$ %J
  icases srvDf_openMode dkF (config.backendPathOf cfg.DataDir') i0 d.gx PkMV Pkh iprop(True)
      (srvPrI ρ.rd kF γA.ph.ls) Hk $$ [] with ⟨%mdDf, %hmdDf, #HbeDf⟩
  · isplitr; · iExactEq HBS; rfl
    isplitr; · iExactEq HSC; rfl
    isplitr; · iExactEq HdfKeys; rfl
    isplitr; · iExactEq Hbfile; rfl
    iExactEq HdfPool; rfl
  ihave #HbdDf : srvBeDf dkF (config.backendPathOf cfg.DataDir') true $$ []
  · simp only [srvBeDf, ↓reduceIte]
    iexists mdDf; iframe HbeDf
    ipureintro; rw [hmdDf]; rfl
  have hDf := X04.memberPin_publishMode cn dep bl i π a Lgen γw γds γf none γA p s γrn.commit0
    dkF i0 J (W64 0) γbe γlv qd (by rw [hcn]; exact hqd)
  have hddDf : (memberDataNU cn dep bl i).dd = cfg.DataDir' := Hcfg0.1.symm
  dsimp only at hDf
  rw [hddDf] at hDf
  imod hDf $$ [Hpermit HtmpDf HγbD Hpath HTki] Hnc with ⟨Hnc, %key, HTki, #HreadyDf, HslotDf⟩
  · isplitl [HTki]; · iExactEq HTki; rfl
    isplitl [Hpermit]; · iExactEq Hpermit; rfl
    isplitl [HtmpDf]; · iExactEq HtmpDf; rfl
    isplitl [HγbD]; · iExactEq HγbD; rfl
    isplitr; · iExactEq HbdDf; rfl
    iExactEq Hpath; rfl
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  wp_auto
  let Mlive := X04.memberPinModeFor cn dep bl i π a Lgen γw γds γf none γA p s γrn.commit0 key
    (X04.pinSlot Lgen cn dep bl i γds γf key)
  ihave Hloop := rnLoopTok_of_preKF γrn true $$ [Hloop Hview]
  · iframe Hloop Hview
  ihave Hwth : rnWalTokA γrn (srvRAddr s) (1 : Qp).half K.Sd K.Cb K.Hn $$ [Hwth]
  · iunfold rnWalTokA at Hwth
    icases Hwth with ⟨%st, Hst, Hwo, Hwap, Hdur, Hrdw, Hsave, Hsdo, Hown, -, Hbc, -⟩
    iunfold rnWalTokA
    iexists st
    iframe Hst Hwo Hwap Hdur Hrdw Hsave Hsdo HcbK Hbc HhnK
    rw [← hSdK]; iexact Hown
  ihave HStopK : srvStop.keepL s cfg Eguard γrn γk K.RD $$ [HStopK HRDk]
  · iunfold srvStop.keepL at HStopK
    icases HStopK with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, -⟩
    iunfold srvStop.keepL
    iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 HRDk
  let PkR := fun γB : backend.BNames =>
    batchLockInv γA (TMr γA.ph γB d.P iprop(True) (fun _ => iprop(True)))
  let PkhR := fun γB : backend.BNames =>
    batchLockInv γA (ThR γA γA.ph γB d.P iprop(True) (fun _ => iprop(True)))
  ihave #HheldR : srvHeldConv γA (PkR d.γB) (PkhR d.γB) $$ []
  · ihave #HcvR := freezeHeld true γ.cl none γA ρ.rd ρ.lw ρ.rd.raft.raft.boot.length γil IrR QR d.γB d.P $$ Hcons
    iunfold srvHeldConv; iintro !>; iExactEq HcvR; rfl
  ihave HsnapB : srvSnapOwnL (some Mlive) s cil Eguard ρ.rd γA (W64 0) TMr ThR $$ [Hopen HslotDf HTki]
  · simp only [srvSnapOwnL, Mlive, X04.memberPinModeFor, RestartSeam.modeAt]
    isplitr [Hopen HslotDf HTki]
    · have hRmLive : RmD = (X04.memberPinSeamFor cn dep bl i π a Lgen γw γds γf none γA p (some key)).Rm := hRmK
      rw [← hRmLive]; iexact HsroK
    isplitr
    · ipureintro; intro _
      change spenderRowOk (memberDataNU cn dep bl i).γr Eguard.lpRow ρ.rd
      exact ⟨by rw [HρRaft], rfl⟩
    simp only [srvSnapResL]
    iexists i0, J, ({ d with cm := true } : mvcc.KBReal), alst, cfg.DataDir'
    ihave #HSCE : srvStopChansM (some i0) γ.cl γA ({ d with cm := true } : mvcc.KBReal) TMr ThR $$ []
    · iunfold srvStopChansM
      iexists (srvPrI ρ.rd ρ.rd.raft.raft.boot.length γA.ph.ls), Hk
      isplitr; · iExactEq HBS; rfl
      isplitr; · iExactEq HfzC; rfl
      isplitr; · iExactEq HSC; rfl
      iExactEq HheldR; rfl
    iframe alarmStore DataDirS
    isplitr; · ipureintro; rfl
    isplitr; · rw [HρRaft]; iexact HSCE
    isplitl [Hopen]
    · rw [HρRaft]; iExactEq Hopen; rfl
    isplitl [HslotDf]; · iExactEq HslotDf; rfl
    isplitr; · simp only [SrvLent.offAt]; itrivial
    isplitr; · iexact Hbfile
    iExactEq HTki; rfl
  iapply HΦ
  iright
  isplitr
  · ipureintro; rfl
  iframe Htok
  iexists gBoot, γA, cil, TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)),
    (Eguard : apply.AEnv etcdDistGF),
    γrn, (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be : GoInterface), γk,
    (⟨t, c⟩ : SrvTr etcdDistGF), i0, hw, p, key
  isplitr
  · ipureintro; exact ⟨hγs, HM0.2.1 trivial, Hγl, Hrnν, by rw [Hrn5, Hrid]⟩
  iframe HilInst HQo HQs
  isplitl [HsvStk]
  · iexact HsvStk
  iframe Hserve HSV HMon HCR Hrc Hnm HtokP HServe
  iframe HLsrv HmemberTag HBF HtokReg Hroot ClientCertAuthEnabledS HStopK
  isplitr
  · unfold srvWatchBuilt
    iexists ws
    iframe kv HisKV
    ipureintro; rfl
  isplitr
  · iunfold etcd_dist.server.srvLiveDf
    isplitr; · iExactEq HreadyDf; rfl
    iexists γp; iapply HWBp; ipureintro; rfl
  isplitr; · iExactEq HreadySnap; rfl
  ihave #HbeHk : srvBeHooked s γA cil γ.cl (Eguard : apply.AEnv etcdDistGF) (PrW := etcd_dist.Skel.srvPrI ρ.rd ρ.rd.raft.raft.boot.length γA.ph.ls) (TMs := TMr) (TMh := ThR) $$ []
  · icases Hbh with ⟨%lgh0, #Hbh0⟩
    iunfold srvBeHooked
    iexists ({ d with cm := true } : mvcc.KBReal), bk.beHooks', lgh0, d.gx
    iframe Hbh0 HhkAt beHooks
    isplitr
    · ipureintro; exact ⟨rfl, Hci0, HhP, rfl, HγB.1, HγB.2.1, rfl, rfl, HγB.2.2.1, HγB.2.2.2.1, rfl⟩
    isplitl
    · iunfold srvHookLock
      iexists Hk
      isplitr; · iExactEq HBS; rfl
      isplitr; · iExactEq HfzC; rfl
      iExactEq HheldR; rfl
    · iintro !> %D -
      inext
      itrivial
  ihave Htpp' : srvTpPend s M $$ [Htpp]
  · icases HM with %HM0
    iunfold srvTpPend; iexists γy, srv_ptr; iframe Htpp Htpinv srv
    ipureintro; exact HM0.2.2.1
  have hidr : γrn.id = id := by rw [Hrn5, Hrid]
  unfold srvBuiltRCL
  ihave Hwth : srvWalAt (some Mlive) γrn s (1 : Qp).half ρ.rd $$ [Hwth]
  · simp only [srvWalAt]
    isplitl [Hwth]
    · iExactEq Hwth; rfl
    iintro !> _
    simp only [srvLeaseWal, show Mlive.leaseWal = true from rfl, ↓reduceIte]
    isplitr
    · rw [hidr, ← Hid]; iexact memberID
    isplitr
    · ipureintro; rw [hidr]; exact Hidnz
    iintro !> %q
    ispecialize HleaseWal $$ %(srvRAddr s) %q
    iExactEq HleaseWal; rfl
  simp only
  ihave #HsCIρ : isServerCI (GF := etcdDistGF) s γA cil ρ.rd.raft.raft.cl TRow.triv LkW
      (ciSavedFreshAt gBoot ρ.lw ρ.rd.raft.raft.cl) $$ []
  · rw [show ρ.rd.raft.raft.cl = γ.cl by rw [HρRaft]]; iexact HsCI
  iframe Htpp' HsCIρ Hrdone Hcci Hwci Hai Hti Hcmi Hrn Hrvkb Hwth Hwtl
  isplitr
  ·
    iunfold srvLatePub
    iexists nmP
    iframe HpubP
    ipureintro; rw [HρRaft]; exact HnmP
  isplitr
  ·
    iexists ⟨cfg.Logger', GoInterface.nil, lease.lessorIface lp, #hook, fcn, alst, bc.cl',
      cfg.QuotaBackendBytes', «$v2_ptr», bc.nodeID', cfg.ElectionTicks', cfg.TickMs'⟩
    unfold srvFieldsBuilt
    try simp only [SrvLent.tmhOpt]
    rw [show ρ.rd.raft.raft.cl = γ.cl by rw [HρRaft]]
    iframe HbeHk
    rw [show ρ.rd.raft.raft = γ by rw [HρRaft]]
    iframe HhksR
    iframe #
    ihave %hne := srvPrI_ne_trivial (GF := etcdDistGF) ρ.rd ρ.rd.raft.raft.boot.length γA.ph.ls d
    ipureintro; exact ⟨⟨by first | rfl | trivial, by first | rfl | trivial, Hhknn⟩, rfl, rfl, ⟨rfl, rfl, rfl, ⟨⟨fun he => (hne he).elim, fun h => show row = none from if_neg h⟩, False.elim⟩⟩, d.γB, _, ⟨true, rfl, fun he => (hne he).elim⟩, rfl,
      ({ d with cm := true } : mvcc.KBReal), alst, astl, lp, rfl, rfl, rfl, HmB, rfl⟩
  isplitr
  ·
    iexists ⟨gen, GoInterface.nil, cfg.MaxRequestBytes', cfg.ServerFeatureGate',
      cfg.ClientCertAuthEnabled', cfg.ElectionTicks', cfg.TickMs', ast, null, bc.nodeID', bc.cl',
      interface.mkOk (go.GoType.PointerType api.rafthttp.Transport.ty) #t, cid⟩
    ihave #HtrrE : iprop(∃ Rd : IProp etcdDistGF, rafthttp.isTransporter
        (interface.mkOk (go.GoType.PointerType api.rafthttp.Transport.ty) #t) Rd) $$ []
    · iexists _; iexact Htrr
    ihave #Hpup : srvPeerUrlsOk (GF := etcdDistGF) ρ.rd.raft.raft bc.cl' $$ []
    · iapply (srvPeerUrlsOk_intro ρ.rd.raft.raft bc.cl' γn dir Hγn.2 Hdirok
        (by rw [show ρ.rd.raft.raft = γ by rw [HρRaft]]; exact Hγn.1))
      iframe Hrcd Hpao
    unfold srvReqBuiltM srvAtomicU64 srvPeersOk
    iunfold srvLeadInv at Hlead
    dsimp only
    rw [Hfgi]
    iframe ClientCertAuthEnabledS MaxRequestBytesS reqIDGen Htrf Hlead Hmint HtrrE memberID cluster authStore HisReq ServerFeatureGateS TickMsS ElectionTicksS Hcid Hrc Hpup Hkvinv Hfg
    isplitr
    · have hff : srvFloorFact (GF := etcdDistGF)
          Eguard =
          srvFloorFact E₀ := by
        rfl
      rw [hff]; iexact Hgen
    isplitr
    · iunfold srvRaftNode
      iexists rnNodeIface γrn
      iframe Hnodef Hprop
    ipureintro; exact ⟨HCfgnn, Hmrb⟩
  isplitr
  ·
    iexists { (⟨null, GoInterface.nil, lease.lessorIface lp, ast, cfg.Logger',
      cfg.WarningApplyDuration', GoInterface.nil, null, fcn, null⟩ : ReadFields) with
      kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws }
    unfold srvReadBuilt
    dsimp only
    iframe kv HisKV firstCommitInTerm Hast Hapl Hti WarningApplyDurationS lessor authStore lg
    isplitr
    · ipureintro; rfl
    isplitr
    · iexact Hzlg
    iexists [[], []]
    iframe Hlb0
    ipureintro; exact ⟨by simp, mvcc.LogPutsLe.empties _⟩
  isplitr
  ·
    iexists ⟨errc, null, null, func.nil, cpv, sstats, null⟩
    unfold srvRunBuilt
    iframe compactor errorc Hltg stats HssI Herrb Hcpok
  isplitl [Hcpt HltC HtokC HlgC HRDC]
  ·
    iexists cpv
    iframe compactor
    iunfold compactorRun
    icases Hcpt with (%Hn | ⟨%Hcm2, %Hcrm, %T, %γf, #Hcpo, HT⟩)
    · ileft; ipureintro; exact Hn
    iright
    iexists T, _
    iframe Hcpo HT
    iintro %ρ' ⟨#Hpk', #Hreq', #Hrd', #Hcred'⟩
    unfold v3compactor.runPre
    simp only
    imodintro
    isplitr
    · ihave #Hrg := revGetterOk_server Hp Hr hsh s Eguard ρ'.rd _ $$ [$Hmvpkg $kv $Hrd']
      iExactEq Hrg; rfl
    isplitr
    · ihave #Hcb := compactableOk_server_mode hCmpS Hp Hr s Eguard ρ' cfg.AutoCompactionMode'
          (sint.Z cfg.AutoCompactionRetention') γf Hcrm
        $$ [$Hpk' $Hreq' $Hrd' $Hcred']
      iExactEq Hcb; rfl
    isplitl [HltC HtokC HlgC HRDC]
    · unfold srvCompactR srvLeadTimeReader
      iframe HltC HlgC HRDC HrevT
      iapply srvTrReader_of s (interface.mkOk (go.GoType.PointerType api.rafthttp.Transport.ty) #t)
        (transportTok γn t c) $$ [HtokC]
      isplitr; · iExactEq Htrf; rfl
      iframe Htrr HtokC
    imodintro
    iunfold srvRevLb
    iexists [[], []]
    iframe Hlb0
    isplitr
    · imodintro; iexact Hnx0
    ipureintro; simp
  isplitr
  ·
    unfold srvApplyAllBuilt
    iexists _
    iframe NHmsc Hinfl
    isplitr
    · iexists γrn
      iframe NHmsci HNodeC HstepI
      isplitr
      · ipureintro; simp [Hrn1, HρRaft]
      have hidr : γrn.id = id := by rw [Hrn5, Hrid]
      rw [hidr, ← Hid]; iexact memberID
    isplitr
    · iexists (transportIface t), γn, id, srvTrKey γn γk, iprop(False)
      iframe Htrf Htrall
      ipureintro; rw [Hγn.1, ← hργ]
    ipureintro; exact ⟨Hc0, Hlog0⟩
  isplitr
  · iapply (srvKVInvsM_C (GF := etcdDistGF) (.on γa) s _ ρ.rd).1
    simp only [srvKVInvsU, srvKVInvs, kvInv, kvCertInv]
    iframe Hjournal
    isplit
    · iframe Hkci Hsrl Hkvinv Htie
      isplitr
      · iexact HkvSG
      isplitr
      · ipureintro
        refine ⟨⟨fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
          fun _ => inferInstance⟩, ?_⟩ <;> first | exact True.intro | rfl
      isplitr
      · ipureintro; first | exact True.intro | rfl
      isplitr
      · ipureintro
        refine ⟨by first | rfl | exact True.intro, by simp [HρRaft], by first | rfl | exact True.intro⟩
      isplitr
      rotate_left
      · ipureintro; exact False.elim
      iunfold srvApi.winTieRes
      iexists γwt
      isplitr
      · ipureintro; rfl
      dsimp only [Eguard]
      rw [Hγl]
      isplitr
      · iExactEq HwTie; rfl
      iexact Hlrdinv
    · iapply srvUberOn_of_kit hKit
      iPkgInit
  isplitr
  · ipureintro
    refine ⟨?_, rfl, ⟨Int.le_refl _, Hrn6, True.intro⟩⟩
    unfold srvErM
    simp only
    exact (srvCM_agree ρ _ E₀ (W64 0) (W64 0) bootKVOn hγs).symm
  isplitl [Hrunh]
  · iunfold named; iExactEq Hrunh; rfl
  isplitr
  · ipureintro; exact Hdisk
  isplitr
  · ipureintro; exact Hslg
  isplitr
  ·
    have hidr : γrn.id = id := by rw [Hrn5, Hrid]
    rw [hidr, ← Hid]; iexact memberID
  isplitr
  ·
    ipureintro
    have hidr : γrn.id = id := by rw [Hrn5, Hrid]
    have hργ' : ρ.rd.raft.raft = γ := by rw [HρRaft]
    rw [hidr]
    try rw [hργ']
    unfold SrvRaft.cfg
    rw [Hrvs, GMap.elem_of_list_to_set, ← Hrid]
    exact Hrmem
  isplitr
  · iunfold crRestartMSt
    isplitr; · ipureintro; exact HγB.2.2.2.2
    isplitr; · iexact Hpkg
    isplitr; · iexact Hcons
    iunfold freshBootSeed
    iframe Hseal
    isplitr; · ipureintro; simp [Hrna0]
    iunfold latePublished
    iexists nmP; iexact HpubP
  isplitr [Hsend w applyWait done stop stopping ctx cancel read leaderChanged leasePrimaryKickC leaseConf SnapshotCountS SnapshotCatchUpEntriesS wg wgMu Hcmown Hnot Hlr3 Hlr4 Hfcr HWreg Hwtok]
  · iunfold srvBuildGap at Hgap
    icases Hgap with ⟨%ms, #Hms, Hsnap⟩
    iunfold srvBuiltRestartRL
    iexists []
    rw [Hrna0, Hrnt0]
    iframe Hloop Happly
    isplitr
    · ipureintro; exact ⟨List.nil_prefix, Or.inl rfl⟩
    isplitl [Hsnap]
    · iexists ms; iframe Hms
      iapply rnSnapOnceR_first $$ Hsnap
    isplitr [HsnapB]
    rotate_left
    · rw [show ρ.rd.raft.raft.cl = γ.cl by rw [HρRaft]]
      iExactEq HsnapB; rfl
    iunfold applyBuiltR
    have hpre : ρ.rd.raft.pre = [] := by simp [HρRaft]
    rw [srvRestM_nil Eguard ρ.rd hpre]
    iexists ⟨W64 0, W64 0, W64 0, false⟩, W64 0, W64 0, false, W64 0, srvAuthSt0
    ihave #HsupT' : ciLoadSup ρ.rd.raft.raft.cl γA ⟨W64 0, W64 0, W64 0, false⟩ $$ []
    · iapply (ciLoadSup_of_loaded ρ.rd.raft.raft.cl γA ⟨W64 0, W64 0, W64 0, false⟩ (by simp [stLoaded, Hci.2]))
    iframe Hthr Happ Hrt Hlr5 HrdApp Haown forceDiskSnapshot HTR HsupT'
    isplitr
    · ipureintro
      have hm0 := Hci.2
      refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩ <;> simp [ciEff, hm0]
    isplitl [Hown HmetaB HrtX]
    · unfold applyBackend
      iframe Hown
      iapply HmetaB
      iunfold apply.bkRT at HrtX
      iunfold metaSlot
      iExactEq HrtX; rfl
    isplitr
    ·
      ipureintro; exact srvBeTie_mk ({ d with cm := true } : mvcc.KBReal) rfl
    isplitl [Hbmr]
    · unfold srvBemuReaderAt; iexact Hbmr
    isplitl [HbeStart]
    · iExactEq HbeStart; rfl
    isplitl [uberApply Hulate HAR Hw0 HmB Hlk Hopn Hcr0 HRD2 Hlrd2 Hlhandles HdomGate Hlown Hlt1 HWt]
    · have hm0 : γA.m0.1 = W64 0 := by rw [Hci.2]
      have hLoaded : ∀ st : ApplyState, stLoaded γA st = st := by
          intro st; unfold stLoaded; split
          · rename_i h; cases st; simp only at h; subst h; simp [hm0]
          · rfl
      ihave #Haus : apply.envAus Eguard (crRestartChan γA ρ.lw) $$ []
      · iapply (etcd_dist.Skel.envAus_crRestartChan Hp Hr _
          (clusterNoSnap ρ.rd.raft.raft.cl → decide (ρ.rd.kv.lm ≠ lease.Mode.none) = false) rfl
          γA TRow.triv ρ.rd ρ.lw ρ.rd.raft.raft.boot.length γil nmP (HnmP.1.trans (by rfl))
          (by rw [HρRaft] <;> rfl))
        iframe Hcons HpubP
        isplitr
        · iexact HkvSG
        iunfold srvApi.winTieRes
        iexists γwt
        isplitr
        · ipureintro; rfl
        dsimp only [Eguard]
        rw [Hγl]
        isplitr
        · iexact HwTie
        iexact Hlrdinv
      ihave #Hbo : apply.backendOptsOk Eguard (crRestartChan γA ρ.lw) uopts $$ []
      · obtain ⟨Hu1, Hu2, Hu3, Hu4, Hu5, Hu6, Hu7, Hu8, Hu9, Hu10, Hu11, Hu12⟩ := Huopts
        iunfold apply.backendOptsOk
        dsimp only [Eguard]
        rw [Hu1, Hu2, Hu3, Hu4, Hu5, Hu6, Hu7, Hu11, Hu12]
        isplitr
        · iexact Hzlg
        isplitr
        · iunfold apply.isApplyKV; iexact HisKV
        isplitr
        · ipureintro; rfl
        isplitr
        · iexact Haus
        isplitr
        · iexact Hapl
        isplitr
        · iexact Hast
        isplitr
        ·
          iapply snap_isAlarmStore true M alst astl lp bc.cl' ({ d with cm := true } : mvcc.KBReal)
            (mvcc.api.mvccW d.gx) (batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) hook Hhknn HalB
            (srvPrI ρ.rd ρ.rd.raft.raft.boot.length γA.ph.ls)
          iframe HalA HBs Hhooks
        isplitr
        ·
          iapply snap_isClusterP (secured := true) (U := membership.memUrls (memBoot γ.boot)) M alst astl lp bc.cl' ({ d with cm := true } : mvcc.KBReal)
            (mvcc.api.mvccW d.gx) (batchLockInv γA (TMr γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))))
            (srvPrI ρ.rd ρ.rd.raft.raft.boot.length γA.ph.ls) hook Hhknn ⟨HmB, HcB⟩
          iframe Hisc HBs Hhooks
          iexists _; iexact Hvcn
        isplitr
        · iunfold apply.isRaftStatus
          iexists ⟨go.GoType.PointerType EtcdServer.ty, #s⟩
          isplitr
          · ipureintro; rfl
          isplitr
          · iintro !> !> %Φ' - HΦ'
            iapply (h79 s bc.nodeID') $$ [] [HΦ']
            · iframe Hpkg memberID
            inext; iintro -; iapply HΦ'; itrivial
          isplitr
          · iintro !> !> %Φ' - HΦ'
            iapply (h80 s) $$ [] [HΦ']
            · iframe Hpkg
              iexact Hlead
            inext; iintro %l -; iapply HΦ'; itrivial
          · iintro !> !> %Φ' - HΦ'
            iapply (h81 s) $$ [] [HΦ']
            · iframe Hti Hpkg
            inext; iintro %t' -; iapply HΦ'; itrivial
        isplitr
        · iunfold apply.isSnapshotServer
          iexists ⟨go.GoType.PointerType EtcdServer.ty, #s⟩
          isplitr
          · ipureintro; rfl
          iintro !> !> %Φ' Hfs HΦ'
          iapply (h82 s) $$ [Hfs] [HΦ']
          · iframe Hpkg; iframe Hfs
          inext; iintro Hfs; iapply HΦ'; iexact Hfs
        isplitr; rotate_left
        ·
          iunfold apply.leLend; (try simp only); iapply (srvLeLendAt (srvRowOf row) s ρ.rd.kv (mvcc.api.mvccLeases γm)); rw [Hγl]
          isplitr
          · iexact HltPin
          · iapply kvInv_clockTieX; iexact Hkvinv
        · iunfold apply.isConsistentIndexer
          rw [Hci.1]
          iexists ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #cil⟩
          isplitr
          · ipureintro; rfl
          iintro !> %C %x %HC
          obtain ⟨cq, cst, cb, crt, hC, hcp, -, hx⟩ := HC
          subst hC hx
          iintro %Φ' !> Hpre HΦ'
          iapply (wp_wand (Φ := fun w => iprop((
              iprop(applyThreadQ γA cq cst ∗ applyBackend γA cil cb ∗ ciRaftTerm γA.ci crt) -∗
                Φ' #(ciEff γA cst.k)) ∗
              (⌜w = #(ciEff γA cst.k)⌝ ∗ applyThreadQ γA cq cst ∗ applyBackend γA cil cb ∗ ciRaftTerm γA.ci crt))))
            $$ [Hpre HΦ']
          · iapply (wp_frame_step_l' (by rfl) Std.LawfulSet.subset_refl)
            iframe HΦ'
            icases Hpre with ⟨Hcst, Hcb, Hcrt⟩
            iapply (wp_ci_getQ (Rw := TRow.triv) (Lk := LkW)
              (hM := crMoveK γA ρ.lw ρ.rd ρ.rd.raft.raft.boot.length γil) h83 _ γA cq cil cb crt cst hcp) $$ [Hcst Hcb Hcrt]
            · iframe Hcipkg Hcons HisCI; iframe Hcst Hcb Hcrt
              ileft; ipureintro; exact stLoaded_self_k0 γA cst (hLoaded cst)
            iintro ⟨Hcst, Hcb, Hcrt⟩
            rw [hLoaded]
            iframe Hcst Hcb Hcrt
            ipureintro; rfl
          · iintro %w ⟨HΦ', %Hw, HP⟩
            subst Hw
            iapply HΦ' $$ HP
      ihave Hul := Hulate $$ %(Eguard : apply.AEnv etcdDistGF) %(crRestartChan γA ρ.lw) %ρ.rd.kv %γA %cil %γ.cl Hbo []
      ·
        iunfold srvLpCtx
        ihave #HbeHkA : srvBeHookedAny s γA cil γ.cl Eguard $$ []
        · iapply (srvBeHookedAny_ofTMR (PrW := srvPrI ρ.rd ρ.rd.raft.raft.boot.length γA.ph.ls) (TMh := ThR) (freshClaimRow_claimLaw γ.cl none ρ.lw IrR QR))
          isplitr
          · imodintro; iunfold latePublished; iexists nmP; iexact HpubP
          · iexact HbeHk
        iframe HbeHkA
        isplitl []
        · first | iexact Hpkg | iPkgInit
        isplitr
        · ipureintro; exact ⟨Hhknn, rfl⟩
        iexists ρ.rd; iexact Hai
      icases Hul with ⟨#Hui, Huo⟩
      iexists ua
      iframe uberApply
      isplitl [HAR]
      · iapply (acRes_any (.on γa) s _ ua srvAuthSt0).2
        iframe HAR
        iunfold srvUberBase
        iexists _, _
        iframe authStore lessor
        iunfold apply.uberBaseAuth
        isplitr
        · iexists up, uopts
          iframe Hui
          ipureintro; exact ⟨Hua, Huopts.2.2.2.1, Huopts.2.2.2.2.1⟩
        isplitr
        · iexact HstLb
        iexists astl
        isplitr
        · ipureintro; exact Hastl
        isplitr
        · iexact HstPub
        iframe HstL
        iexact HbBk
      isplitr
      · iunfold apply.applierFor
        iexists up, uopts
        iframe Hui
        ipureintro; exact Hua
      iunfold srvApplyKVW
      iexists wb
      isplitr
      · ipureintro; exact Hwb
      iunfold apply.applyKV
      simp only [bootKVOn, Eguard]
      iexists up
      isplitr
      · ipureintro; exact Hua
      isplitl [Huo]
      · icases HM with %HM'
        iExactEq Huo
        simp only [apply.AEnv.authOn, HM'.1]
        rfl
      isplitr [Hopn Hcr0]; rotate_left
      · iunfold apply.cmpOwn
        iframe Hopn
        iExactEq Hcr0
        unfold apply.cmpRight apply.cmpShare
        rfl
      iunfold apply.kvOwn
      isplitl [Hw0]
      · iexists _; iexact Hw0
      isplitl [HmB Hlk]
      · iunfold apply.kvBk
        iexists ({ d with cm := true } : mvcc.KBReal)
        iframe HmB Hlk
        isplitr
        · rw [mvcc.api.etcdStorage_hookIs]; iexact Hhooks
        iunfold srvBkTie; ipureintro; rfl
      iframe HRD2
      iunfold apply.leasesLive
      iexists []
      isplitr
      · iunfold txn.leasesKnown; simp [mvcc.stateAfter, txn.leasesOk]
        iintro !> %l %h
        obtain ⟨a, ha, -⟩ := h
        simp [mvcc.applyChanges] at ha
      iunfold lease.lessorUserW
      simp only
      rw [Hγl]
      iframe Hlrd2 Hlhandles
      isplitl [Hlown]
      · iexact Hlown
      isplitr [HWt]; rotate_left
      · iexact HWt
      iunfold apply.liveHalf
      isplitr [HdomGate]; rotate_left
      · iExactEq HdomGate
        unfold apply.domainGate apply.rawDomain
        rfl
      iunfold apply.ltHalf
      simp only [apply.AEnv.lg_eq, KVNames.lg_fold]
      cases ρ.rd.kv.lg
      · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      · simp only [↓reduceIte]; iframe Hlt1
    isplitl [Hrev]
    · unfold revAuth
      iexists ∅
      iframe Hrev
      ipureintro; intro k hk; simp at hk
    isplitl [Hrdat]
    · iExactEq Hrdat; simp [Eguard, Hγl]
    isplitr
    · simp only [bootKVOn]; rw [← Hlog0]; iexact Hal0
    isplitr [Hrbo HleaseCell Hmem HalOn HauthOn HleOn HclBe Htlive HltS HlEv HclA Hck HokO Hleh Hspw Htag]
    · iapply (kvRunM_nil_on ρ.rd (W64 0) (W64 0) bootKVOn).1
      iapply kvRun_nil_on
      unfold kvRun kvApplied kvAppliedL kvCert
      iframe Hrlb
      isplitl [Hkhi2]
      · isplitl [Hkhi2]
        · isplitl [Hkhi2]
          · first
              | iexact Hkhi2
              | (simp only [bootKVOn]; rw [← Hlog0]; iexact Hkhi2)
          isplitr
          · ileft; ipureintro; simp [Hlog0, bootKVOn]
          ipureintro; simp [kvModel_nil, Hlog0, bootKVOn]
        ipureintro; simp [bootKVOn, Hch0, crevOf, kvCrevOf]
      ipureintro; exact ⟨Hc0, by simp [ReqNames.raft, HρRaft]⟩
    ·
      have hpre : ρ.rd.raft.pre = [] := by simp [HρRaft]
      isplitl [Hrbo HleaseCell Hmem HalOn HauthOn HleOn HclBe HltS HlEv HclA Hck HokO Hleh Hspw Htag]
      ·
        iunfold srvRest
        isplitr [HclA Hck HokO Hleh Hspw Htag]
        rotate_left
        · isplitr [Htag]; rotate_left
          · iExactEq Htag; rfl
          iapply (apply.claimHalf_split _ _).2
          isplitl [HclA]
          · iExactEq HclA
            simp [Eguard, srvClaimM, hpre]
          isplitl [Hck]
          · iExactEq Hck
            simp [Eguard, srvClaimM, hpre, kvClaim, claimAfter]
          isplitl [HokO]
          · iexists 0; iunfold backend.okOwn at HokO; first | iexact HokO | (iExactEq HokO; rfl)
          · ihave #HlpinsW : srvWPins (GF := etcdDistGF) ρ.rd.kv γl $$ []
            · isplitl []
              · iexact Hlpins
              · iframe HltPin HlsPin
            iapply (srvLessorEpoch_introAt (srvRowOf row) s lp ρ.rd.kv (mvcc.api.mvccLeases γm) 0 _ (Nat.zero_le _)); rw [Hγl]
            iframe lessor Hlinv Hleh HlpinsW HlPool Hlee
            iintro %hlm
            ihave ⟨%γa, Hr⟩ := Hspw $$ %hlm
            iexists id, γa, 0
            isplitl []
            · first | iexact memberID | (rw [← Hid]; iexact memberID) | (rw [Hid]; iexact memberID)
            isplitl [Hr]
            · iExactEq Hr
              simp only [row, hlm, ↓reduceIte, srvRowOf, liveRow]
            ipureintro; exact Nat.zero_le _
        iapply srvRestB_init _ _ hpre
        rw [restModelAt_len, restModel_nil]
        dsimp only [Eguard]
        isplitl [Hrbo HleaseCell Hmem HalOn HauthOn HleOn HclBe]
        · unfold srvRestOwnAtH srvRestOwnAt restBoot srvObjsOn
          have hb0 : ρ.rd.raft.raft.boot = γ.boot := by rw [HρRaft]
          rw [hb0]
          icases rbOwnIn_kit_rest_protected M d.γB _ $$ [$Hrbo $HleaseCell] with ⟨Hrbc, Hrbn⟩
          isplitl [Hrbc Hrbn Hmem]
          · iframe Hrbc Hrbn Hmem
            ipureintro; exact ⟨memIdOk_memBoot _, restPresent_restBoot _⟩
          iframe HauthOn HleOn HclBe
          iapply srvAlarmTie_intro _ _ _ [] CorruptionCheck.noSpaceOnly_nil (by rw [alarmBk_nil]; rfl) $$ HalOn
        isplitl [HltS]
        · iunfold apply.ltHalf
          simp only [apply.AEnv.lg_eq, KVNames.lg_fold]
          cases ρ.rd.kv.lg
          · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
          · simp only [↓reduceIte]; iexact HltS
        isplitr [HlEv]
        rotate_left
        · iunfold apply.everOwn
          simp only [apply.AEnv.lg_eq, KVNames.lg_fold]
          cases ρ.rd.kv.lg
          · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
          · simp only [↓reduceIte]; rw [Hγl]; iexact HlEv
        unfold srvGrantIf srvGrantable
        dsimp only
        simp only [apply.AEnv.lg_eq, KVNames.lg_fold]
        by_cases hlg : ρ.rd.kv.lg = true
        · simp only [hlg, ↓reduceIte]
          rw [Hγl]
          isplitl []
          · iintro !> %lid
            iunfold lease.leaseGranted
            iexists _
            iframe Hlgd
            iintro !>
            iunfold srvGrantGuard
            ipureintro
            rfl
          rw [show (decide (ρ.rd.kv.lm = .mono)) = decide (m = .mono) by
            rw [lease.bootCfg_lm Hlbc]]
          iexact Hlmode
        · simp only [hlg, Bool.false_eq_true, ↓reduceIte]; itrivial
      have hργ : ρ.rd.raft.raft = γ := by rw [HρRaft]
      iunfold srvApRes
      icases Hbh with ⟨%lgh, #Hbhi⟩
      icases Hclg with ⟨%lgc, #Hclgf, #Hlgcz⟩
      iunfold membership.clusterCid at Hcid
      iexists bk.beHooks',
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #cil⟩,
        lgh, t, id, bc.cl', lgc, cid, L
      rw [← Hid]
      iframe beHooks Hbhi Htrf memberID cluster Hclgf Hcid
      isplitr
      · iexact Hlgcz
      unfold ccMembRes srvDynLog
      rw [hργ]
      iframe Hrc
      isplitl [Htlive]
      · iexists γn, c, ps
        rw [Hγn.2]
        ihave Htlive : iprop(trLive γn t c L ∗ srvTrBack c) $$ [Htlive]
        · iframe Htlive; iunfold srvTrBack; ipureintro; exact Hcq
        iframe Htlive
        isplitr
        · ipureintro; refine ⟨by rw [Hcl, Hid], ?_⟩; rw [Hcd]; first | exact Hsloc | (rw [Hid]; exact Hsloc) | (rw [HρRaft]; exact Hsloc) | (rw [HρRaft, Hid]; exact Hsloc)
        isplitr
        ·
          ipureintro
          first | exact HmdB | (rw [restModelAt_eq_take, List.take_of_length_le (Nat.le_refl _)]; simp only [restModel_nil, restBoot]; exact HmdB) | (rw [restModelAt_eq_take, List.take_of_length_le (Nat.le_refl _), HρRaft]; simp only [restModel_nil, restBoot, List.append_nil, List.nil_append]; exact HmdB) | (simp only [restModelAt_len, restModel_nil, restBoot]; exact HmdB) | (simp only [restModel_nil, restBoot]; exact HmdB) | (rw [HρRaft]; simp only [restModel_nil, restBoot, List.append_nil, List.nil_append]; exact HmdB)
        ipureintro
        refine ccDirOk_of_mem _ _ _ _ HmdB Hdirok Hdirps.1 ?_ (fun k => by first | rfl | rw [hργ] | rw [HρRaft])
        intro f hf
        try rw [hργ] at hf
        unfold SrvRaft.cfg at hf
        rw [Hrvs, GMap.elem_of_list_to_set] at hf
        exact (Hdirps.1 f).2 hf
      ipureintro
      refine ⟨srvPeersCover_and_of_cfg _ _ _ _ _ _ (fun f hf hne => ?_) ?_, ?_⟩
      · apply Hcov f _ (by rw [Hid] at hne; exact hne)
        rw [netRh_member, Hγn.2]
        rw [hργ] at hf
        unfold SrvRaft.cfg at hf
        rw [Hrvs, GMap.elem_of_list_to_set] at hf
        exact (Hdirps.1 f).2 hf
      · exact srvMemOk_boot _ _ ps (by rw [HρRaft]) (by rw [hργ]; unfold SrvRaft.cfg; rw [Hrvs])
          Hrnodup Hdirps.2 (by rw [hργ]; exact Hrbok) (by first | exact Nat.le_refl _ | simp [hργ] | simp [HρRaft] | omega)
      · unfold SrvRaft.cfg
        rw [Hrvs, GMap.elem_of_list_to_set, Hid, ← Hrid]
        exact Hrmem
  isplitl [Hsend]
  · simp only [srvErM]; iexact Hsend
  isplitr
  · iapply (idCred_supply ρ.ids Hrb)
  isplitr
  · iunfold clusterVersionOk
    iexists bc.cl'
    isplitr
    · iexact cluster
    isplitr
    · iexact Hcvm
    iintro !> %h %Φ' !> Hk HΦ'
    iapply (h84 s bc.cl' h) $$ [Hk] [HΦ']
    · iframe Hcvm Hpkg cluster; iframe Hk
    inext; iintro %v Hv; iapply HΦ' $$ Hv
  isplitr
  · ipureintro; (try unfold backend.rdPoolN); omega
  isplitl [w]
  · iexists _; iexact w
  isplitl [applyWait]
  · iexists _; iexact applyWait
  isplitl [done]
  · iexists _; iexact done
  isplitl [stop]
  · iexists _; iexact stop
  isplitl [stopping]
  · iexists _; iexact stopping
  isplitl [ctx]
  · iexists _; iexact ctx
  isplitl [cancel]
  · iexists _; iexact cancel
  isplitl [read]
  · iexists _; iexact read
  isplitl [leaderChanged leasePrimaryKickC leaseConf]
  · isplitl [leaderChanged]
    · iexists _; iexact leaderChanged
    iunfold srvLeaseStartOwn
    isplitl [leasePrimaryKickC]
    · iexists _; iexact leasePrimaryKickC
    iexists null
    rw [sync.atomic.ownPointer_unseal]; unfold sync.atomic.ownPointerDef
    iExactEq leaseConf; first | rfl | simp
  isplitl [SnapshotCountS]
  · iexists _; iexact SnapshotCountS
  isplitl [SnapshotCatchUpEntriesS]
  · iexists _; iframe SnapshotCatchUpEntriesS
    ipureintro; intro hm
    have := Hscum (by rw [HρRaft] at hm; exact hm)
    omega
  isplitl [wg]
  · iexact wg
  isplitl [wgMu]
  · iexact wgMu
  isplitl [Hcmown]
  · iexists _; iexact Hcmown
  isplitl [Hnot]
  · iexact Hnot
  iframe Hlr3 Hlr4
  isplitl [Hfcr]
  · iexists fcn
    iframe firstCommitInTerm Hfcr
  isplitl [HWreg]
  · iunfold srvWTBudget; iexists γp
    iframe HWA0 HWreg
    iapply HWBp; ipureintro; rfl
  iexact Hwtok

/-- At `errNe`: `NewServer.wp_proofFreshGuardedErr`. -/
theorem NewServer.wp_proofFreshGuarded [HasExt reflectExt]
    (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat) (a : X04.Inputs)
    (hcw : ∀ L γw γf h, a.codeWF L γw γf h =
      codeWFL (G := G) (memberWalLoc (memberNameD dep i)) (memberDataNU cn dep bl i).γsd L γw γf h)
    (L₀ : GooseLocalGS etcdDistGF)
    (ht : @ThreadGS.threadBound etcdDistGF L₀.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) :
    let L := atCtx L₀
    let R := X04.member cn dep bl i (X04.pinInputs a)
    let SdL := memberSdL (G := G) (memberDataNU cn dep bl i).γsd
    let Rc := memberRc (G := G) (memberDataNU cn dep bl i).γsd
    let Rn := memberRn (G := G) (memberWalLoc (memberNameD dep i)) (memberDataNU cn dep bl i).γsd
    letI : GooseLocalGS etcdDistGF := L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
    ∀
    (h0 : zap.Logger.Error.spec (GF := etcdDistGF) (hG := hG))
    (h1 : zap.Error.spec (GF := etcdDistGF) (hG := hG))
    (h2 : zap.Logger.Info.spec (GF := etcdDistGF) (hG := hG))
    (h3 : zap.Logger.Warn.spec (GF := etcdDistGF) (hG := hG))
    (h4 : v2stats.NewServerStats.spec (GF := etcdDistGF) (hG := hG))
    (h5 : membership.RaftCluster.String.spec (GF := etcdDistGF) (hG := hG))
    (h6 : v2stats.NewLeaderStats.spec (GF := etcdDistGF) (hG := hG))
    (h7 : types.ID.String.spec (GF := etcdDistGF) (hG := hG))
    (h8 : bootstrappedRaft.newRaftNode.spec (GF := etcdDistGF) (hG := hG))
    -- (2026-10-27) the node API's node specs, at the cluster's storage model
    (h9 : ∀ γr : SrvRaft, letI := srvStor (GF := etcdDistGF) γr; node.Ready.spec (GF := etcdDistGF) (hG := hG))
    (h10 : ∀ γr : SrvRaft, letI := srvStor (GF := etcdDistGF) γr;
      node.Advance.spec (GF := etcdDistGF) (hG := hG))
    -- (2026-10-30, the repair) `node.Stop` (until then `node.Advance.dynamicSpec`)
    (h10d : ∀ γr : SrvRaft, letI := srvStor (GF := etcdDistGF) γr;
      node.Stop.spec (GF := etcdDistGF) (hG := hG))
    (h11 : ∀ γr : SrvRaft, letI := srvStor (GF := etcdDistGF) γr; node.Tick.spec (GF := etcdDistGF) (hG := hG))
    (h12 : ∀ γr : SrvRaft, letI := srvStor (GF := etcdDistGF) γr;
      node.ReadIndex.spec (GF := etcdDistGF) (hG := hG))
    (h13 : types.URLs.StringSlice.spec (GF := etcdDistGF) (hG := hG))
    (h14 : idutil.NewGenerator.spec (GF := etcdDistGF) (hG := hG))
    (h15 : notify.NewNotifier.spec (GF := etcdDistGF) (hG := hG))
    (h16 : addFeatureGateMetrics.spec (GF := etcdDistGF) (hG := hG))
    (h17 : prometheus.GaugeVec.With.spec (GF := etcdDistGF) (hG := hG))
    (h18 : membership.RaftCluster.SetVersionChangedNotifier.spec (GF := etcdDistGF) (hG := hG))
    (h19 : EtcdServer.Logger.spec (GF := etcdDistGF) (hG := hG))
    (h20 : config.ServerConfig.ReqTimeout.spec (GF := etcdDistGF) (hG := hG))
    (h21 : EtcdServer.FeatureEnabled.spec (GF := etcdDistGF) (hG := hG))
    (h22 : time.Duration.Seconds.spec (GF := etcdDistGF) (hG := hG))
    (h23 : math.Ceil.spec (GF := etcdDistGF) (hG := hG))
    (h24 : lease.NewLessor.specAt (GF := etcdDistGF) (hG := hG))
    (hTP : authSrvTPBuiltH (GF := etcdDistGF) (hG := hG))
    -- (step 6 of the auth-mode merge) what the uber-applier's contracts with auth on are built from
    (hKit : uberKitM (GF := etcdDistGF) (hG := hG))
    (Hp : mvcc.api.persistent.law (GF := etcdDistGF)) (Hr : mvcc.api.mvccState_reachable.law (GF := etcdDistGF))
    (hsh : mvcc.api.shapes.law (GF := etcdDistGF) (hG := hG))
    (hRS : mvcc.api.mvccReaders_split.law (GF := etcdDistGF))
    (hRevOf : mvcc.api.mvccRevTok_of.law (GF := etcdDistGF))
    (hRevP : mvcc.api.mvccRevTok_persistent.law (GF := etcdDistGF))
    (hCR : mvcc.api.mvccClosed_rest.law (GF := etcdDistGF))
    (h27 : newCorruptionChecker.spec (GF := etcdDistGF) (hG := hG))
    -- (#99 walx, 2026-12-19) `HashStorage()`'s two contracts (the bridge's `answerH`), at the thread bound the
    -- hash storage's read pool needs, which `NewServer`'s own `threadBound GF ≤ backend.rdPoolN` premise gives
    (h28 : ThreadBoundLe etcdDistGF (2 ^ 30) → mvcc.api.watchableStore.HashStorage.answerH (GF := etcdDistGF) (hG := hG))
    (h29 : schema.NewAuthBackend.spec (GF := etcdDistGF) (hG := hG))
    (h31 : v3compactor.New.spec (GF := etcdDistGF) (hG := hG))
    (h32 : EtcdServer.restoreAlarms.specObs (GF := etcdDistGF) (hG := hG))
    (h33 : EtcdServer.NewUberApplier.spec (GF := etcdDistGF) (hG := hG))
    (hLLC : EtcdServer.loadLeaseClaim.spec (GF := etcdDistGF) (hG := hG))
    (h35 : backend.backend.SetTxPostLockInsideApplyHook.spec (GF := etcdDistGF) (hG := hG))
    (h36 : config.ServerConfig.PeerDialTimeout.spec (GF := etcdDistGF) (hG := hG))
    (h37 : membership.RaftCluster.ID.spec (GF := etcdDistGF) (hG := hG))
    -- (prove-ps2-bootstage1, 2026-11-23) the cluster's `Version()`, for `bootOk`'s former `Hclok`/`Hcvm`/`Hisc` rows
    (hRCV : membership.RaftCluster.Version.spec (GF := etcdDistGF) (hG := hG))
    (h38 : rafthttp.Transport.Start.spec (GF := etcdDistGF) (hG := hG))
    (h39 : rafthttp.Transport.AddRemote.spec (GF := etcdDistGF) (hG := hG))
    (h41 : rafthttp.Transport.AddPeer.spec (GF := etcdDistGF) (hG := hG))
    (hPeerStop : rafthttp.peer.stop.spec (GF := etcdDistGF) (hG := hG))
    (hRemoteStop : rafthttp.remote.stop.spec (GF := etcdDistGF) (hG := hG))
    (h42 : mvcc.api.watchableStore.Close.spec (GF := etcdDistGF) (hG := hG))
    (h46 : schema.bucket.ID.spec (GF := etcdDistGF) (hG := hG))
    (h47 : schema.bucket.Name.spec (GF := etcdDistGF) (hG := hG))
    (h48 : schema.bucket.IsSafeRangeBucket.spec (GF := etcdDistGF) (hG := hG))
    (h49 : lease.lessor.GetLease.spec (GF := etcdDistGF) (hG := hG))
    (h50 : lease.lessor.Attach.spec (GF := etcdDistGF) (hG := hG))
    (h51 : lease.lessor.Detach.spec (GF := etcdDistGF) (hG := hG))
    (h52 : lease.lessor.SetRangeDeleter.spec (GF := etcdDistGF) (hG := hG))
    (h53 : lease.lessor.Lookup.spec (GF := etcdDistGF) (hG := hG))
    (h54 : lease.lessor.Grant.specDomain (GF := etcdDistGF) (hG := hG))
    (h55 : lease.lessor.Checkpoint.spec (GF := etcdDistGF) (hG := hG))
    (h56 : lease.Lease.TTL.spec (GF := etcdDistGF) (hG := hG))
    (h57 : lease.lessor.Promote.spec (GF := etcdDistGF) (hG := hG))
    (h58 : lease.lessor.Demote.spec (GF := etcdDistGF) (hG := hG))
    (h59 : lease.lessor.ExpiredLeasesC.spec (GF := etcdDistGF) (hG := hG))
    (h60 : backend.backend.ConcurrentReadTx.spec (GF := etcdDistGF) (hG := hG))
    (h61 : backend.backend.ReadTx.spec (GF := etcdDistGF) (hG := hG))
    (h62 : backend.backend.BatchTx.spec (GF := etcdDistGF) (hG := hG))
    (h63 : backend.backend.ForceCommit.spec (GF := etcdDistGF) (hG := hG))
    (h64 : backend.backend.Size.spec (GF := etcdDistGF) (hG := hG))
    (h65 : backend.backend.SizeInUse.spec (GF := etcdDistGF) (hG := hG))
    (h66 : backend.concurrentReadTx.RLock.spec (GF := etcdDistGF) (hG := hG))
    (h67 : backend.concurrentReadTx.RUnlock.spec (GF := etcdDistGF) (hG := hG))
    (h68 : backend.concurrentReadTx.UnsafeRange.spec (GF := etcdDistGF) (hG := hG))
    (h69 : backend.readTx.RLock.spec (GF := etcdDistGF) (hG := hG))
    (h70 : backend.readTx.RUnlock.spec (GF := etcdDistGF) (hG := hG))
    (h71 : backend.readTx.UnsafeRange.spec (GF := etcdDistGF) (hG := hG))
    (h72 : backend.batchTxBuffered.LockInsideApply.spec (GF := etcdDistGF) (hG := hG))
    (h73 : backend.batchTxBuffered.LockOutsideApply.spec (GF := etcdDistGF) (hG := hG))
    (h74 : backend.batchTxBuffered.UnsafeSeqPut.spec (GF := etcdDistGF) (hG := hG))
    (h75 : backend.batchTxBuffered.Unlock.spec (GF := etcdDistGF) (hG := hG))
    (h76 : backend.batchTxBuffered.UnsafeRange.spec (GF := etcdDistGF) (hG := hG))
    (h77 : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := etcdDistGF) (hG := hG))
    (h78 : ∀ γr : SrvRaft, letI := srvStor (GF := etcdDistGF) γr;
      node.Propose.spec (GF := etcdDistGF) (hG := hG))
    (h79 : EtcdServer.MemberID.spec (GF := etcdDistGF) (hG := hG))
    (h80 : EtcdServer.Leader.spec (GF := etcdDistGF) (hG := hG))
    (h81 : EtcdServer.Term.spec (GF := etcdDistGF) (hG := hG))
    (h82 : EtcdServer.ForceSnapshot.spec (GF := etcdDistGF) (hG := hG))
    (h83 : consistentIndex.ConsistentIndex.spec (GF := etcdDistGF) (hG := hG))
    (h84 : EtcdServer.ClusterVersion.spec (GF := etcdDistGF) (hG := hG))
    (h85 : MemoryStorage.Snapshot.spec (GF := etcdDistGF) (hG := hG))
    (h86 : ∀ γr : SrvRaft, letI := srvStor (GF := etcdDistGF) γr;
      node.ApplyConfChange.spec (GF := etcdDistGF) (hG := hG))
    -- (2026-10-30, the repair) the fresh `MemoryStorage`'s methods `StartNode`'s `bootStorage` runs
    -- (`srvMem_bootStorage`; until then `node.ApplyConfChange.dynamicSpec`)
    (h86d : MemoryStorage.InitialState.spec (GF := etcdDistGF) (hG := hG))
    (h86e : MemoryStorage.LastIndex.spec (GF := etcdDistGF) (hG := hG))
    (h86f : MemoryStorage.FirstIndex.spec (GF := etcdDistGF) (hG := hG))
    (h86g : MemoryStorage.Term.spec (GF := etcdDistGF) (hG := hG))
    (h86h : MemoryStorage.Entries.spec (GF := etcdDistGF) (hG := hG))
    -- (D21 M2) the inbound path: raft's `Step` and reports, the server's `Process` and co.
    (h87 : ∀ γr : SrvRaft, letI := srvStor (GF := etcdDistGF) γr; node.Step.spec (GF := etcdDistGF) (hG := hG))
    (h88 : ∀ γr : SrvRaft, letI := srvStor (GF := etcdDistGF) γr;
      node.ReportUnreachable.spec (GF := etcdDistGF) (hG := hG))
    (h89 : ∀ γr : SrvRaft, letI := srvStor (GF := etcdDistGF) γr;
      node.ReportSnapshot.spec (GF := etcdDistGF) (hG := hG))
    (h90 : EtcdServer.Process.spec (GF := etcdDistGF) (hG := hG))
    (h91 : EtcdServer.IsIDRemoved.spec (GF := etcdDistGF) (hG := hG))
    (h92 : EtcdServer.ReportUnreachable.spec (GF := etcdDistGF) (hG := hG))
    (h93 : EtcdServer.ReportSnapshot.spec (GF := etcdDistGF) (hG := hG))
    -- (leases T3, 2026-10-25) the backend's delete, for the lessor's in the store's contract
    (h94 : backend.batchTxBuffered.UnsafeDelete.spec (GF := etcdDistGF) (hG := hG))
    -- (the lease-revoke plan, 2026-10-31) the lessor's `Revoke`, for `isApplyLessor`'s clause
    (h95 : lease.lessor.Revoke.specDomain (GF := etcdDistGF) (hG := hG))
    -- (2026-11-01, J8a-5) the alarm store's `Get` with no alarm, for the uber-applier's construction
    (hAG : v3alarm.AlarmStore.Get.spec (GF := etcdDistGF) (hG := hG))
    -- (R-D1, 2026-11-04) the error paths' `b.Close()` (until then `bootOk`'s `#Hclose`)
    (hBSC : bootstrappedServer.Close.spec (GF := etcdDistGF) (hG := hG))
    -- (M2) the compacting store's backend contract's specs, and the compactor's run precondition's (the
    -- server's `Rev` and `Compact`, `CompactEnv.lean`); unconditional since the `cmp` removal's Stage B′
    (hLSR : backend.backend.LockForSafeRangeDelete.spec (GF := etcdDistGF) (hG := hG))
    (hUSR : backend.backend.UnlockForSafeRangeDelete.spec (GF := etcdDistGF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := etcdDistGF) (hG := hG))
    (hCmpS : EtcdServer.Compact.spec (GF := etcdDistGF) (hG := hG))
    -- (the import tiers, 2026-11-18) the node's start composed over raft's linked results
    (hNodeStart : raftNode_of_StartNode.law (GF := etcdDistGF) (hG := hG))
    -- (keepfix (c), sub-goal 1; pending until the bootlaw merge) `bootstrap`'s contract's `srvTermPos`
    (hTermPos : srvTermPos_of_cluster.law (GF := etcdDistGF))
    -- (cluster-writers, 2026-12-08) the cluster's remaining apply rows, proved (until then `bootOk`'s `Hisc`)
    (hClR : clusterRestLaw.spec (GF := etcdDistGF) (hG := hG))
    -- (2026-12-11) `Members()` of the apply thread's members (the AddPeer loop; `members_wp_dir`)
    (hMem : membership.RaftCluster.Members.specMem (GF := etcdDistGF) (hG := hG))
    (hBSCM : bootstrappedServer.Close.specTag (GF := etcdDistGF) (hG := hG))
    (hLend : Perennial.EtcdGrove.etcd_dist.Skel.codeR_lend.law R SdL Rc Rn L),
    ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft)
      (id : w64) (ctxs : List (List w8)) (ρ : ReqNames) (E₀ : apply.AEnv etcdDistGF) (N : Nat)
      (Φs : w64 → w64 → List w8 → GName → IProp etcdDistGF)
      (γn : NetNames etcdDistGF) (dir : w64 → List GoString)
      (γd : GName)
      (m : lease.Mode)
      -- (F7 step 2) the member's lessor name, the caller's
      (γl : GName)
      -- (#50 F7 S2, P-A1) the member's auth names, the caller's
      (γa : auth.AuthNames)
      -- (G2) the skeleton's names: the unborn stores, the member invariant's, the fresh cell's and the code's tokens,
      -- the vacancy's arm, the boot share's data state
      (γw γds γc γmt γma γh γp γcl γst γil : GName) (x : CrashNames) (dd0 : Perennial.EtcdGrove.etcd_dist.Skel.DA)
      -- (I-S, I-W; W45 Addendum 7, P1.b′) the server's own-snapshot hook (`RNNames.sdo`, `newRaftNode`'s `sdO`), the
      -- caller's: the seam's `K.Sd` at the floor the data store pinned
      (Sd : w64 → IProp etcdDistGF)
      -- (I-S, I-W; WAL lead 17, ledger "W02's `hWh`: P1 fails …", A) the floor the data store pinned: `Sd` is the lend's
      -- hook at it, and raft's lend's receipt `Rc` names it (the fresh keep's handover reads the WAL store's records at it)
      (γf : GName),
    let KPin := X04.memberPinnedSeam cn dep bl i π a L γw γds γf
    Sd = SdL L γf →
    id ≠ W64 0 →
    ρ.rd.raft = ⟨γ, [], W64 0⟩ →
    γ = { (memberDataNU cn dep bl i).γ with reg := γ.reg } →
    γ.rule = srvRule (W64 0) γ.boot →
    (clusterNoSnap γ.cl → 2 ^ 48 ≤ uint.Z cfg.SnapshotCatchUpEntries') →
    ρ.rd.kv.c0 = W64 0 → ρ.rd.kv.ch0 = apply.alarmChain true false false →
    ρ.rd.kv.log0 = [[], []] →
    mvcc.batchLimitOk cfg.CompactionBatchLimit' →
    v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes') →
    v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps') →
    v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' ρ.rd.kv.cret →
    E₀.Nx = srvApi.kvNx ρ.rd →
    threadBound etcdDistGF ≤ backend.rdPoolN →
    receiptBound etcdDistGF ≤ 2 ^ 48 → receiptBound etcdDistGF ≤ N + 1 →
    γ.boot.length ≤ 2 ^ 60 →
    ρ.ids.pfx = idPfxOf (W16 (uint.Z id)) → Φs ρ.ids.pfx = srvFloorFact E₀ →
    (∃ p : Loc, p ≠ null ∧ cfg.ServerFeatureGate' = interface.mkOk
      (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #p) →
    netDirOk dir →
    peerURLsDir dir id U.peer →
    etcdURLsFit U.peer → etcdURLsFit U.client → cfg.Name'.length < 2 ^ 20 →
    raftNode.bootCfg cfg → lease.minTTLCfg ρ.rd.kv.lt.D ρ.rd.kv.lt.mt cfg → rafthttp.bootCfg dir γ.vs →
    cfg.AuthToken' = go!"simple" ∧ 0 < uint.Z cfg.TokenTTL' ∧ uint.Z cfg.TokenTTL' < 2 ^ 32 →
    lease.bootCfg (GF := etcdDistGF) ρ.rd.kv.lm m ρ.rd.kv.au →
    bootCfgOk cfg → bootCfgFresh cfg U → N + 7 + bootWB ≤ backend.wbInit →
    R.cl = γ.cl → R.id = id →
    R.cfgOk cfg → R.dataNamesOk L γ.cl N γn.N.img γd → Perennial.EtcdGrove.etcd_dist.Skel.bootFreshOk cfg U γ → id = bootGo.id cfg U → ctxs = bootGo.ctxs U cfg.InitialClusterToken' →
    dir = bootGo.dir U cfg.InitialClusterToken' →
    memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken' →
    letI : MemStorReg etcdDistGF := ⟨γ.reg⟩
    {{ "#Hbnet" ∷ (∃ H : http.HttpNet etcdDistGF, bootNetOk H cfg U) ∗ -- (#50 F7 S2, P-A1; no-mode N3 m5a: every server) `γa`'s fresh authorities (`srvAuthNamesFresh`)
        "Hγa" ∷ srvAuthNamesFresh γa ∗
        -- (F7 step 2) half of `γl`'s ghost map authority at `∅` and the slot holding the other half
        "Hlslot" ∷ (ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl) ∗
        "#Hpkg" ∷ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        "Htok" ∷ threadTok ∗
        "#Hfg" ∷ isFeatureGate cfg.ServerFeatureGate' ∗
        "#Hlcp" ∷ featureIs cfg.ServerFeatureGate' go!"LeaseCheckpoint" false ∗
        -- (G2) `codeFresh`'s pieces (the unborn stores, the member invariant, the boot share, the fresh cell, the code's tokens)
        "Hws" ∷ (R.FW L).walProbeU γw ∗ "Hds" ∷ (R.FD L).isDataStoreU γds ∗
        "#Hmi" ∷ Perennial.EtcdGrove.etcd_dist.Skel.memberInvU R.K
          (Perennial.EtcdGrove.etcd_dist.Skel.RHf (G := hG.goose_globalGS) R L γw γp γst) (R.WH L γw) (R.U L γw) ((R.FD L).preFinU γds) R.cl R.id γw γds γc γmt γma ∗
        "Hbpre" ∷ Perennial.EtcdGrove.etcd_dist.Skel.bootPreU γds γc dd0 ∗
        "#Hcell" ∷ Perennial.EtcdGrove.etcd_dist.Skel.freshCell (G := hG.goose_globalGS) R L γw γds γma γh γp γcl γst ∗
        "Hth" ∷ token (GF := etcdDistGF) γh ∗ "Hts" ∷ token (GF := etcdDistGF) γst ∗
        "#HpinF" ∷ bornPinD γds γf ∗ "#HrowsF" ∷ □ R.rows L ∗
        "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
        "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := etcdDistGF)⌝ ∗
        "#Hcfgro" ∷ bootCfgRO cfg U ∗ "Hrauth" ∷ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        -- (d4-hsc core) raft's boot token and the vacancy armed at the kit's arm (`compK` `.fresh`'s); raft's durable
        -- state and the WAL's history are lent (`rnFreshLendK`), made from `bootstrap`'s extra post
        "Hnboot" ∷ (nodeBoot γ.cl srvClusterN γ.vs ctxs id ∗ nodeVacantA γ.cl id x) ∗
        "#Hsrl" ∷ srvRaftLogInv ρ.rd.raft ∗
        "#Hidc" ∷ idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
        "#Hpfxi" ∷ idPfxInv ρ.ids.gen ρ.ids.pfx ∗
        "#Hidk" ∷ idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ "#HNZ0" ∷ idNoZero ρ.ids ∗
        "#Hpmint" ∷ srvPropMint ρ.rd.raft ρ.ids ∗ "#Hrdctx" ∷ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
        "Hids" ∷ idShare ρ.ids ∗
        "Hwtok" ∷ idWaitTok ρ.ids ∗
        "Hspw" ∷ (⌜ρ.rd.kv.lm = .revocable⌝ -∗
          ∃ b, spLive ρ.rd.raft ρ.rd.kv id b (memberDataNU cn dep bl i).γr 0) ∗
        "Hkvs" ∷ srvApi.newServerStoreFreshA E₀.γs ∗
        "Hcok" ∷ ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗
        "Hrev" ∷ ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
        "Hrd" ∷ srvReadNamesFreshNK ρ.rd ∗
        "Hlw" ∷ srvLateFresh ρ ∗
        "HilFlag" ∷ dghostVar γil (DFrac.own 1) false ∗
        "#Hkvinv" ∷ kvInv ρ.rd.raft ρ.rd.kv ∗
        "#Hnet" ∷ netHttpOk γn id ∗ "#Hpao" ∷ peerAddrsOk γn ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
        "%Hsloc" ∷ ⌜γ.snapLoc id = some γd⌝ ∗
        -- (I-S, I-W; ledger "the fresh core starts raft at the seam's snapshot hook") the received-snapshot row at the
        -- seam's hook `Sd` (`NodeStartSpec`'s `#Hsdr`, `seamRecvRow`), from receipt 0 and the opened data store, which
        -- it gives back
        "#Hsdr" ∷ □ (Perennial.EtcdGrove.etcd_dist.Skel.snapAvailR (GF := etcdDistGF) γma 0 -∗ (R.FD L).isDataStoreO γds -∗
          (R.FD L).isDataStoreO γds ∗
          □ (∀ j : w64, □ (∀ γd' : GName, ⌜γ.snapLoc id = some γd'⌝ -∗ snapSaved γd' j) -∗
            £ 1 -∗ |NC={⊤}=> □ Sd j)) ∗
        "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
        "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
        "#Hcci" ∷ context.isClosedchanInit }}
      (App (Val (@! NewServer)) (Val #cfg))
    {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err); (
        (⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
        ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
          ∃ (gBoot : GName) (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp etcdDistGF) (E : apply.AEnv etcdDistGF)
            (γrn : RNNames etcdDistGF) (b : GoInterface) (γk : GName) (τ : SrvTr etcdDistGF) (i0 : Fs.Ino) (h : WalH etcdDistGF) (p key : GName),
            ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧ mvcc.api.mvccLeases E.γ = γl ∧
              γrn.wal.h = h ∧ γrn.id = id⌝ ∗
            dghostVar γil DFrac.discard true ∗
            (KPin γA p).Qo γrn ∗ (KPin γA p).Qs i0 h ∗
            srvServePooled srv E ∗ srvWatchBuilt srv E ∗ etcd_dist.server.srvLiveDf srv E ∗
            backend.SnapshotPipe.snapshotReady γ E ∗
            srvBuiltRCL (some (X04.memberPinModeFor cn dep bl i π a L γw γds γf none γA p srv γrn.commit0 key
              (X04.pinSlot L cn dep bl i γds γf key))) (.on γa) srv γA ci TM E ρ ρ.rd ρ.rd.raft.raft.boot.length
              (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk) true)
              γrn b (W64 0) (W64 0) (W64 0) bootKVOn N (rnWalTokLK γrn (srvRAddr srv))
              (crLink ρ.rd ρ.lw ρ.rd.raft.raft.boot.length γil)
              (srvPrI ρ.rd ρ.rd.raft.raft.boot.length γA.ph.ls) (some (1 : Qp).half.half)
              (crFreshTMt ρ.lw (fun _ _ => iprop(True)) (fun _ _ _ => iprop(True)) ρ.rd.raft.raft.cl none)
              (hookWithNames γA (crHookAt (freshCITriple ρ.lw) (1 : Qp).half.half))
              (ciSavedFreshAt gBoot ρ.lw ρ.rd.raft.raft.cl)
              (crRestartMSt gBoot ρ.rd ρ.lw γil ρ.rd.raft.raft.boot.length (freshBootSeed gBoot ρ.lw)
                ρ.rd.raft.raft.cl γA γrn)
              crRestartChan (crRestartRow p ρ.lw backend.backend.wp_Snapshot).be
              (crFreshTMht ρ.lw (fun _ _ => iprop(True)) (fun _ _ _ => iprop(True)) ρ.rd.raft.raft.cl none) ∗
            srvServeBuilt srv E cfg ∗
            srvSVRes srv E ∗
            srvMonitorCfg srv cfg ∗
            -- (#99 boot5) what the corruption checks take (`srvCorruptRaw`)
            srvCorruptRaw srv E dir ∗
            srvReadyCloser srv E ∗
            srvNetMember γn srv id τ ∗ srvTrTok γn τ ∗
            srvServeSlots γn τ ∗
            lease.srvInv srv E m ∗
          □ (⌜m = .revocable⌝ -∗ etcd_dist.server.memberTag E ρ.rd) ∗
            srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
            □ srvAuthStoreOn srv E.authMode E.RD ∗ tokRegistry ρ.rd.raft γa.tok ∗ srvRootAuth srv γa ∗
            srvStop.keepL srv cfg E γrn γk (KPin γA p).RD) }} := by
  intro L R SdL Rc Rn
  letI : GooseLocalGS etcdDistGF := L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h10d h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 hTP hKit
    Hp Hr hsh hRS hRevOf hRevP hCR h27 h28 h29 h31 h32 h33 hLLC h35 h36 h37 hRCV h38 h39 h41 hPeerStop
    hRemoteStop h42 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67
    h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84 h85 h86 h86d h86e h86f h86g h86h h87
    h88 h89 h90 h91 h92 h93 h94 h95 hAG hBSC hLSR hUSR hUP hCmpS hNodeStart hTermPos hClR hMem hBSCM hLend
  intro cfg U γ id ctxs ρ E₀ N Φs γn dir γd m γl γa γw γds γc γmt γma γh γp γcl γst γil x dd0 Sd γf KPin HSdL
    Hidnz HρRaft HregPin Hrule Hscum Hc0 Hch0 Hlog0 Hcbl Hmrb Hmto Hcb HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs
    Hfgp Hdirok HpU HfU HfC HnmF Hrnc Hmtc Hdirs Hauthcfg Hlbc Hbco Hbcf Hbwb HRcl HRid Hcfg0 Hdn0 HbFok
    Hid0 Hctx0 Hdir0 Hmem0
  letI : MemStorReg etcdDistGF := ⟨γ.reg⟩
  have h := NewServer.wp_proofFreshGuardedErr (G := G) (π := π) (fun _ => True) errNe cn dep bl i a hcw L₀ ht hb errAny_errNe
    (fun lw γil γkv => X04.fresh_callWriter cn dep bl i (X04.pinInputs a) lw γil γkv (atCtx L₀) rfl ht hb)
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h10d h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
    (authSrvTPAtHErr_errNe true hTP) hKit Hp Hr hsh hRS hRevOf hRevP hCR h27 h28 h29 h31 h32 h33 hLLC h35
    h36 h37 hRCV (rafthttp.Transport.Start.specErrT_of_specErr errNe _ h38) h39 h41 hPeerStop hRemoteStop h42 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58
    h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84
    h85 h86 h86d h86e h86f h86g h86h h87 h88 h89 h90 h91 h92 h93 h94 h95 hAG hBSC hLSR hUSR hUP hCmpS
    hNodeStart hTermPos hClR hMem hBSCM hLend
    cfg U γ id ctxs ρ E₀ N Φs γn dir γd m γl γa γw γds γc γmt γma γh γp γcl γst γil x dd0 Sd γf HSdL
    Hidnz HρRaft HregPin Hrule Hscum Hc0 Hch0 Hlog0 Hcbl Hmrb Hmto Hcb HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs
    Hfgp Hdirok HpU HfU HfC HnmF Hrnc Hmtc Hdirs Hauthcfg Hlbc Hbco Hbcf Hbwb HRcl HRid Hcfg0 Hdn0 HbFok
    Hid0 Hctx0 Hdir0 Hmem0 trivial
  iintro %Φ Hpre HΦ
  iapply h $$ Hpre
  iintro !> %srv %err H
  iapply HΦ
  icases H with (⟨%h1, %h2, Htok⟩ | H)
  · ileft; iframe Htok; ipureintro; exact ⟨h1, h2⟩
  · iright; iexact H

end freshWriter

end EtcdGrove
end Perennial
