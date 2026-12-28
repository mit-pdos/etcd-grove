/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/NewServer.lean`. Lean-first (no Rocq
counterpart); placed at the server-construction unit's stage N0 (2026-10-16), unit N1's to prove
(D13 and D13a-d, `notes/decisions.md`). The hypotheses are the callees' specs in the order of
`etc/link-lean-first-server.txt` (`NewServer: …`); raft's node methods are for the raft wrapper's
composition (`raftNode_of_StartNode`, `NodeStart.lean`, restated with the environment chosen
before the call: N1).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RootTok
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRawBoot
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
import Perennial.Golang.Theory.FloatRound
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkClose

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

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

-- (2026-10-22) the unused-variables linter walks the proof's info tree: 30s of this module's
-- CPU (on the build's critical path)
set_option linter.unusedVariables false in
set_option maxRecDepth 100000 in
set_option pp.maxSteps 200000 in
set_option maxHeartbeats 0 in
theorem NewServer.wp_proofGAtA_keeps
    (h0 : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (h1 : zap.Error.spec (GF := GF) (hG := hG))
    (h2 : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (h3 : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (h4 : v2stats.NewServerStats.spec (GF := GF) (hG := hG))
    (h5 : membership.RaftCluster.String.spec (GF := GF) (hG := hG))
    (h6 : v2stats.NewLeaderStats.spec (GF := GF) (hG := hG))
    (h7 : types.ID.String.spec (GF := GF) (hG := hG))
    (h8 : bootstrappedRaft.newRaftNode.spec (GF := GF) (hG := hG))
    -- (2026-10-27) the node API's node specs, at the cluster's storage model
    (h9 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr; node.Ready.spec (GF := GF) (hG := hG))
    (h10 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Advance.spec (GF := GF) (hG := hG))
    -- (2026-10-30, the repair) `node.Stop` (until then `node.Advance.dynamicSpec`)
    (h10d : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Stop.spec (GF := GF) (hG := hG))
    (h11 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr; node.Tick.spec (GF := GF) (hG := hG))
    (h12 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReadIndex.spec (GF := GF) (hG := hG))
    (h13 : types.URLs.StringSlice.spec (GF := GF) (hG := hG))
    (h14 : idutil.NewGenerator.spec (GF := GF) (hG := hG))
    (h15 : notify.NewNotifier.spec (GF := GF) (hG := hG))
    (h16 : addFeatureGateMetrics.spec (GF := GF) (hG := hG))
    (h17 : prometheus.GaugeVec.With.spec (GF := GF) (hG := hG))
    (h18 : membership.RaftCluster.SetVersionChangedNotifier.spec (GF := GF) (hG := hG))
    (h19 : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (h20 : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (h21 : EtcdServer.FeatureEnabled.spec (GF := GF) (hG := hG))
    (h22 : time.Duration.Seconds.spec (GF := GF) (hG := hG))
    (h23 : math.Ceil.spec (GF := GF) (hG := hG))
    (h24 : lease.NewLessor.specAt (GF := GF) (hG := hG))
    (hTP : authSrvTPBuiltH (GF := GF) (hG := hG))
    -- (step 6 of the auth-mode merge) what the uber-applier's contracts with auth on are built from
    (hKit : uberKitM (GF := GF) (hG := hG))
    (h26 : mvcc.api.New.spec (GF := GF) (hG := hG))
    -- (R6, 2026-11-07, the `lean` merge) mvcc's API laws the boot uses (the store over its
    -- storage, `BootStore.boot_storage`; the store invariant, `bootStore_holds`; the readers'
    -- census of the error paths, `stop_census`; the compactor's revision getter)
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hfresh : mvcc.api.mvccImage_fresh.law (GF := GF))
    (hopen : mvcc.api.etcdStorage_open.law (GF := GF))
    (hrest : mvcc.api.backendRest_open.law (GF := GF))
    (hRS : mvcc.api.mvccReaders_split.law (GF := GF))
    (hRevOf : mvcc.api.mvccRevTok_of.law (GF := GF))
    (hRevP : mvcc.api.mvccRevTok_persistent.law (GF := GF))
    (hCR : mvcc.api.mvccClosed_rest.law (GF := GF))
    (hSR : mvcc.api.mvccStorageFor_rest.law (GF := GF))
    (h27 : newCorruptionChecker.spec (GF := GF) (hG := hG))
    -- (#99 walx, 2026-12-19) `HashStorage()`'s two contracts (the bridge's `answerH`), at the thread bound the
    -- hash storage's read pool needs, which `NewServer`'s own `threadBound GF ≤ backend.rdPoolN` premise gives
    (h28 : ThreadBoundLe GF (2 ^ 30) → mvcc.api.watchableStore.HashStorage.answerH (GF := GF) (hG := hG))
    (h29 : schema.NewAuthBackend.spec (GF := GF) (hG := hG))
    (h31 : v3compactor.New.spec (GF := GF) (hG := hG))
    (h32 : EtcdServer.restoreAlarms.spec (GF := GF) (hG := hG))
    (h33 : EtcdServer.NewUberApplier.spec (GF := GF) (hG := hG))
    (h34 : EtcdServer.getTxPostLockInsideApplyHook.spec (GF := GF) (hG := hG))
    (hLLC : EtcdServer.loadLeaseClaim.spec (GF := GF) (hG := hG))
    (h35 : backend.backend.SetTxPostLockInsideApplyHook.spec (GF := GF) (hG := hG))
    (h36 : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG))
    (h37 : membership.RaftCluster.ID.spec (GF := GF) (hG := hG))
    -- (prove-ps2-bootstage1, 2026-11-23) the cluster's `Version()`, for `bootOk`'s former `Hclok`/`Hcvm`/`Hisc` rows
    (hRCV : membership.RaftCluster.Version.spec (GF := GF) (hG := hG))
    (h38 : rafthttp.Transport.Start.spec (GF := GF) (hG := hG))
    (h39 : rafthttp.Transport.AddRemote.spec (GF := GF) (hG := hG))
    (h41 : rafthttp.Transport.AddPeer.spec (GF := GF) (hG := hG))
    (hPeerStop : rafthttp.peer.stop.spec (GF := GF) (hG := hG))
    (hRemoteStop : rafthttp.remote.stop.spec (GF := GF) (hG := hG))
    (h42 : mvcc.api.watchableStore.Close.spec (GF := GF) (hG := hG))
    (h46 : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (h47 : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (h48 : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (h49 : lease.lessor.GetLease.spec (GF := GF) (hG := hG))
    (h50 : lease.lessor.Attach.spec (GF := GF) (hG := hG))
    (h51 : lease.lessor.Detach.spec (GF := GF) (hG := hG))
    (h52 : lease.lessor.SetRangeDeleter.spec (GF := GF) (hG := hG))
    (h53 : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (h54 : lease.lessor.Grant.specDomain (GF := GF) (hG := hG))
    (h55 : lease.lessor.Checkpoint.spec (GF := GF) (hG := hG))
    (h56 : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (h57 : lease.lessor.Promote.spec (GF := GF) (hG := hG))
    (h58 : lease.lessor.Demote.spec (GF := GF) (hG := hG))
    (h59 : lease.lessor.ExpiredLeasesC.spec (GF := GF) (hG := hG))
    (h60 : backend.backend.ConcurrentReadTx.spec (GF := GF) (hG := hG))
    (h61 : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (h62 : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (h63 : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))
    (h64 : backend.backend.Size.spec (GF := GF) (hG := hG))
    (h65 : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (h66 : backend.concurrentReadTx.RLock.spec (GF := GF) (hG := hG))
    (h67 : backend.concurrentReadTx.RUnlock.spec (GF := GF) (hG := hG))
    (h68 : backend.concurrentReadTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (h69 : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (h70 : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (h71 : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (h72 : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (h73 : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (h74 : backend.batchTxBuffered.UnsafeSeqPut.spec (GF := GF) (hG := hG))
    (h75 : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (h76 : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (h77 : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (h78 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Propose.spec (GF := GF) (hG := hG))
    (h79 : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (h80 : EtcdServer.Leader.spec (GF := GF) (hG := hG))
    (h81 : EtcdServer.Term.spec (GF := GF) (hG := hG))
    (h82 : EtcdServer.ForceSnapshot.spec (GF := GF) (hG := hG))
    (h83 : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (h84 : EtcdServer.ClusterVersion.spec (GF := GF) (hG := hG))
    (h85 : MemoryStorage.Snapshot.spec (GF := GF) (hG := hG))
    (h86 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ApplyConfChange.spec (GF := GF) (hG := hG))
    -- (2026-10-30, the repair) the fresh `MemoryStorage`'s methods `StartNode`'s `bootStorage` runs
    -- (`srvMem_bootStorage`; until then `node.ApplyConfChange.dynamicSpec`)
    (h86d : MemoryStorage.InitialState.spec (GF := GF) (hG := hG))
    (h86e : MemoryStorage.LastIndex.spec (GF := GF) (hG := hG))
    (h86f : MemoryStorage.FirstIndex.spec (GF := GF) (hG := hG))
    (h86g : MemoryStorage.Term.spec (GF := GF) (hG := hG))
    (h86h : MemoryStorage.Entries.spec (GF := GF) (hG := hG))
    -- (D21 M2) the inbound path: raft's `Step` and reports, the server's `Process` and co.
    (h87 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr; node.Step.spec (GF := GF) (hG := hG))
    (h88 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReportUnreachable.spec (GF := GF) (hG := hG))
    (h89 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReportSnapshot.spec (GF := GF) (hG := hG))
    (h90 : EtcdServer.Process.spec (GF := GF) (hG := hG))
    (h91 : EtcdServer.IsIDRemoved.spec (GF := GF) (hG := hG))
    (h92 : EtcdServer.ReportUnreachable.spec (GF := GF) (hG := hG))
    (h93 : EtcdServer.ReportSnapshot.spec (GF := GF) (hG := hG))
    -- (leases T3, 2026-10-25) the backend's delete, for the lessor's in the store's contract
    (h94 : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    -- (the lease-revoke plan, 2026-10-31) the lessor's `Revoke`, for `isApplyLessor`'s clause
    (h95 : lease.lessor.Revoke.specDomain (GF := GF) (hG := hG))
    -- (2026-11-01, J8a-5) the alarm store's `Get` with no alarm, for the uber-applier's construction
    (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG))
    -- (R-D1, 2026-11-04) the error paths' `b.Close()` (until then `bootOk`'s `#Hclose`)
    (hBSC : bootstrappedServer.Close.spec (GF := GF) (hG := hG))
    -- (M2) the compacting store's backend contract's specs, and the compactor's run precondition's (the
    -- server's `Rev` and `Compact`, `CompactEnv.lean`); unconditional since the `cmp` removal's Stage B′
    (hLSR : backend.backend.LockForSafeRangeDelete.spec (GF := GF) (hG := hG))
    (hUSR : backend.backend.UnlockForSafeRangeDelete.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hCmpS : EtcdServer.Compact.spec (GF := GF) (hG := hG))
    -- (the import tiers, 2026-11-18) the node's start composed over raft's linked results
    (hNodeStart : raftNode_of_StartNode.law (GF := GF) (hG := hG))
    -- (keepfix (c), sub-goal 1; pending until the bootlaw merge) `bootstrap`'s contract's `srvTermPos`
    (hTermPos : srvTermPos_of_cluster.law (GF := GF))
    -- (cluster-writers, 2026-12-08) the cluster's remaining apply rows, proved (until then `bootOk`'s `Hisc`)
    (hClR : clusterRestLaw.spec (GF := GF) (hG := hG))
    -- (2026-12-11) `Members()` of the apply thread's members (the AddPeer loop; `members_wp_dir`)
    (hMem : membership.RaftCluster.Members.specMem (GF := GF) (hG := hG)) :
    -- (CS-6, 2026-12-02) `NewServer.specGAtA` with the keep-mode built part and the partial keep row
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
      (R : IProp GF),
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
    etcdURLsFit U.peer → etcdURLsFit U.client → cfg.Name'.length < 2 ^ 20 →
    raftNode.bootCfg cfg → lease.minTTLCfg ρ.rd.kv.lt.D ρ.rd.kv.lt.mt cfg → rafthttp.bootCfg dir γ.vs →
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
        "#Hboot" ∷ bootstrapContractFAt true R cfg U γ id ctxs N dir ∗ "HR" ∷ R ∗
        "#Hzlg" ∷ zapLoggerOk cfg.Logger' ∗
        "#Hvoff" ∷ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        "#Hcfgro" ∷ bootCfgRO cfg U ∗ "Hrauth" ∷ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        "Hwdf" ∷ wal.bootRes cfg ∗
        "Hnboot" ∷ (nodeBoot γ.cl srvClusterN γ.vs ctxs id ∗ raftState γ.cl id RaftState.init ∗
          nodeVacant γ.cl id) ∗
        "#Hsrl" ∷ srvRaftLogInv ρ.rd.raft ∗
        "#Hidc" ∷ idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts ∗
        "#Hpfxi" ∷ idPfxInv ρ.ids.gen ρ.ids.pfx ∗
        "#Hidk" ∷ idKeyFactAt ρ.ids.fs ρ.ids.key E₀.γs.slog ∗ "#HNZ0" ∷ idNoZero ρ.ids ∗
        "#Hpmint" ∷ srvPropMint ρ.rd.raft ρ.ids ∗ "#Hrdctx" ∷ srvRdCtxInv ρ.rd.raft ρ.ids.issued ∗
        "Hids" ∷ idShare ρ.ids ∗
        "Hwtok" ∷ idWaitTok ρ.ids ∗
        -- (pg14) the registration right (`NewServer.specGAtA`'s `"Hsp"`; registered at step 4)
        "Hsp" ∷ (⌜ρ.rd.kv.lm = .revocable⌝ -∗ spRight ρ.rd.kv id) ∗
        "Hkvs" ∷ srvApi.newServerStoreFreshA E₀.γs ∗
        "Hcok" ∷ ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗
        "Hrev" ∷ ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
        "Hrd" ∷ srvReadNamesFreshNK ρ.rd ∗
        "Hlw" ∷ srvLateFresh ρ ∗
        "#Hkvinv" ∷ kvInv ρ.rd.raft ρ.rd.kv ∗
        -- (lease 7(b) Phase B, 2026-12-11) every listed peer URL answering the raft protocol (`peerAddrsOk`;
        -- `rafthttp.memberNet`'s), for the request path's `srvPeersOk`
        "#Hpao" ∷ peerAddrsOk γn ∗
        "#Hnet" ∷ netHttpOk γn id ∗ "%Hγn" ∷ ⌜γn.N = srvNet γ ∧ γn.dir = dir⌝ ∗
        "%Hsloc" ∷ ⌜γ.snapLoc id = some γd⌝ ∗ "Hsdir" ∷ ghostMapAuth γd 1 (∅ : GMap w64 Unit) ∗
        "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
        "%Hmmap" ∷ ⌜storage.openMmapOk cfg⌝ ∗
        "#Hcci" ∷ context.isClosedchanInit }}
      (App (Val (@! NewServer)) (Val #cfg))
    {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err); R ∗ (
        (⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
        ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
          ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
            (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF),
            ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧ mvcc.api.mvccLeases E.γ = γl⌝ ∗
            -- (etcd-grove#98 Serve_dist P1, 2026-12-19) the token registry at `γa`'s token map
            tokRegistry ρ.rd.raft γa.tok ∗
            -- (CS-6) the partial keep row (`srvKeepRowP`), the stop's token in it
            srvKeepRowP γ id cfg.DataDir' cfg.DedicatedWALDir' γrn ∗
            srvServeStock srv E ∗
            srvWatchBuilt srv E ∗
            srvBuiltGK srv γA ci TM E ρ ρ.rd (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk))
              γrn b (W64 0)
              (W64 0) bootKVOn N ∗
            srvBuildGap srv γrn ρ.rd.cursor (W64 0) (W64 0) ∗
            srvServeBuilt srv E cfg ∗
            srvSVRes srv E ∗
            srvMonitorCfg srv cfg ∗
            -- (#99 boot5) what the corruption checks take (`srvCorruptRaw`)
            srvCorruptRaw srv E dir ∗
            srvReadyCloser srv E ∗
            srvNetMember γn srv id τ ∗ srvTrTok γn τ ∗
            ([∗list] _x ∈ List.replicate http.httpProcSlots (), srvServeRes γn τ) ∗
            lease.srvInv srv E m ∗
            leaseTTLRowR srv γ.vs ∗
            srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
            □ srvAuthStoreOn srv E.authMode E.RD ∗ srvRootAuthAt srv E.authMode ∗
            srvStop.keep srv cfg E γrn γk) }} := by
  haveI := Hp.1
  intro cfg U γ id ctxs ρ E₀ N Φs γn dir γd m γl γa R HρRaft Hrule Hscum Hc0 Hch0 Hlog0 Hcbl Hmrb Hmto Hcb HNx0
    Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC HnmF Hrnc Hmtc Hdirs Hauthcfg Hlbc Hbco Hbcf Hbwb
  -- (2026-11-04, the lease-expiry plan's Part C) what the construction takes of the lease slot
  have Hslg : ∃ m' : lease.Mode, lease.runCfg (GF := GF) ρ.rd.kv.lm m' := ⟨m, lease.bootCfg_run Hlbc⟩
  replace Hbnd : threadBound GF ≤ 2 ^ 28 := Hbnd
  -- (srvloops2, 2026-11-21) `tickMu`'s pool of reader slots (the installer's)
  have HtickB : threadBound GF ≤ 2 ^ 29 := by omega
  letI : MemStorReg GF := ⟨γ.reg⟩
  wp_start
  imod machineClockLb_min with #Hmclk
  iNamed Hpre
  -- (#90, the promise ghost's S6 step 4, pg14) the spender's registration (`notes/lease-promise-ghost-s6.md` §1.3): in a
  -- revocable deployment the member's right becomes its spender row at floor `0` (`kvInv_spRegisterW`); 5c carries the
  -- row into the apply thread's `srvLessorEpoch`, unused until then
  imod (kvInv_spRegisterW (GF := GF) ρ.rd.raft ρ.rd.kv id ⊤ (fun _ _ => CoPset.mem_full)) $$ Hkvinv Hsp with Hspw
  -- (D19r (C)) the raft status's mutex, from the package's facts
  ihave #Hrs : rnRaftStatusOk (GF := GF) $$ []
  · ihave Hsi0 : (srvInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    iunfold srvInit at Hsi0
    icases Hsi0 with ⟨⟨-, -, -, -, -, -, -, #HRS⟩, -⟩
    iunfold rnRaftStatusOk
    iexact HRS
  -- (D19r (D)) `closec` closed, from `pkg/wait`'s facts
  ihave #Hwci : waitClosecInit (GF := GF) $$ []
  · iapply waitClosecInit_of_pkg
    iPkgInit
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hboot' := Hboot
  iunfold bootstrapContractFAt at Hboot'
  -- (d6 §13.12.3 step (i), 2026-12-06) the contract quantifies the link and row; the server's are trivial
  -- (d6 round (B) B2, part 1) at the server's link `srvLink γ ρ.lw`, half the fresh late slot as its boot part
  ispecialize Hboot' $$ %(srvLink γ ρ.lw) %(fun _ => iprop(True))
  iunfold srvLateFresh at Hlw
  ihave ⟨HlwB, HlwK⟩ := dghostVar_halves ρ.lw (none : Option SrvLate) $$ Hlw
  -- (keepfix (c)) the contract's `srvTermPos γ.cl`, from the server's raft names (`srvRaftLogInv`)
  ihave #Htp : srvTermPos (GF := GF) γ.cl $$ []
  · iapply (srvRaftLogInv_termPos hTermPos ⟨γ, [], W64 0⟩)
    rw [← HρRaft]; iexact Hsrl
  wp_apply Hboot' $$ [HR Hrauth Hwdf HlwB] as %b %err Hpost
  · rw [srvLink_B]
    iframe; iframe Hpkg Hcfgro Hzlg Hvoff
    isplitl []
    · ipureintro; exact ⟨Hbco, Hbcf, Hbwb, Hdisk.1⟩
    isplitl
    · iright; iexact Hfg
    iframe Htp
    first | (iintro %_; itrivial) | (isplitr; (· itrivial); iintro %_; itrivial)
  -- (2026-11-27) the frame `bootstrap`'s contract borrowed, back: into the continuation, for every return
  icases Hpost with ⟨HR, Hb⟩
  ihave HΦ := post_frame R _ _ $$ HR HΦ
  icases Hb with (%Herr | ⟨%Herr, Hb⟩)
  · -- `bootstrap` failed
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
    iframe Htok
    ipureintro; exact ⟨rfl, Herr⟩
  subst Herr
  iNamed Hb
  -- (prove-ps2-bootstage1, 2026-11-23, #34 stage 1) the cluster's contracts `bootOk` held as trusted
  -- rows until then, proved of its lock (`Hrc`, with the version slot) and its id (`Hcid`)
  ihave #Hpmem0 : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Hclok := clusterOk_of hRCV bc.cl' $$ []
  · iframe #
  ihave #Hcvm := clusterVersionMono_ex hRCV bc.cl' Hclnn $$ []
  · iframe #
  -- (premise fixes 5) the Key bucket's size bound, proved (until then `bootOk`'s `#Hsz`)
  ihave #Hsz := mvcc.keySized_at (GF := GF) d.P
  -- (2026-11-03, the WAL's API) the opened WAL's parts (its records, metadata and the purge's right
  -- are not used yet: R2b-1's stage 4)
  -- (P5, 2026-11-25: until then the WAL's durability allocated here, `wal.bootOk_start`) the opened
  -- WAL's fresh records, for the crash-aware durability `bootstrappedRaft.newRaftNode` allocates
  icases wal.bootOk_startK _ _ _ _ $$ Hwal with ⟨%hw, %Hhw, Hwrec, -, Hwalo, Hwmeta, Hwpurge, %HwDir, Hwct, %Hwgeo,
    Hwarea⟩
  -- (CS-6, 2026-12-02) the WAL area's keep (`srvWalKeep`): the open share's area facts with the crash token
  ihave Hwk := storage_walOpen_keep (GF := GF) hw 1 $$ [Hwalo Hwct]
  · iframe Hwalo Hwct
  icases Hwk with ⟨Hwalo, Hwk⟩
  icases Hwmeta with #Hwmeta
  -- `bootOk` names two rows `Hmeta`: the storage's hard state, and the backend's
  irename : (memStorMeta bv.storage' γs (HardStateM.mk (W64 0) (W64 0) (W64 0)) : IProp GF) =>
    Hmsmeta
  -- (2026-11-01, "bootOk's boot metadata") the fresh file's meta keys: `γA.m0 = (0, 0)`, no
  -- compaction recorded, the apply thread at `0`
  replace Hci : bk.ci' = ciIface cil ∧ γA.m0 = (W64 0, W64 0) := ⟨Hci, m0_of_metaEmpty HmEmpty Hm0.1⟩
  have HnoCmp : mvcc.noCmpData D := noCmpData_of_metaEmpty HmEmpty
  ihave Hthr := thr_fresh γA Hci.2 $$ Hthr
  iStructNamed Hbc
  wp_auto
  ihave #Hmpkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Hspkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v2stats $$ []
  · iPkgInit
  ihave #Htpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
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
    rw [Hraft.2.2.2.2.2.2.2.1] at hl5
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
  obtain ⟨Hrcfg, Hrhb, Hrlg, Hrid, Hrnodup, Hr0, Hrmem, Hrvs, Hrbok⟩ := Hraft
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
  imod (srvSendKey_alloc (GF := GF)) with ⟨%γk, Hk⟩
  ihave Hnboot' : iprop(nodeBoot γ.cl srvClusterN ps ctxs cv.ID' ∗ rnStartVac γ cv.ID' none) $$ [Hnboot]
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
  -- (d6 (3b) step 2) the received snapshot's hook at the trivial `sdK` (`NodeStartSpec`'s premise)
  ihave #Hsdr0 : □ (∀ j : w64, □ (∀ γd : GName, ⌜γ.snapLoc cv.ID' = some γd⌝ -∗ snapSaved γd j) -∗
      £ 1 -∗ |NC={⊤}=> □ iprop(True)) $$ []
  · iintro !> %j #- - Hnc !>
    iframe Hnc
    try (iintro !>; itrivial)
  -- (hNS H4) the solo start's WAL history (`rnBootWal` at `none`)
  ihave Hwrec : rnBootWal γ cv.ID' hw (fun _ => iprop(True)) none .fresh $$ [Hwrec]
  · simp only [rnBootWal]; iexact Hwrec
  wp_apply (hNS γ (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk)) bs.raft'
    bs.ss' bw.w' bc.cl' (config.snapDirOf cfg.DataDir') (DFrac.own 1) bv cv lok γs hw pv ps ctxs ρ.ids.issued
    (fun _ => iprop(True)) (fun _ => iprop(True)) none)
    $$ [Hbv Hc Hfresh Hmsmeta Hend Hpeers Hnboot' Hwrec]
    as %r ⟨%γrn, %rvr, %Hrnames, #Hsws, Hrd1, Hrd2, Hr, Hrtm, #HstepI, #Hsfresh, Happly, Hrunh, Hinst, Hbv, -, #Hminv, Hmsmeta, Hrsc, #Hdur, #Hbcw, Hwapp, Hown⟩
  · iframe Hbv Hc Hfresh Hmsmeta Hend Hpeers Hnboot' Hwrec
    iframe #
    -- the pure premises: `bootOk`'s `Hraft` (`rnStartCfg`, its peers' facts), the heartbeat
    -- (`raftNode.bootCfg`), the directory's bound, the WAL read and the receipt bound
    ipureintro
    exact ⟨⟨Hrcfg, by rw [Hrhb]; exact raftNode.bootCfg_heartbeat cfg Hrnc, Hrnodup, Hr0,
      Hrpslen, Hrvs, by rw [Hhw], by omega, HtrC, Hids0⟩, Hγsz⟩
  clear Hrcfg
  -- (hNS H4) the solo start's loop token, stop and crash tokens (`rnStartOwn` at `none`)
  iunfold rnStartOwn at Hown
  icases Hown with ⟨Hloop, Hwstop, Hwtk, Hnct⟩
  (try wp_auto)
  -- the configuration, field by field from here on
  iStructNamed cfg
  -- (prove-ps2-misc, 2026-11-21) the field and the URLs, read-only (`bootCfgRO`)
  ihave #HcU : cfg.ClientURLs' ↦*□ U.client $$ []
  · iunfold bootCfgRO at Hcfgro
    icases Hcfgro with ⟨-, #H, -⟩
    iexact H
  (try wp_auto)
  wp_apply (h13 cfg.ClientURLs' U.client (fun u hu => ((‹etcdURLsFit U.client›).2 u hu).1)) $$ [] as %cus ⟨%cuss, Hcus, %Hcuss⟩
  · iframe #
  -- (prove-ps2-srvgoroutines, 2026-11-24) the attributes' URLs, read-only for good (`srvAttrsRO`)
  ipersist Hcus
  (try wp_auto)
  -- the request ids' generator, the notifiers
  ihave #Hipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.idutil $$ []
  · iPkgInit
  ihave #Hnpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.notify $$ []
  · iPkgInit
  wp_apply (time.wp_Now _) $$ [$Hmclk] as %now -
  -- (D21e (A), stage M4) over the cluster's claims, at the member's prefix
  -- (R2c) at the member's key: the claims' facts the server's family at its store's index
  wp_apply (h14 ρ.ids _ now srvFloorFacts E₀.γs.slog (by rw [Hpfx]; congr 1; rw [← Hid]))
    $$ [Hids] as %gen #Hgen0
  · iframe Hidc Hidk Hpfxi; iframe Hids
  ihave #Hgen : idGen ρ.ids gen (srvFloorFact E₀) $$ []
  · rw [show srvFloorFact (GF := GF) E₀ = srvFloorFacts E₀.γs.slog from rfl]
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
  ihave Hsi : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  iunfold srvInit at Hsi
  icases Hsi with ⟨⟨-, -, -, -, -, ⟨%gvf, #Hgvf, %Hgvfl⟩, ⟨%gvi, #Hgvi, %Hgvil⟩, -⟩, -⟩
  (try wp_auto)
  wp_apply h16 $$ []
  · iframe Hgvf Hfg; ipureintro; exact Hfgp
  ihave #Hppkg : isPkgInitSome (PROP := IProp GF)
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
  ihave #Hpsch0 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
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
  -- `2 ^ 28` for the transport's pool (`raftPool`, a thread pool: `threadBound GF ≤ 2 ^ 28`), which
  -- the peers' receiving goroutines borrow from with their thread tokens
  icases replicate_takeN _ (2 ^ 28) _ (by omega) $$ Hlgrs with ⟨HlgPool, Hlgrs⟩
  imod raftPool_init (srvLgReader s) ⊤ (2 ^ 28) (by omega) $$ HlgPool with #HrPool
  icases replicate_take1 _ _ (by omega) $$ Hlgrs with ⟨Hlr1, Hlgrs⟩
  wp_apply h19 $$ [Hlr1] as ⟨-, Hlr1⟩
  · iframe lg; iframe Hlr1; iexact Hzlg
  (try wp_auto)
  ihave #Htmpkg : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Hmapkg : isPkgInit (PROP := IProp GF) pkg_id.math $$ []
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
  ihave #Hstpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  ihave #Hbkpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hscpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  ihave #Hlspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  -- (R6, 2026-11-07, the `lean` merge) the store's storage over mvcc's API (`BootStore.boot_storage`):
  -- the backend's current-backend variable `γbe` at the store's instance (the API's backend, in
  -- compaction mode: `{ d with cm := true }`, `d`'s names and parameters), half `bemu`'s, a quarter
  -- the apply thread's, a quarter the write budget's; the budget, whose stock backs the storage's
  -- write-back supply; the storage at the empty history; the client's rest
  imod (dghostVar_alloc (GF := GF) (bkKey ({ d with cm := true } : mvcc.KBReal))) with ⟨%γbe, Hγbe⟩
  -- (2026-12-05, `/version`'s item 1) the server's live flag `γlv`, at `false`: the apply thread's (`srvBeOwn`),
  -- which `Cleanup` flips once it closed the backend (`bemuP`'s closed case)
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γlv, Hlv⟩
  icases (dghostVar_fractional (GF := GF) γlv false).fractional (1 : Qp).half (1 : Qp).half |>.1 $$ [Hlv] with ⟨Hlv, HlvS⟩
  · rw [Qp.half_add_half]; iexact Hlv
  icases (dghostVar_split (GF := GF) γbe (bkKey ({ d with cm := true } : mvcc.KBReal))
      (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)) $$ [Hγbe] with ⟨Hγbm, Hγbe⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hγbe
  icases (dghostVar_split (GF := GF) γbe (bkKey ({ d with cm := true } : mvcc.KBReal))
      (DFrac.own (1 : Qp).half.half) (DFrac.own (1 : Qp).half.half)) $$ [Hγbe] with ⟨HγbA, HγbW⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hγbe
  have Hkey0 : ∀ k, backend.dget D mvcc.keyName k = none := fun k => by
    have h := mvcc.dget_of_keyView HbP HD k
    simpa using h
  -- (the backend-model predicate stage, part 2) the hook values' bit at the open, `true`: the boot
  -- data's meta keys are the protocol's (`Hm0`)
  icases backend.newPostK_hvV _ _ _ _ _ _ _ $$ Hnew with ⟨Hnew, #Hhv0⟩
  ihave #Hhv : backend.hvV d.γB true $$ [Hhv0]
  · iExactEq Hhv0; rw [backend.hvWInit_of_wf (KBReal_hvWfD_of_metaIs d Hm0.1 (svKeyOk_of_metaEmpty HmEmpty))]
  imod (boot_storage hfresh hopen hrest Hbnd N HrbN ({ d with cm := true } : mvcc.KBReal)
      (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P)) D E₀ γbe HbP HlP rfl Hkey0 HnoCmp)
    $$ [Hnew Hlate HγbW]
    with ⟨%γp, #HWBp, #HWA0, HWreg, #Hstock, HstoF, #HB, #HSC, Hhook, Hrbo, HbkP, HoB, HrdA, Hopen, HrtA,
      Hwb, HrtX, HnOk⟩
  · isplitl [Hnew]
    · iExactEq Hnew; rfl
    isplitl [Hlate]
    · iexact Hlate
    isplitr
    · imodintro; iExactEq Hsz; rfl
    iexact HγbW
  -- (the instance's names and parameters are `d`'s)
  ihave #HBS : backend.isBackendS d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P))
      (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) iprop(True) d.be $$ [HB]
  · iExactEq HB; rfl
  ihave #HB := backend.isBackendS_isBackend d.γB d.P _ _ _ _ d.be $$ HBS
  ihave #HSC : backend.isStopChans d.γB d.P (mvcc.api.mvccW d.gx)
      (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) d.be $$ [HSC]
  · iExactEq HSC; rfl
  ihave Hhook : backend.plHook d.γB func.nil $$ [Hhook]
  · iExactEq Hhook; rfl
  ihave Hrbo : backend.rbOwn d.γB (backend.rbData d.P D) $$ [Hrbo]
  · iExactEq Hrbo; rfl
  ihave HbkP : backend.bkRPool d.γB d.P d.be $$ [HbkP]
  · iExactEq HbkP; rfl
  icases bkRPool_rdPool _ _ _ $$ HbkP with ⟨HbkP, #Hrdp⟩
  ihave HoB : backend.bOpen d.γB backend.rdOpen $$ [HoB]
  · iExactEq HoB; rfl
  ihave HrdA : iprop(backend.rdAuth d.γB d.P d.be ∗ backend.rbClaimToks d.γB d.P (fun _ => True)) $$ [HrdA]
  · iExactEq HrdA; rfl
  ihave Hopen : backend.bOpen d.γB (1 : Qp).half $$ [Hopen]
  · iExactEq Hopen; rfl
  ihave Hwb : ownToks d.γB.wb 5 $$ [Hwb]
  · iExactEq Hwb; rfl
  rw [show (5 : Nat) = 1 + 4 from rfl]
  icases (ownToks_add 4 1 d.γB.wb).1 $$ Hwb with ⟨Hwl, Hwb⟩
  -- (prove-ps2-newlessor3) `NewLessor`'s second write-back token, from the write budget's stock
  ihave #HpoolA := HWBp $$ %({ E₀ with γbe := γbe } : apply.AEnv GF) []
  · ipureintro; rfl
  ihave #Hsup := wbSupply_of_stock ({ E₀ with γbe := γbe } : apply.AEnv GF) γp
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
  ihave HU0 := backend.rbUpdS_true (GF := GF) (fun _ => True) (backend.rbData d.P D)
    ((backend.rbData d.P D).insert go!"lease" (((backend.rbData d.P D).lookup go!"lease").getD ∅))
  wp_apply (h24 cfg.Logger' _ _ d (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) (1 : Qp).half
      (srvGrantGuard ρ.rd.kv.lg ρ.rd.kv.au) (fun _ => True) (backend.rbData d.P D) (decide (m = .mono))
      [] (fun _ => W64 0) [] γl
      (srvWl ρ.rd.kv) (srvWlp ρ.rd.kv) (srvWlg ρ.rd.kv) (srvWlt ρ.rd.kv) (srvWls ρ.rd.kv) (fun _ => iprop(True)) trivial HlP hrecs (by simp) (List.Perm.refl _) (by simp) (by simp) Hmtb)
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
    | exact congrArg (fun v => backend.rbOwnIn (GF := GF) d.γB (fun _ => True)
        ((backend.rbData d.P D).insert go!"lease" v)) hLe
    | exact (congrArg (fun v => backend.rbOwnIn (GF := GF) d.γB (fun _ => True)
        ((backend.rbData d.P D).insert go!"lease" v)) hLe).symm
  -- (the lease-grant stage, 2.13) the lessor's live set's ghost variable at `[]`: one half to the
  -- boot's `leasesLive`, the other to the apply thread's image (`srvRest`'s leased arm, 3b)
  imod (ghostVar_alloc (GF := GF) ([] : List w64)) with ⟨%γlt, Hlt⟩
  -- (the lease-expiry plan's E3 (c)) the lessor's history starts empty: its first snapshot
  ihave #Hlrdinv : lease.lessorRdInv (GF := GF) γl $$ []
  · ihave #Hli := Hlinv
    iunfold lease.lessorInv at Hli
    icases Hli with ⟨-, -, -, #H⟩
    iexact H
  imod (lease.lessorAt_empty γl ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hlrdinv $HlEv]
    with ⟨#Hl0, HlEv⟩
  ihave ⟨Hlt1, HltS⟩ := (ghostVar_split_half (GF := GF) γlt 1 ([] : List w64)).1 $$ Hlt
  (try wp_auto)
  -- `auth.NewTokenProvider`
  ihave #Hapkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  -- (auth-schema-fix S1 option A) the token provider's readiness cell, pending (its other half to
  -- `start`, `srvTpPend`, with the variable `srv` read-only once `NewServer` returns): the index
  -- waiter's closure reads `srv.applyWait`, which `start` sets
  -- (#50 F7 S2, P-A1) with auth on, the cell is the auth names' (`srvAuthNamesFresh γa`, the caller's)
  imod (srvTpInv_allocA (GF := GF) s srv_ptr true γa) $$ [Hγa] with ⟨%γy, %Hγy, Htpp, #Htpinv, Hγa⟩
  · iintro -; iexact Hγa
  wp_func_lits
  wp_apply (hTP _ _ _ _ γy γa) $$ [Hγa] as %tp %terr ⟨%Htp, Hkit⟩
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
    imod hSR _ _ _ _ _ $$ HstoF with Hst
    iunfold apply.bkRT at HrtA
    icases HrtA with ⟨-, HoA⟩
    imod srvWTPool_reclaim ({ E₀ with γbe := γbe } : apply.AEnv GF) γp _ _ $$ [Hlc1 HWreg HγbA]
      with HoW
    · iframe Hlc1 HWreg
      isplitr
      · iapply HWBp; ipureintro; rfl
      iexact HγbA
    ihave HoW : backend.bOpen (GF := GF) d.γB backend.rdOpen $$ [HoW]
    · iExactEq HoW; rfl
    have hS := backend.rdStockN_val
    ihave Hshares := rep_cons1 (backend.bOpen (GF := GF) d.γB backend.rdOpen) (backend.rdStockN - 2)
      $$ [Hst] HoA
    · iExactEq Hst; rw [mvcc.api.etcdStorage_rest]
    ihave Hshares := rep_cons1 _ _ $$ Hshares HoW
    ihave Hshares := rep_cast _ _ backend.rdStockN $$ Hshares []
    · ipureintro; omega
    ihave HoO1 : backend.bOpen (GF := GF) d.γB 1 $$ [Hopen HoPs Hshares]
    · iapply (backend.bOpen_one_pool d.γB).2
      iframe Hopen HoPs Hshares
    ipersist Hb
    ipersist Hsto
    ipersist Hbk
    wp_apply (hBSC b bs sto bk d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) (fun _ => iprop(True))
      d.be) $$ [HoO1]
    · iframe Hb Hsto Hbk HB HSC HoO1
      ipureintro; exact Hbe0
    iapply HΦ
    ileft
    iframe Htok
    ipureintro; exact ⟨rfl, by simp⟩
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
  ihave #Hmvpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
  · iPkgInit
  ihave #Hisl := lease.isLessor_of_lessorInv h49 h50 h51 h52 lp γl $$ [$Hlspkg $Hlinv]
  -- the lessor's reader slots: one for the store, one for the apply thread's lease owner (D14i)
  icases replicate_take1 _ _ (by omega) $$ Hlrd with ⟨Hlrd, Hlrds⟩
  icases replicate_take1 _ _ (by omega) $$ Hlrds with ⟨Hlrd2, Hlrds⟩
  -- (the lease-src plan) the rest in the lessor's reader pool, which the lease service's calls
  -- borrow from with their thread tokens (`threadBound GF ≤ 2 ^ 28`)
  imod lease.lessorRdPool_init γl ⊤ _ (by omega) $$ [$HlPA $Hlrds] with #HlPool
  have HstN := backend.rdStockN_val
  have hsv : mvcc.api.storageVal (mvcc.api.etcdStorage ({ d with cm := true } : mvcc.KBReal)) =
      srvBeIface d.be := mvcc.api.etcdStorage_val _
  haveI : ReceiptBoundLe GF (2 ^ 48) := ⟨by omega⟩
  -- (mvccfull's Freeze, 2026-11-10) `New.spec` on any image, here the fresh one (`mvccStart`, no
  -- unfinished compaction): the lessor's owner part (`Hlown`, no lease) lent and given back
  have hNew := fun c r0 => h26 cfg.Logger' (lease.lessorIface lp) c
    (mvcc.api.etcdStorage ({ d with cm := true } : mvcc.KBReal)) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P))
    γl r0 mvcc.api.mvccStart false [] (DFrac.own 1) func.nil iprop(True) iprop(True) iprop(True)
    iprop(True) iprop(True)
  simp only [hsv] at hNew
  wp_apply (hNew _ _) $$ [HstoF Hlrd Hro Hlown]
    as %ws ⟨%γm, %Hγl, #HisKV, Hst0, Hopn, HmB, Hrds, HrevL, Hrdat, Hlown, -, -⟩
  · iframe #; iframe HstoF Hlrd Hro Hlown
    isplitr
    · iapply zapLoggerOk_orNil; iexact Hzlg
    isplitr
    · ipureintro; exact ⟨Hcbl, .start, rfl⟩
    isplitr
    · ipureintro; intro it lid hl; rw [mvcc.api.pendItems_mvccStart] at hl; cases hl
    simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  first | rw [mvcc.api.pendItems_mvccStart] | rw [show mvcc.pendItems [[], []] [] = ∅ from mvcc.api.pendItems_mvccStart]
  clear hNew hsv
  -- (M6b-1, 2026-12-10) the store's `Rev` pool lent for good: the persistent `Rev` right, which the
  -- compactor's calls borrow (`srvCompactR`) in place of a reader token, at the thread bound `2 ^ 28`
  haveI : ThreadBoundLe GF mvcc.api.mvccRevN := ⟨Hbnd⟩
  haveI := hRevP γm
  imod (hRevOf γm) $$ HrevL with ⟨#HrevT, -⟩
  -- (B3, d6 §13.12.1 G1) the backend's lend token and its share invariant: half `mvcc.New`'s whole share in it, half
  -- `kvBk`'s (the invariant stays beside the backend, in `srvBeOwn`)
  imod (token_alloc (GF := GF)) with ⟨%γlk, Hlk⟩
  imod srvShare_alloc Hp γm ({ d with cm := true } : mvcc.KBReal) γlk _ $$ HmB with ⟨HmB, HrQS, #HshS⟩
  -- (R8) the store invariant at the boot (`bootStore_holds`): the store's state at `mvccStart`,
  -- the server's store names fresh, raft's committed log's empty floor
  ihave #Hrlb0 : srvRLogLb ρ.rd.raft [] $$ []
  · ihave #Hsrl' := Hsrl
    iunfold srvRaftLogInv at Hsrl'
    icases Hsrl' with ⟨-, -, #H, -⟩
    iexact H
  haveI : Persistent (srvApi.kvStoreInv (GF := GF) (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws) γm ρ.rd true E₀.γs) := by
    rw [srvApi.kvStoreInv_eq]; exact srvApi.kvStoreInvG_persistent Hp _ _ _ _ _
  haveI hCpP : ∀ c, Persistent (kvCpAt (GF := GF) ρ.rd c) := fun c => by
    infer_instance
  haveI hCpT : ∀ c, Timeless (kvCpAt (GF := GF) ρ.rd c) := fun c => by
    infer_instance
  haveI := srvApi.kvStoreInvG_persistent Hp (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws) γm (srvApi.kvNx ρ.rd)
      (kvCpAt ρ.rd) E₀.γs
  imod (srvApi.bootStore_holds Hp (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws) γm ρ.rd true E₀.γs
      ((show _ = ρ.rd.kv.log0 from rfl).trans Hlog0))
    $$ [$HisKV $Hst0 $Hkvs $Hrlb0] with ⟨#HkvS, Hw0, Hcr0⟩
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
  icases (backend.rbOwnIn_split_compl (GF := GF) d.γB authBkts _).1 $$ Hrbo with ⟨HrbA, Hrbo⟩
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
  icases (backend.rbClaimToks_split (GF := GF) d.γB d.P authBkts (· = go!"alarm")
    (fun n h1 h2 => by subst h2; exact (by simp [authBkts, auth.authBkts] : ¬ authBkts go!"alarm") h1)).1 $$ HtokAll with ⟨HtokA, HtokAl⟩
  icases authKitIn_take M d $$ [Hopen HrdA HtokA Hwk1 Hwk2] with ⟨HkIn, Hopen⟩
  · iframe Hopen Hwk1 Hwk2; iunfold authRdSlots
    iframe HrdA HtokA
  ihave HKt' := HKt $$ %cfg.Logger' %ab %abl %d %(mvcc.api.mvccW d.gx)
    %(batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) %(srvOpenQ M) %((backend.rbData d.P D).insert go!"lease" ∅)
    %_ %(fun _ => iprop(True)) %([auth.bootState, auth.bump auth.bootState] : List auth.AuthState)
    %(auth.bump auth.bootState)
  ihave #HkWin := authKitWin_true (GF := GF)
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
  ihave Hrbo := authKitOut_join M d _ $$ [Hrbo HkOut]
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
          else ρ.rd.kv.cret = 0⌝ ∗ ∃ (T : IProp GF) (γf : GName),
        v3compactor.compactorOk cpv T (v3compactor.runPre
          ⟨srvRevLb ({ E₀ with kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, Nx := srvApi.kvNx ρ.rd, RD := RD } : apply.AEnv GF), interface.mkOk (go.GoType.PointerType
              go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws,
            interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s,
            srvCompactR s ({ E₀ with kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, Nx := srvApi.kvNx ρ.rd, RD := RD } : apply.AEnv GF)⟩
          (v3compactor.modePermit cfg.AutoCompactionMode' (srvRevLb ({ E₀ with kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, Nx := srvApi.kvNx ρ.rd, RD := RD } : apply.AEnv GF))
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
    ihave #Hcppkg : isPkgInit (PROP := IProp GF)
        pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3compactor $$ []
    · iPkgInit
    have hNew := h31 cfg.Logger' cfg.AutoCompactionMode' cfg.AutoCompactionRetention'
        ⟨srvRevLb ({ E₀ with kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, Nx := srvApi.kvNx ρ.rd, RD := RD } : apply.AEnv GF), interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws,
          interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s,
          srvCompactR s ({ E₀ with kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, Nx := srvApi.kvNx ρ.rd, RD := RD } : apply.AEnv GF)⟩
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
  rw [show (2 : Nat) = 1 + 1 from rfl]
  icases (ownToks_add 1 1 d.γB.wb).1 $$ Hwb with ⟨Hwb, Hwal⟩
  ihave Hrbo := backend.rbOwnIn_part (GF := GF) _ _ _ $$ Hrbo
  wp_apply (h32 s cfg.Logger' d (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) (srvOpenQ M) _
      (DFrac.own 1) (kitSet M) (((((backend.rbData d.P D).insert go!"lease" ∅).insert go!"auth" authBoot).insert
        go!"authUsers" ∅).insert go!"authRoles" ∅)
      [] (kitSet_of M _ (by simp [authBkts, auth.authBkts])) HalB CorruptionCheck.noSpaceOnly_nil)
    $$ [Hopen Hwal Hwal2 HtokAl alarmStore be Hrbo HbkP Htok]
    as %aerr ⟨%Haerr, Hopen, HbkP, Htok, Hrbo, HtokAl, be, %alst, %Halnn, alarmStore, #HalS, HalOn, #HalA⟩
  · iframe #
    unfold backend.wbTok
    rw [← Hbe0]
    -- (2026-11-02, the backend-auth-split stage) at every bucket (P5: the mode's, `kitSet`), with
    -- the backend's reader pool and the constructing thread's token, given back; (alarm-noax) the
    -- second write-back token and the alarm bucket's claim tokens, given back
    iframe Hopen Hwal alarmStore be Hrbo HbkP Htok HtokAl
    isplitl [Hwal2]
    · iExactEq Hwal2; rfl
    ipureintro
    rw [GMap.lookup_insert_ne _ _ (by decide), GMap.lookup_insert_ne _ _ (by decide),
      GMap.lookup_insert_ne _ _ (by decide), GMap.lookup_insert_ne _ _ (by decide)]
    exact ⟨hDl go!"alarm" (by decide), List.nodup_nil⟩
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
  have Hb30 : threadBound GF ≤ 2 ^ 30 - 1 := by omega
  ihave #Hlok : lessorOk ρ.rd.kv ρ.rd.kv.lg ρ.rd.kv.au (lease.lessorIface lp) $$ []
  · iapply lessorOk_of_lessorInv h57 h58 h59 Hb30 Hrb lp γl ρ.rd.kv ρ.rd.kv.lg ρ.rd.kv.au
    iframe Hlexp Hlcfg Hlinv Hlspkg HlPool
  -- (lease timing S5 stage B, 2026-12-06) the claim fields' invariant (`srvLeaseClaimInv`): no claim
  -- applied, the lessor not promoted by one; `LeasePromoteExtension` read-only (`bootCfgOk`'s)
  -- (the claim tie's ghost, ledger 2026-12-07) the claim ghost `γcl` at `0`: half in the invariant, half the
  -- apply thread's (`loadLeaseClaim`'s, then `srvRest`'s)
  imod (dghostVar_alloc (GF := GF) (W64 0)) with ⟨%γcl, Hcl⟩
  icases (dghostVar_split (GF := GF) γcl (W64 0) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)) $$ [Hcl]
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
  ihave #Hlci : srvLeaseClaimInv (GF := GF) s γcl ρ.rd.kv $$ []
  · iunfold srvLeaseClaimInv
    iframe Hlcinv Hlpm
    iexists _
    iframe LeasePromoteExtensionS
    -- (pg52, ledger 2026-12-11 pg51 (2)) the extension is the cluster's `D` (`lease.minTTLCfg_D`)
    ipureintro; exact ⟨Hbco.2.2.2.2.2.2.2, lease.minTTLCfg_D cfg Hmtc⟩
  -- `srv.loadLeaseClaim(srv.be)` (the fork's): its read through the backend's shared read transaction
  -- (`bk_metaReadTxAnyX`), on the meta reader's token (`HrtX`, lent and given back)
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  -- (claim tie step 4, G1(a) part 2) the client's half of the backend's open-value keys' flag at `0`, with the
  -- open's record (the constructor's, `boot_storage`'s): lent to the loader's reader with its token
  ihave HnOk : backend.okCl (GF := GF) d.γB d.P D $$ [HnOk]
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
    wp_apply (h61 d.γB d.P _ _ (fun _ => iprop(True)) d.be) $$ [$HB] as %rt #Hrtf
    iapply HΦ'
    iapply (bk_claimReadTxV h69 h70 h71 h46 h47 h48 d (by first | exact Hci0 | exact HhP) _ _ d.be rt D)
    iframe Hbkpkg Hschpkg HB Hrtf HokP
  ihave HclA : dghostVar (GF := GF) γcl (DFrac.own (1 : Qp).half) (srvClaimM ρ.rd []) $$ [HclA]
  · iexact HclA
  ihave HrtX : apply.bkRT (GF := GF) ({ d with cm := true } : mvcc.KBReal) $$ [HrtX]
  · iunfold apply.bkRT; iunfold mvcc.bkRTx at HrtX; iExactEq HrtX; rfl
  (try wp_auto)
  -- (2026-11-01, J8a-5) the store at the start's alarm set: `Get` answers of it under the user's half
  ihave #Hv3apkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm $$ []
  · iPkgInit
  ihave #Hget := alarmGetIs_st hAG alst d.be [] $$ [$Hv3apkg $HalS]
  ihave #HquotaBe := apply.quotaBackend_of_isBackend _ _ _ _ _ $$ HB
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
  ihave #HsCI : isServerCI s γA cil γ.cl TRow.triv (srvLink γ ρ.lw) $$ []
  · iunfold isServerCI
    rw [← Hci.1]
    iframe consistIndex Hcons HisCI HbtEnd
  wp_apply (h34 s γA cil γ.cl (metaTMR γ.cl γA.ph d.γB d.P) γ ρ.lw) as %hook ⟨%Hhknn, #Hhks⟩
  · iframe HsCI
  (try wp_auto)
  wp_apply (h35 d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) (fun _ => iprop(True)) d.be (srvOpenQ M) func.nil hook)
    $$ [Hopen Hhook Hwb] as ⟨Hopen, Hhook⟩
  · iframe HB
    unfold backend.wbTok
    iframe Hopen Hhook Hwb
  imod (backend.plHook_persist (GF := GF) d.γB hook) $$ Hhook with #Hhook
  -- the backend and its hook at the store's instance (`boot_storage`'s `{ d with cm := true }`,
  -- `d`'s names and parameters; R8: the store over mvcc's API, always compacting)
  ihave #HBs : backend.isBackend ({ d with cm := true } : mvcc.KBReal).γB
      ({ d with cm := true } : mvcc.KBReal).P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P))
      ({ d with cm := true } : mvcc.KBReal).be $$ []
  · iExactEq HB; rfl
  ihave #Hhooks : backend.plHookRO ({ d with cm := true } : mvcc.KBReal).γB hook $$ []
  · iExactEq Hhook; rfl
  (try wp_auto)
  -- the transport
  ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hmbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Hrhpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp $$ []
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
    rw [srvClusterOk_congr γrn.srv ρ.rd.raft (by simp [RNNames.srv, Hrn1, HρRaft])]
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
  ihave #Hhnw : □ (∀ l : List LogEntry, walCommitLb γrn.wal l -∗ ⌜l ≠ []⌝ -∗ (True : IProp GF)) $$ []
  · iintro !> %l - -; itrivial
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
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%γt, Hγt, -⟩
  -- (restart S6a, M1) its ghost map named by the directory's right (`bootOk`'s `Hsdo`)
  -- (D6-T6) and the (open: F1 option 2) handle; the crash token's invariant (`snapDirKeep`) is the crash frame's,
  -- which this generation-0 proof does not thread yet (T7)
  -- (row 6b-2, 2026-12-19) the carve: the invariant holds the claim without the defragmentation names, which the stop
  -- slot keeps (`srvStop.imagePart`) for a graceful restart to lend `bootstrap`
  imod (snap.snapDirOwn_carve (config.snapDirOf cfg.DataDir') ⊤ (fun _ _ => CoPset.mem_full)) $$ Hsdo
    with ⟨Hsdo, HdfT⟩
  imod (snapDir_init (config.snapDirOf cfg.DataDir') γd γn.N.img (snapRmM γt) ⊤) $$ Hsdo Hsfree Hsdir
    with ⟨Hsdk, #Hsdir, Hall⟩
  -- (2026-12-28) the member's snapshot directory, by raft's names for the wrapper
  have HslN : γrn.node.snapLoc γrn.id = some γd := by
    have h : γrn.id = id := by first | rw [Hrn5, Hrid] | rw [Hrn5, Hrid, Hid]
    rw [h, Hrn1]; first | exact Hsloc | (rw [Hid]; exact Hsloc) | (rw [← Hid]; exact Hsloc)
  -- the open directory's shares: the stop slot's (with the defragmentation names), the apply thread's (`Release`'s),
  -- the transport's (its snapshot receives'), all back at a stop (`srvSnapSlot_join`)
  icases (srvSnapSlot_split γrn.node γrn.id (config.snapDirOf cfg.DataDir') γd HslN) $$ [HdfT Hall]
    with ⟨HdfT, HshA, HshT⟩
  · iframe HdfT Hall
  ihave Hwth : rnWalTokA γrn (srvRAddr s) (1 : Qp).half $$ [Hwth Hwapp Hrd2 HshA]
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
    -- (d6 (3b) step 2) the own snapshot's hook, at the trivial evidence and hook
    isplitr
    · iintro !> %j -; rw [Hrnsd]; dsimp only; itrivial
    isplitr; · ipureintro; exact Hrnsdo
    iintro !> %j -
    itrivial
  -- (CS-6, 2026-12-02) the partial keep row (`srvKeepRowP`): the snapshot directory's crash token, raft's
  -- durability with its crash tokens and the stop's, the WAL area's
  have hidK : γrn.id = id := by first | rw [Hrn5, Hrid] | rw [Hrn5, Hrid, Hid]
  ihave Hkeep : srvKeepRowP γ id cfg.DataDir' cfg.DedicatedWALDir' γrn $$ [Hsdk Hwk Hwtk Hnct Hwstop]
  · unfold srvKeepRowP srvSnapKeepB srvDurKeep
    isplitl [Hsdk]
    · iexists γd, γt
      isplitr
      · ipureintro; exact Hsloc
      iExactEq Hsdk
      rw [Hγn.1]; rfl
    iexists γrn.walK, γrn.wal.h, cid
    iunfold walMetaIs at Hwmeta
    icases Hwmeta with %Hmd
    isplitr
    · ipureintro; exact ⟨Hrn1, hidK, rfl, rfl, by rw [Hrnν]; exact HwDir, by rw [Hrnν]; exact Hmd⟩
    rw [← Hrn1, ← hidK]
    iframe Hdur Hwtk Hnct Hwstop
    rw [Hrnν]; iexact Hwk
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
  wp_apply (h38 γn t _ (srvLgReader s) γd (snapRmM γt) (config.snapDirOf cfg.DataDir') U.peer (ps.filter (· ≠ id))
      (1 : Qp).half.half.half)
    $$ [«$r0» Hlsf HshT] as %terr Htres
  · iframe «$r0»
    simp only
    rw [Hid]
    iframe Hnro Hss Hsdir HpU Hnet Hlsi Hlsf HrPool Hzlg HssI HshT
    ipureintro; refine ⟨Hssnn, Hlsnn, ?_, ?_, Hdid, HLnd, Hturls, Hbco.2.2.2.2.2.1⟩ <;> first | rfl | trivial
  icases Htres with (%Hterr | ⟨%Hterr, %c, %Hc, Htlive, Htoks, #HtrNet, #Htrr, -⟩)
  · -- the transport could not start: the error returned, the store and `b` closed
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
    imod srvWTPool_reclaim ({ E₀ with γbe := γbe } : apply.AEnv GF) γp _ _ $$ [Hlc1 HWreg HγbA]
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
    ihave Hcen := stop_census_open hCR γm ({ d with cm := true } : mvcc.KBReal) (1 : Qp).half
      (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) $$ [HoA HoW Hhalf HoPs]
    · iframe HoA Hhalf HoPs
      iExactEq HoW; rfl
    imod Hcen $$ [Hcld Hrds HmB] with ⟨HoO1, -⟩
    · iframe Hcld Hrds HmB
    ipersist Hb
    ipersist Hsto
    ipersist Hbk
    wp_apply (hBSC b bs sto bk d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) (fun _ => iprop(True))
      d.be) $$ [HoO1]
    · iframe Hb Hsto Hbk HB HSC HoO1
      ipureintro; exact Hbe0
    iapply HΦ
    ileft
    iframe Htok
    ipureintro; exact ⟨rfl, by simp⟩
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
  rw [named_blank_clear (iprop(True) : IProp GF)]
  iNamed
  wp_for IH
  wp_if_destruct
  -- (the merge with lean, 2026-12-08) the loop's test can come out as `#(decide P) = #true`: normalized
  all_goals (try (replace Hif : sint.Z n < sint.Z bc.remotes'.len := by simpa using Hif))
  all_goals (try (replace Hif : ¬ sint.Z n < sint.Z bc.remotes'.len := by simpa using Hif))
  all_goals (try simp only [if_decide_bool_eq_false, if_decide_bool_eq_true, Hif, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte, ite_true, ite_false])
  all_goals (try wp_auto)
  · -- (the partition plan's S1, 2026-10-20) no remotes (`bootOk`'s `Hrms0`: a new cluster's
    -- bootstrap), so the loop's body is dead: `AddRemote` is never called, and the transport's
    -- list of remotes stays `[]` (`transportRemotes t []`, for `srvNetMember`)
    exfalso
    have Hlen : rms.length = 0 := by rw [Hrms0]; rfl
    unfold sint.nat at Hrmsl
    word
  -- `for _, m := range b.cluster.cl.Members() { … tr.AddPeer(…) }`: (D21 M2) the members'
  -- records, each naming its member's own URLs (`bootOk`'s `Hmembers`, the directory `dir`)
  -- (2026-12-11) of the apply thread's members (`Hmem`), the boot members, the directory's (`Hmembers`)
  ihave %HmdB : iprop(⌜membersDirOk (memBoot γ.boot) ps dir⌝ : IProp GF) $$ []
  · iexact Hmembers
  ihave #Hmbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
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
          (Φ := fun _ (p : Loc × w64) => memberDirIs (GF := GF) dir p.1 p.2) Hpx)
        $$ Hmso with ⟨Hmo, Hmso⟩
      iunfold memberDirIs at Hmo
      icases Hmo with ⟨%Hmnn, %mpu, %mcu, %mil, %mnm, %mpus, %mcus, Hmid, Hmpu, Hmil, Hmnm, Hmcu, Hmpus, Hmcus, %Hmok⟩
      (try wp_auto)
      wp_if_destruct
      · ihave Hmso : iprop([∗list] p ∈ mps, memberDirIs (GF := GF) dir p.1 p.2)
            $$ [Hmso Hmid Hmpu Hmil Hmnm Hmcu Hmpus Hmcus]
        · ihave Hmso := Hmso $$ %(fun (_ : Nat) (p : Loc × w64) => memberDirIs (GF := GF) dir p.1 p.2)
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
        ihave Hmso : iprop([∗list] p ∈ mps, memberDirIs (GF := GF) dir p.1 p.2)
            $$ [Hmso Hmid Hmpu Hmil Hmnm Hmcu Hmpus Hmcus]
        · ihave Hmso := Hmso $$ %(fun (_ : Nat) (p : Loc × w64) => memberDirIs (GF := GF) dir p.1 p.2)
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
      sync.atomic.ownUint64 (GF := GF) u (DFrac.own 1) (W64 0) := by
    intro u; rw [sync.atomic.ownUint64_unseal]; unfold sync.atomic.ownUint64Def; exact .rfl
  have hHalves : ∀ (γg : GName) (n : Nat), ghostVar (GF := GF) γg 1 n ⊢
      ghostVar γg (1 : Qp).half n ∗ ghostVar γg (1 : Qp).half n := by
    intro γg n
    have h := ghostVar_split (GF := GF) γg n (1 : Qp).half (1 : Qp).half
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
  ihave HServe : ([∗list] _x ∈ List.replicate http.httpProcSlots (), srvServeRes γn ⟨t, c⟩)
      $$ [HlgServe HtokServe]
  · unfold srvServeRes
    simp only
    rw [HcR]
    iapply replicate_sep $$ [HlgServe HtokServe]
    iframe
  -- the read names
  iunfold srvReadNamesFreshNK at Hrd
  icases Hrd with ⟨Hcursor, Hap, Hcm, Hnot, Hlogs, Hpend, Hkhi⟩
  icases hHalves _ _ $$ Hkhi with ⟨Hkhi1, Hkhi2⟩
  ihave #Hrlb := Hrlb0
  -- (R8) the writer's facts at the boot (`srvApi.writer_facts`): a floor of the store's log
  ihave #HkvSG : srvApi.kvStoreInvG (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws) γm (srvApi.kvNx ρ.rd)
      (kvCpAt ρ.rd) E₀.γs $$ []
  · iExactEq HkvS; rw [srvApi.kvStoreInv_eq]; rfl
  iunfold srvApi.crOwn at Hcr0
  imod srvApi.compactFloor_of_share Hp _ γm (srvApi.kvNx ρ.rd) (kvCpAt ρ.rd) E₀.γs
    (1 : Qp).half.half (-1) $$ HkvSG Hcr0 with ⟨Hcr0, #Hfloor0⟩
  imod srvApi.writer_facts (srvApi.kvNx ρ.rd) (kvCpAt ρ.rd) Hp Hr _ γm E₀.γs [[], []] (-1)
    $$ HkvSG Hw0 with ⟨Hw0, #Hlb0, #Hnx0, -, -⟩
  -- (auth-lease S4 item 7b F4) the lessor-window tie (`srvApi.tie_alloc`): the apply thread's half of the store's
  -- state split, a quarter to its `kvOwn` (`stq := ¼`), a quarter to the tie; the first window at the boot log (no
  -- item); with no lease granted (`lg = false`) the window freed at once (`tie_free`: the free marker's fact holds)
  ihave ⟨Hw0, Hst4⟩ : srvApi.wStQ E₀.γs (1 : Qp).half.half [[], []] (-1) ∗
      ghostVar E₀.γs.st (1 : Qp).half.half (([[], []] : mvcc.Log), (none : Option (List mvcc.Change))) $$ [Hw0]
  · icases Hw0 with ⟨Hs, Hc⟩
    ihave ⟨Hs1, Hs2⟩ := (ghostVar_split_half E₀.γs.st (1 : Qp).half _).1 $$ Hs
    isplitl [Hs1 Hc]
    · isplitl [Hs1]
      · iexact Hs1
      iexact Hc
    iexact Hs2
  -- (d6 round (B) B2, part 1) the apply thread's quarter split again: an eighth to its `kvOwn` (`stq := ⅛`), an eighth to
  -- the server's link, published here at the boot's empty prefix (`srvLink_publish_at`)
  ihave ⟨Hw0, Hst8⟩ : srvApi.wStQ E₀.γs (1 : Qp).half.half.half [[], []] (-1) ∗
      ghostVar E₀.γs.st (1 : Qp).half.half.half (([[], []] : mvcc.Log), (none : Option (List mvcc.Change))) $$ [Hw0]
  · icases Hw0 with ⟨Hs, Hc⟩
    ihave ⟨Hs1, Hs2⟩ := (ghostVar_split_half E₀.γs.st (1 : Qp).half.half _).1 $$ Hs
    isplitl [Hs1 Hc]
    · isplitl [Hs1]
      · iexact Hs1
      iexact Hc
    iexact Hs2
  -- (2026-12-14, #92 7705547907) the backend's claim-key half split: `⅜` to the apply thread (`claimHalf`), `⅛` to
  -- the link's claim slot, at the empty prefix's claim
  ihave ⟨Hck, HckSl⟩ := apply.ckHalf_split γA.ph.ck _ $$ Hck
  imod (srvLink_publish_at γA TRow.triv γ ρ.lw ⟨E₀.γs, ρ.rd.kv, [], W64 0, ρ.lw, ρ.lw, ρ.lw, ρ.lw⟩
      ⟨W64 0, W64 0, W64 0, false⟩ [] none (by simp) [] (by simp)) $$ [HlwK Hthr Hst8 HckSl]
      with ⟨%nmP, #HpubP, %HnmP, HlhP, HubP, Hthr⟩
  · iframe Hcons HbtEnd HlwK Hthr
    isplitl [Hst8]
    · rw [kvModel_nil, Hlog0]; iexact Hst8
    isplitr
    · rw [show lateRN γ ⟨E₀.γs, ρ.rd.kv, [], W64 0, ρ.lw, ρ.lw, ρ.lw, ρ.lw⟩ = ρ.rd.raft by rw [HρRaft]]
      iexact Hrlb
    isplitr
    · unfold idRows
      imodintro
      iintro %j %hj
      exfalso; simp only at hj; word
    isplitr
    · rw [show lateRN γ ⟨E₀.γs, ρ.rd.kv, [], W64 0, ρ.lw, ρ.lw, ρ.lw, ρ.lw⟩ = ρ.rd.raft by rw [HρRaft]]
      iexact Hrlb
    iExactEq HckSl
    simp [srvClaimM, kvClaim, claimAfter]
  have h0T : (∅ : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) =
      srvApi.itemsOfLog ([[], []] : mvcc.Log) := GMap.ext fun _ => rfl
  ihave Hlown := (lease.leaseOwn_eq h0T) $$ Hlown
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
  imod (leaseTags.new_gate (GF := GF) []) with ⟨%δjournal,Hpermit,Hgate⟩
  imod srvTag_raw_boot ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) ρ.rd [] δjournal γl []
    (srvApi.itemsOfLog ([[], []] : mvcc.Log)) wb Hγl rfl rfl rfl
    (by rw [HρRaft]; intro _; rfl)
    $$ [$Hpermit $Hgate $Hlown $Hlrvk $Hlrdinv $Hrlb] with
      ⟨Hlown, Hlrvk, Hdom, Htag, #Hjournal⟩
  have hγs : envAgree (GF := GF)
      ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) E₀ :=
    -- (R8) the stand-in's witness the server's (`specG`'s premise `E₀.Nx = kvNxM ρ.rd`)
    ⟨rfl, HNx0.symm, rfl⟩
  -- (#90 S7b, pg34) T3′'s floor's `¼` of `γcl`, split off the apply thread's half (`loadLeaseClaim`'s), for the
  -- applied index's invariant (`appliedFloor`)
  icases (dghostVar_quarters _ _).2 $$ HclA with ⟨HclA, HclF⟩
  -- the indices
  imod (srvIndices_allocM true s
      ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) ρ.rd ⊤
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
  ihave HcapM2 : iprop(authCapM M astl ∗ ∃ R : IProp GF, auth.authInv astl R (.on γa)) $$ [HcapM]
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
  imod authHistTie_alloc ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) ρ.rd astl ⊤ $$ HcapM Hrlb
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
  ihave #Hsyncpkg : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  imod sync.init_RWMutex (leadTimeP s) (E := ⊤) (srvLeadTimeMuAddr s) $$ [leadElectedTime] leadTimeMu
    with Hltslots
  · inext; iunfold leadTimeP; iexists _; iexact leadElectedTime
  icases sync.ownRWMutex_slots_guard _ _ $$ Hltslots with ⟨Hltslots, #Hltg⟩
  -- (M2) one for the compactor's calls (`srvCompactR`)
  icases replicate_take1 _ _ (by omega) $$ Hltslots with ⟨HltC, HltRest⟩
  -- (D22 receiver epochs, S7b) half of `s.be` the apply thread's (`srvBeOwn`); until then (D19i
  -- part 2) kept out of `bemu` for good, the storage version monitor's
  icases (typedPointsto_dfractional (GF := GF) (srvBeAddr s) (srvBeIface d.be)).dfractional
      (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) |>.1 $$ [be] with ⟨be, beA⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact be
  -- (#92 row 6b-1) `bemu`'s half of `γbe`: a quarter `bemuP`'s, a quarter the defragmentation cell's (closed)
  icases (dghostVar_split (GF := GF) γbe (bkKey ({ d with cm := true } : mvcc.KBReal))
      (DFrac.own (1 : Qp).half.half) (DFrac.own (1 : Qp).half.half)) $$ [Hγbm] with ⟨Hγbm, HγbD⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hγbm
  imod srvDfOff_alloc γbe ({ d with cm := true } : mvcc.KBReal) ⊤ $$ HγbD with #HdfIn
  imod sync.init_RWMutex (bemuP s γbe γlv) (E := ⊤) (srvBemuAddr s) $$ [be Hγbm HoB] bemu with Hbmslots
  · inext; iunfold bemuP; iexists ({ d with cm := true } : mvcc.KBReal)
    iframe be Hγbm
    isplitr [HoB]
    · iunfold srvBeRO
      iexists d.gx, batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), (fun _ => iprop(True))
      isplitr
      · iexact HBs
      isplitr
      · iexact Hhv
      isplitr
      · iExactEq Hrdp; rfl
      isplitr
      · iExactEq HnoC; rfl
      isplitr
      · ipureintro; exact ⟨HmB, HmrB⟩
      ipureintro; exact Hci0
    -- (2026-12-05, `/version`'s item 1) `bemu`'s open share, the pool's freed one (`boot_storage`'s)
    ileft; iExactEq HoB; rw [bemuP_QpMul_one]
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
  ihave #Henv : rnEnvOk (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk)) γrn $$ []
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
        (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk)).S
        (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk)).ST
        (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk)).SB $$ []
    · rw [show (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk)).S = srvTrKey γn γk
        from rfl,
        show (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk)).ST = srvTrStopK γk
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
    rw [Hrn8, show γrn.node.reg = MemStorReg.memStorRegName (GF := GF) by rw [Hrn1]; rfl]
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
  ihave #Hapl := snap_isApplyLessor (U := membership.memUrls (memBoot γ.boot)) h49 h50 h51 h52 h53 h54 h55 h56 h95 M alst astl lp bc.cl'
      ({ d with cm := true } : mvcc.KBReal) γm (mvcc.api.mvccW d.gx)
      (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) hook Hhknn HlP
    $$ [$Hpkg $Hlbe $Hlcfg $Hlmt $HlinvM $HBs $Hhooks]
  ihave #Hapl := isApplyLessor_noRW _ _ _ _ _ _ _ _ $$ Hapl
  ihave #Hast0 := snap_isAuthStoreNoRW M astl RD ({ d with cm := true } : mvcc.KBReal)
      (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) hook Hhknn $$ [$HisAuth $HBs $Hhooks]
  ihave #Hast : apply.isAuthStore ast (fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) hook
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
  ihave Hinfl0 : sync.atomic.ownInt64 (GF := GF) (srvInflightAddr s) (DFrac.own 1) (W64 0)
    $$ [inflightSnapshots]
  · rw [sync.atomic.ownInt64_unseal]
    unfold sync.atomic.ownInt64Def
    rw [show ({ «_#0'» := zero_val _, «_#1'» := zero_val _, v' := W64 0 } : sync.atomic.Int64) =
      zero_val _ from rfl]
    iexact inflightSnapshots
  imod inv_alloc srvInflightN ⊤
    iprop(∃ n : w64, sync.atomic.ownInt64 (GF := GF) (srvInflightAddr s) (DFrac.own 1) n)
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
  ihave HsnapB : srvSnapBoot s cil
      ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF)
      ρ.rd γA $$ [Hγt Hopen Hpath]
  · iunfold srvSnapBoot
    iexists γt
    iframe Hγt
    isplitr [Hopen Hpath]
    · icases Hbh with ⟨%lgh, #Hbh'⟩
      ihave #Hfix' := Hfix
      iunfold rnFixed at Hfix'
      iNamed Hfix'
      iunfold srvSnapRO
      imodintro
      iexists cfg, bs.ss', bk.beHooks', lgh, stp, γd, bc.nodeID', alst, astl, lp, bc.cl', ps, dir, ({ d with cm := true } : mvcc.KBReal)
      simp only
      ihave #HszS := keySized_withCm d true $$ Hsz
      rw [← Hstp, ← Hastl, Hfgi]
      -- (premise-fixes-6) the cluster's logger (`bootOk`'s `Hclg`), framed first: `Hzlg` would
      -- instantiate its existential
      iframe Hclg
      iframe LoggerS Hzlg DataDirS ServerFeatureGateS Hfg Hvoff QuotaBackendBytesS WarningApplyDurationS
      iframe snapshotter Hss beHooks Hbh' storageC memberID alarmStore authStore lessor cluster
      iframe HalS HalA HisAuth HauR HauSK Hlbe Hlcfg Hlmt Hrc Hisc HszS
      isplitr
      · ipureintro
        refine ⟨trivial, Hdisk.1, Hmmap, ?_, Hdirps.1, Hdisk.2, HbP,
          Hci0, HhP, HPwf, HPlim, HlP, ⟨HalB, HauB, HauUB, HauRB⟩, ⟨HmB, HmrB, HcB⟩,
          by rw [HρRaft]; exact ⟨false, rfl, fun _ => rfl⟩, by omega,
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
      · -- (the lease-expiry plan's X2) the lessor's mode at the lease mode `m`
        isplitr
        · first | itrivial | (ipureintro; rfl)
        · rw [Hγl, show (decide (ρ.rd.kv.lm = .mono)) = decide (m = .mono) by
            rw [lease.bootCfg_lm Hlbc]]
          iframe Hlmode Hlgd
      isplitr
      · iframe kv HisKV
      -- (J8a-3) the configuration's rebuild
      iframe HcfgRb
      isplitr
      · iintro !> _
        iunfold srvRevokeReg
        ileft; ipureintro; rfl
      -- (wal-link L3) the storage over the snapshotter, the WAL contract's (`NodeStart`'s)
      iexists γrn.wal.h
      rw [← Hrnss]
      iexact Hsws
    -- (D22 J1b) the backend's stop channels and the constructors' half of its open token, the
    -- alarm store's field; (2026-11-01) the KV's closer, the backend file's directory entry
    iunfold srvSnapRes
    iexists ({ d with cm := true } : mvcc.KBReal), alst, cfg.DataDir'
    ihave #HSCE : srvStopChans γ.cl γA ({ d with cm := true } : mvcc.KBReal) $$ []
    · iunfold srvStopChans
      isplitr
      · iExactEq HBS; rfl
      iExactEq HSC; rfl
    iframe Hopen alarmStore DataDirS Hpath
    isplitr
    · ipureintro; rfl
    isplitr
    · rw [HρRaft]; iexact HSCE
    -- (R2b-3d) the backend's file at the backend path (`bootOk`'s)
    iframe HdfIn; iexact Hbfile
  -- (S7b) the request path's `bemu` reader slots, at some current backend's ghost variable
  ihave Hbmr2 : srvBemuReader (GF := GF) s $$ [Hbmr2]
  · iunfold srvBemuReader; iexists γbe, γlv; iunfold srvBemuReaderAt; iexact Hbmr2
  ihave Hserve : srvServeBuilt s
      ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF)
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
  ihave HbmP := replicate_mono _ (srvBemuReader (GF := GF) s) srvRevokePoolN
    (by iintro H; iunfold srvBemuReader; iexists γbe, γlv; iunfold srvBemuReaderAt; iexact H) $$ HbmP
  ihave HrdP := mvccReaders_rep hRS γm srvRevokePoolN $$ HrdP
  ihave HstkP := replicate_pair (mvcc.api.mvccReaders γm 1) (srvBemuReader (GF := GF) s)
    srvRevokePoolN $$ [HrdP HbmP]
  · isplitl [HrdP]
    · iexact HrdP
    · iexact HbmP
  ihave HbmV := replicate_mono _ (srvBemuReaderAt (GF := GF) s γbe γlv) srvRevokePoolN
    (by iintro H; iunfold srvBemuReaderAt; iexact H) $$ HbmV
  ihave HstkV := replicate_pair iprop(mvcc.api.mvccReaders γm 1 ∗ srvBemuReader (GF := GF) s)
    (srvBemuReaderAt s γbe γlv) srvRevokePoolN $$ [HstkP HbmV]
  · isplitl [HstkP]
    · iexact HstkP
    · iexact HbmV
  -- (D19i part 2) the storage version monitor's read token, with an open share
  -- (D19i part 2) the storage version monitor's backend access
  -- (#99 boot5) what the corruption checks take: the checker, its hasher's storage, five `lgMu` slots,
  -- a `bemu` slot, the compaction check's period
  ihave HCR : srvCorruptRaw s
      ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) dir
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
      ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF)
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
  ihave HABfi := authApplyResB_of_pre M astl srvAuthSt0 d (mvcc.api.mvccW d.gx)
      (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) RD hook $$ [HAres HRD]
  · iframe HB Hhook
    isplitl [HAres]
    · iExactEq HAres
      rfl
    isplitr
    · ipureintro; exact Hhknn
    -- (P6.2) the auth store's first reader ticket, the apply thread's (`Recover`'s at an install)
    iapply authRdM_of $$ HRD
  icases HABfi with ⟨HAresB, HFI⟩
  imod srvTokRights_install ρ.rd.raft ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) γa
      (ciEff γA (⟨W64 0, W64 0, W64 0, false⟩ : ApplyState).k) (HM0.2.1 trivial)
    $$ [HFI] with ⟨HTR, #Hreg, #HrootSource⟩
  · iExactEq HFI; rfl
  ihave #Hroot := srvRootAuth_pack s γa M tp ast (HM0.2.1 trivial)
    $$ [$authStore $HtpExact $HstExact $HrootSource]
  ihave #HrootAt := srvRootAuthAt_intro s M γa (HM0.2.1 trivial) $$ Hroot
  -- (the auth plan's E2k) the auth store's resources for the apply thread
  ihave HAR : srvAuthApplyResB s
      ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) srvAuthSt0 $$ [HAresB]
  · unfold srvAuthApplyResB
    iexists astl, ({ d with cm := true } : mvcc.KBReal), batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    rw [← Hastl]
    iframe authStore
    isplitl [HAresB]
    · -- (D11 (b) amendment 2) the store's steps at `True`, the server's row at its gate
      iapply (authApplyResB_gate (G := True) _ _ _ _ _ _ _ (fun _ => trivial))
      rw [authApplyResB_kb_congr _ _ _ d ({ d with cm := true } : mvcc.KBReal)
        _ _ _ rfl rfl rfl]
      iexact HAresB
    -- (E3l) the equation of the backend names: the write right lends the store's half on `d.be`
    isplitr
    · iapply rwLens_false
    -- (E3n) and so does the rest resource, at the same rest value
    iapply roLends_authBeOn (U := membership.memUrls (memBoot γ.boot))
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
  ihave #HlPool' : lease.lessorRdPool (GF := GF) (mvcc.api.mvccLeases γm) $$ []
  · rw [Hγl]; iexact HlPool
  -- (2026-11-04, the lease-expiry plan's Part C) the lease subsystem's slot
  ihave #HLsrv : lease.srvInv s ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) m $$ [HpeerRt HlessRd HlPool']
  · iapply lease.srvInv_intro
    iframe HpeerRt HlessRd HlPool'
    simp only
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
    ihave #Hsrl0 : srvRaftLogInv (GF := GF) (⟨γ, [], W64 0⟩ : ServerRaftNames) $$ []
    · rw [← HρRaft]; iexact Hsrl
    imod srv_confAt_simple (GF := GF) ⟨γ, [], W64 0⟩ l k hk ⊤ (fun _ _ => CoPset.mem_full)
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
  ihave HStopK : srvStop.keep (GF := GF) s cfg
      ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF)
      γrn γk $$ [Hrsc Hrauth Hmsmeta Hlstop HrdKeep Hwarea HrDirs HdfT]
  · iapply srvStop.keep_intro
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
    · rw [show γrn.node.reg = MemStorReg.memStorRegName (GF := GF) by rw [Hrn1]; rfl]
      iexists _
      iframe Hrauth
      -- (AR-10 graceful, 2026-12-03) the fresh storage's cell, out of its `memStorMeta` (until then
      -- dropped here), the registry's only key's
      icases memStorMeta_cell _ _ _ $$ Hmsmeta with ⟨%n, Hcell⟩
      iapply memStorCells_insert _ _ _ n (by simp) $$ [Hcell]
      iframe Hcell
      iapply memStorCells_empty
    iframe DataDirS DedicatedWALDirS
    isplitr [Hwarea HrDirs HdfT]
    · iexists rvr.raftNodeConfig'.storage'
      iframe storageC
      ipureintro
      rw [Hrnν]; exact HwDir
    -- (AR-10 graceful rows, 2026-12-03) the WAL area's share (`wal.bootOk_startK`'s), at the wrapper's WAL
    isplitl [Hwarea]
    · rw [Hrnν]; iexact Hwarea
    -- (AR-10 graceful rows, 2026-12-03) the data and member directories (`bootOk`'s `HrDirs`); (row 6b-2) the
    -- defragmentation names
    iframe HrDirs HdfT
  -- (revoke-open, 2026-11-06) the revocation's inner pool: `srvRevokePoolN` of `leadTimeMu`'s rest
  -- and of the auth store's stock of tickets (`authRdN`'s `2 ^ 28`), paired, at level 1
  icases replicate_takeN _ srvRevokePoolN _ (by
      unfold srvRevokePoolN backend.rdPoolN; rw [sync.rwmutex.actualMaxReaders_unseal]; decide)
    $$ HltRest with ⟨HltI, HltRest⟩
  icases replicate_takeN _ srvRevokePoolN _ (by unfold srvRevokePoolN backend.rdPoolN; omega)
    $$ HRDstock with ⟨HRDI, HRDrest⟩
  -- (rdslot, 2026-11-22) and of the transport's reader tokens, as the server's transport slots
  -- (`srvTrReader`, which `srvLeadTimeReader` now holds with `leadTimeMu`'s)
  ihave HtrRs := (BigSepL.bigSepL_impl (Ψ := fun _ _ => srvTrReader (GF := GF) s)) $$ HtokRest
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
  ihave Hrc : srvReadyCloser s ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) $$ [HrcCh HltP HtrP HRDP HltL HtrL HRDL HlgL]
  · unfold srvReadyCloser srvLeaseLoopRes srvLeadTimeReader
    iframe HrcCh HltP HtrP HRDP HltL HtrL HRDL HlgL
    iunfold srvAttrsRO
    iexists _, _, _
    iframe NameA ClientURLsA Hcus
    ipureintro; exact ⟨HnmF, HfC.strings Hcuss.1 Hcuss.2⟩
  ihave #Hrvkb : srvRevokeBuilt s ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) $$ []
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
  ihave HsvStk : srvServeStock s ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) $$ [HstkV HlvS]
  · iunfold srvServeStock
    isplitr
    · iexact Hrvkb
    isplitl [HstkV]
    · iexact HstkV
    iexact HlvS
  -- (auth-schema-fix S1 option A) `srv` read-only from here on (it holds `s`): the readiness's
  ipersist srv
  imodintro
  wp_auto
  iapply HΦ
  iright
  isplitr
  · ipureintro; rfl
  iframe Htok
  iexists γA, cil, metaTMR γ.cl γA.ph d.γB d.P,
    ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF),
    γrn, (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be : GoInterface), γk,
    (⟨t, c⟩ : SrvTr GF)
  isplitr
  · ipureintro; exact ⟨hγs, HM0.2.1 trivial, Hγl⟩
  isplitr
  · iexact Hreg
  isplitl [Hkeep]
  · iexact Hkeep
  isplitl [HsvStk]
  · iexact HsvStk
  iframe Hgap Hserve HSV HMon HCR Hrc Hnm HtokP HServe
  iframe HLsrv HttlR HBF HrootAt ClientCertAuthEnabledS HStopK
  isplitr
  · unfold srvWatchBuilt
    iexists ws
    iframe kv HisKV
    ipureintro; rfl
  -- (D22 S-g, S-j2) the KV's closer and the backend file's directory entry: in the built part
  -- since D22 J1b (`srvSnapBoot`)
  -- (2026-11-02, branch `snap-window`) the server's backend with its hooks (`srvBeHooked`):
  -- `bootOk`'s hooks and `hooksAt`, the backend at the protocol's batch-lock resource
  ihave #HbeHk : srvBeHooked s γA cil γ.cl ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) $$ []
  · icases Hbh with ⟨%lgh0, #Hbh0⟩
    iunfold srvBeHooked
    iexists ({ d with cm := true } : mvcc.KBReal), bk.beHooks', lgh0, d.gx
    iframe Hbh0 HhkAt beHooks
    isplitr
    · ipureintro; exact ⟨rfl, Hci0, HhP, rfl, HγB.1, HγB.2.1, rfl, rfl, HγB.2.2.1, HγB.2.2.2.1, rfl⟩
    isplitl
    · iapply srvHookLock_plain; iExactEq HBS; rfl
    · iintro !> %D -
      inext
      itrivial
  -- (auth-schema-fix S1 option A) the right to fire the readiness, at the mode's auth names
  ihave Htpp' : srvTpPend s M $$ [Htpp]
  · icases HM with %HM0
    iunfold srvTpPend; iexists γy, srv_ptr; iframe Htpp Htpinv srv
    ipureintro; exact HM0.2.2.1
  unfold srvBuiltGK srvBuiltG
  ihave #HsCIρ : isServerCI (GF := GF) s γA cil ρ.rd.raft.raft.cl TRow.triv (srvLink ρ.rd.raft.raft ρ.lw) $$ []
  · rw [HρRaft]; iexact HsCI
  iframe Htpp' HsCIρ Hloop Happly Hrdone Hcci Hwci Hai Hti Hcmi Hrn Hrvkb
  isplitr
  · -- `#Hlp` (d6 round (B) B2, part 1): published above (`srvLink_publish_at`)
    iunfold srvLatePub
    iexists nmP
    iframe HpubP
    ipureintro; rw [HρRaft]; exact HnmP
  isplitr
  · -- `#Hfb`
    iexists ⟨cfg.Logger', GoInterface.nil, lease.lessorIface lp, #hook, fcn, alst, bc.cl',
      cfg.QuotaBackendBytes', «$v2_ptr», bc.nodeID', cfg.ElectionTicks', cfg.TickMs'⟩
    unfold srvFieldsBuiltNA
    rw [show ρ.rd.raft.raft = γ by rw [HρRaft]]
    iframe #
    ipureintro; exact ⟨⟨rfl, rfl, Hhknn⟩, rfl, rfl, ⟨rfl, rfl, rfl,
      ⟨⟨fun _ => ⟨rfl, fun ha => ha⟩, fun _ => rfl⟩, fun _ => rfl⟩⟩, d.γB, _, ⟨false, rfl, fun _ => rfl⟩, rfl,
      ({ d with cm := true } : mvcc.KBReal), alst, astl, lp, rfl, rfl, rfl, HmB, rfl⟩
  isplitr
  · -- `#Hreqb`
    iexists ⟨gen, GoInterface.nil, cfg.MaxRequestBytes', cfg.ServerFeatureGate',
      cfg.ClientCertAuthEnabled', cfg.ElectionTicks', cfg.TickMs', ast, null, bc.nodeID', bc.cl',
      interface.mkOk (go.GoType.PointerType api.rafthttp.Transport.ty) #t, cid⟩
    -- (rdslot) the transport's contract at some reader's resource (its lock's tokens)
    ihave #HtrrE : iprop(∃ Rd : IProp GF, rafthttp.isTransporter
        (interface.mkOk (go.GoType.PointerType api.rafthttp.Transport.ty) #t) Rd) $$ []
    · iexists _; iexact Htrr
    -- (lease 7(b) Phase B, 2026-12-11) the members' peer URLs the server's raft network's: `bootOk`'s `#Hrcd`,
    -- the arm's `#Hpao`, `%Hγn` and the directory's `netDirOk`
    ihave #Hpup : srvPeerUrlsOk (GF := GF) ρ.rd.raft.raft bc.cl' $$ []
    · iapply (srvPeerUrlsOk_intro ρ.rd.raft.raft bc.cl' γn dir Hγn.2 Hdirok
        (by rw [show ρ.rd.raft.raft = γ by rw [HρRaft]]; exact Hγn.1))
      iframe Hrcd Hpao
    unfold srvReqBuiltM srvAtomicU64 srvPeersOk
    iunfold srvLeadInv at Hlead
    dsimp only
    rw [Hfgi]
    iframe ClientCertAuthEnabledS MaxRequestBytesS reqIDGen Htrf Hlead Hmint HtrrE memberID cluster authStore HisReq ServerFeatureGateS TickMsS ElectionTicksS Hcid Hrc Hpup Hkvinv Hfg
    isplitr
    · have hff : srvFloorFact (GF := GF)
          ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) =
          srvFloorFact E₀ := by
        rfl
      rw [hff]; iexact Hgen
    isplitr
    · iunfold srvRaftNode
      iexists rnNodeIface γrn
      iframe Hnodef Hprop
    ipureintro; exact ⟨HCfgnn, Hmrb⟩
  isplitr
  · -- `#Hrdb`
    iexists ⟨null, GoInterface.nil, lease.lessorIface lp, ast, cfg.Logger', cfg.WarningApplyDuration',
      GoInterface.nil, null, fcn, null⟩
    unfold srvReadBuiltNK
    iframe firstCommitInTerm Hast Hti WarningApplyDurationS lessor authStore lg
    isplitr
    · iapply isApplyLessor_legacy; iExactEq Hapl; rfl
    isplitr
    · iexact Hzlg
    iexists [[], []]
    iframe Hlb0
    ipureintro; exact ⟨by simp, mvcc.LogPutsLe.empties _⟩
  isplitr
  · -- `#Hrunb`
    iexists ⟨errc, null, null, func.nil, cpv, sstats, null⟩
    unfold srvRunBuilt
    iframe compactor errorc Hltg stats HssI Herrb Hcpok
  isplitl [Hcpt HltC HtokC HlgC HRDC]
  · -- `Hcrun` (M2, S4): the compactor off, nothing to run; on, its run token and the run's
    -- precondition from the views `start` builds (`compactorRun`)
    iexists cpv
    iframe compactor
    iunfold compactorRun
    icases Hcpt with (%Hn | ⟨%Hcm2, %Hcrm, %T, %γf, #Hcpo, HT⟩)
    · ileft; ipureintro; exact Hn
    iright
    -- (K1) the mode's permit carried from where the compactor is built (the `cmp` removal's
    -- Stage B, 2026-12-06: in either auth mode; until then auth off in compaction mode)
    iexists T, _
    iframe Hcpo HT
    iintro %ρ' ⟨#Hpk', #Hreq', #Hrd', #Hcred'⟩
    unfold v3compactor.runPre
    simp only
    imodintro
    isplitr
    · ihave #Hrg := revGetterOk_server Hp Hr hsh s ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) ρ'.rd _ $$ [$Hmvpkg $kv $Hrd']
      iExactEq Hrg; rfl
    isplitr
    · ihave #Hcb := compactableOk_server_mode hCmpS Hp Hr s ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) ρ' cfg.AutoCompactionMode'
          (sint.Z cfg.AutoCompactionRetention') γf Hcrm
        $$ [$Hpk' $Hreq' $Hrd' $Hcred']
      iExactEq Hcb; rfl
    isplitl [HltC HtokC HlgC HRDC]
    · unfold srvCompactR srvLeadTimeReader
      iframe HltC HlgC HRDC HrevT
      -- (rdslot) the compactor's transport slot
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
  · -- `#Hsab`: `msgSnapC`, a bag of raft's `MsgSnap`s (2026-10-30, the repair: snapshots allowed)
    -- (2026-10-31, S1) the raft node's bag and the started transport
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
  · -- `#Hkvi`
    unfold Perennial.named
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
        refine ⟨by first | trivial | rfl, by simp [HρRaft], by first | trivial | rfl⟩
      -- (D11 (β′), ledger amendment 2) the admin gate's tie (I-L)
      isplitr
      rotate_left
      · ipureintro; exact fun ha => ha
      iunfold srvApi.winTieRes
      iexists γwt
      isplitr
      · ipureintro; rfl
      simp only
      rw [Hγl]
      isplitr
      · iexact HwTie
      iexact Hlrdinv
    · iapply srvUberOn_of_kit hKit
      iPkgInit
  isplitr
  · ipureintro
    refine ⟨?_, rfl, ⟨Int.le_refl _, Hrn6, rfl⟩, Hrna0, Hrnt0⟩
    unfold srvErM
    simp only
    exact (srvCM_agree ρ _ E₀ (W64 0) (W64 0) bootKVOn hγs).symm
  isplitl [Hrunh]
  · iunfold named; iExactEq Hrunh; rfl
  isplitl [Hwth]
  · iexact Hwth
  isplitl [Hwtl]
  · iexact Hwtl
  isplitr
  · ipureintro; exact Hdisk
  isplitr
  · ipureintro; exact Hslg
  isplitr
  · ipureintro; rfl
  isplitr
  · -- (J8b) the member id, the raft node's (`srvProcOk`'s)
    have hidr : γrn.id = id := by rw [Hrn5, Hrid]
    rw [hidr, ← Hid]; iexact memberID
  isplitr
  · -- (2026-11-02, the cluster-rows stage) the member id, a voter (`srvDynLog`'s)
    ipureintro
    have hidr : γrn.id = id := by rw [Hrn5, Hrid]
    have hργ' : ρ.rd.raft.raft = γ := by rw [HρRaft]
    rw [hidr]
    try rw [hργ']
    unfold SrvRaft.cfg
    rw [Hrvs, GMap.elem_of_list_to_set, ← Hrid]
    exact Hrmem
  isplitr
  · -- (J8b) `bootOk`'s meta reads, by name
    unfold srvMetaSnap; rw [show ρ.rd.raft.raft = γ by rw [HρRaft]]; iexact HmetaSnap
  isplitl [Hsend]
  · simp only [srvErM]; iexact Hsend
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
    -- (lease timing S5 stage B, 2026-12-06) the lease-primary fields `start` sets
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
  isplitl [Hthr Happ Hrt Hown HmetaB HrtX Hlr5 Hbmr HrdApp beA HγbA HbkP HrtA Hlv HlhP HubP Hrev HAR Hrdat Haown Hkhi2 forceDiskSnapshot Hrbo Hmem HalOn HauthOn HleOn HclBe Htlive HltS HlEv HTR HrQS Htag HclA Hck HokO Hleh Hspw]
  · -- `Happ` (E3c: the mode-`on` row, the auth resource at the store's start state)
    iapply applyBuiltNAM_of_On
    unfold applyBuiltNAOn srvBemuReaderAt
    iexists ⟨W64 0, W64 0, W64 0, false⟩, W64 0, W64 0, false
    iframe Hthr Happ Hrt Hlr5 Hbmr HrdApp Haown forceDiskSnapshot HTR
    isplitr
    · ipureintro
      have hm0 := Hci.2
      refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩ <;> simp [ciEff, stLoaded, hm0]
    isplitl [Hown HmetaB HrtX]
    · unfold applyBackend
      iframe Hown
      -- (2026-11-29, the meta-read fix) the meta reads at the slot `boot_storage` gave
      iapply HmetaB
      iunfold apply.bkRT at HrtX
      iunfold metaSlot
      iExactEq HrtX; rfl
    isplitr
    · -- (I-L; D67 lead 10) `ci.be = s.be`: both the boot's `d.be`
      ipureintro; exact srvBeTie_mk ({ d with cm := true } : mvcc.KBReal) rfl
    -- (2026-11-02, the backend-auth-split stage) with the backend's reader pool (`newPost_pool`'s)
    isplitl [beA HγbA HbkP HrtA Hlv HrQS HlhP HubP]
    · iunfold srvBeOwn; iexists ({ d with cm := true } : mvcc.KBReal); iframe beA HγbA HshS HrQS
      isplitr
      · ipureintro; rfl
      isplitr
      · iunfold srvBeRO
        iexists d.gx, batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), (fun _ => iprop(True))
        isplitr
        · iexact HBs
        isplitr
        · iexact Hhv
        isplitr
        · iExactEq Hrdp; rfl
        isplitr
        · iExactEq HnoC; rfl
        isplitr
        · ipureintro; exact ⟨HmB, HmrB⟩
        ipureintro; exact Hci0
      isplitl [HbkP]
      · iExactEq HbkP; rfl
      isplitl [HrtA]
      · iexact HrtA
      iframe HlhP HubP
      iExactEq Hlv; rfl
    isplitl [Hrev]
    · unfold revAuth
      iexists ∅
      iframe Hrev
      ipureintro; intro k hk; simp at hk
    isplitl [HAR]
    · iexact HAR
    -- (2026-11-04, the lease-expiry plan's step 2) the range deleter, `mvcc.New`'s
    isplitl [Hrdat]
    · iExactEq Hrdat; simp [Hγl]
    isplitr
    · simp only [bootKVOn]; rw [← Hlog0]; iexact Hal0
    isplitr [Hrbo Hmem HalOn HauthOn HleOn HclBe Htlive HltS HlEv Htag HclA Hck HokO Hleh Hspw]
    · unfold kvRun kvApplied kvAppliedL kvCert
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
    · -- (D22, 2026-10-23) the rest buckets and the members at the start: the boot state; (the
      -- lease-grant stage, 2.13) the apply thread's half of the live set at `[]`, and in a cluster
      -- that grants leases the lessor's guard and mode (`srvGrantable`)
      have hpre : ρ.rd.raft.pre = [] := by simp [HρRaft]
      isplitl [Hrbo Hmem HalOn HauthOn HleOn HclBe HltS HlEv Htag HclA Hck HokO Hleh Hspw]
      · -- (the claim tie's ghost) the rows, and the apply thread's half of the claim ghost at the empty log's
        -- claim (`loadLeaseClaim`'s)
        iunfold srvRest
        isplitr [Htag HclA Hck HokO Hleh Hspw]
        rotate_left
        · isplitr [Htag]; rotate_left
          · iExactEq Htag; rfl
          iapply (apply.claimHalf_split _ _).2
          -- (claim tie step 4) and the backend's claim-key ghost's half, at no claim (`bootOk`'s `Hck`)
          isplitl [HclA]
          · iExactEq HclA
            simp [srvClaimM, hpre]
          isplitl [Hck]
          · iExactEq Hck
            simp [srvClaimM, hpre, kvClaim, claimAfter]
          -- (G1(a) part 2) and the open-value keys' flag's half, back from the loader at `0`
          isplitl [HokO]
          · iexists 0; iunfold backend.okOwn at HokO; first | iexact HokO | (iExactEq HokO; rfl)
          -- (ruling 1) the apply thread's half of the lessor's epoch, `NewLessor`'s at `0`
          · ihave #HlpinsW : srvWPins (GF := GF) ρ.rd.kv γl $$ []
            · isplitl []
              · iexact Hlpins
              · iframe HltPin HlsPin
            iapply (srvLessorEpoch_intro s lp ρ.rd.kv (mvcc.api.mvccLeases γm) 0 _ (Nat.zero_le _)); rw [Hγl]
            iframe lessor Hlinv Hleh HlpinsW HlPool Hlee
            -- (S5c of the promise ghost, ledger 2026-12-10 pg19) and in a revocable deployment the member's spender
            -- row at floor `0`, the registration's (`kvInv_spRegisterW`)
            iintro %hlm
            ihave ⟨%γa, Hr⟩ := Hspw $$ %hlm
            iexists id, γa, 0
            iframe Hr
            isplitl []
            · first | iexact memberID | (rw [← Hid]; iexact memberID) | (rw [Hid]; iexact memberID)
            ipureintro; exact Nat.zero_le _
        iapply srvRestB_init _ _ hpre
        rw [restModelAt_len, restModel_nil]
        dsimp only
        isplitl [Hrbo Hmem HalOn HauthOn HleOn HclBe]
        · unfold srvRestOwnH srvRestOwn restBoot srvObjsOn
          have hb0 : ρ.rd.raft.raft.boot = γ.boot := by rw [HρRaft]
          rw [hb0]
          -- (2026-11-02, the backend-auth-split stage) the cluster's buckets idle, the others a part
          -- (P5) of the mode's buckets: the auth ones the realization's in `on`
          icases rbOwnIn_kit_rest M d.γB _ $$ Hrbo with ⟨Hrbc, Hrbn⟩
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
      -- (D43 M5e) the apply thread's membership resource: the frozen transport's stop token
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
        · -- (2026-12-11) the apply thread's members at the start: the boot members
          ipureintro
          first | exact HmdB | (rw [restModelAt_eq_take, List.take_of_length_le (Nat.le_refl _)]; simp only [restModel_nil, restBoot]; exact HmdB) | (rw [restModelAt_eq_take, List.take_of_length_le (Nat.le_refl _), HρRaft]; simp only [restModel_nil, restBoot, List.append_nil, List.nil_append]; exact HmdB) | (simp only [restModelAt_len, restModel_nil, restBoot]; exact HmdB) | (simp only [restModel_nil, restBoot]; exact HmdB) | (rw [HρRaft]; simp only [restModel_nil, restBoot, List.append_nil, List.nil_append]; exact HmdB)
        ipureintro
        -- (2026-12-12, ledger d8152dcf9a/4d3ef33b1ec) the directory at the boot members' URLs (`ccDirOk`)
        refine ccDirOk_of_mem _ _ _ _ HmdB Hdirok Hdirps.1 ?_ (fun k => by first | rfl | rw [hργ] | rw [HρRaft])
        intro f hf
        try rw [hργ] at hf
        unfold SrvRaft.cfg at hf
        rw [Hrvs, GMap.elem_of_list_to_set] at hf
        exact (Hdirps.1 f).2 hf
      ipureintro
      -- (2026-12-12, member-start lead 10) the cover over the members, from the voters' (members ⊆ voters)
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
  iframe Hlr3 Hlr4
  isplitl [Hfcr]
  · iexists fcn
    iframe firstCommitInTerm Hfcr
  isplitr
  · -- `#Hkv`: the watchable store, the store's handle (`mvcc.New`)
    iexists _
    iframe kv HisKV
    ipureintro; rfl
  -- `HWB`: the stores' write budget (`boot_storage`'s)
  isplitl [HWreg]
  · iunfold srvWTBudget; iexists γp
    iframe HWA0 HWreg
    iapply HWBp; ipureintro; rfl
  -- the lifetime premises (D17): the id supply from the time-receipt bound (D19b), the thread
  -- bound; `ClusterVersion()` from the cluster's `Version` contract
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
  -- `Hua`: the uber-applier (D14i): its options' contracts, its chain, the apply thread's KV
  have hm0 : γA.m0.1 = W64 0 := by rw [Hci.2]
  have hLoaded : ∀ st : ApplyState, stLoaded γA st = st := by
    intro st; unfold stLoaded; split
    · rename_i h; cases st; simp only at h; subst h; simp [hm0]
    · rfl
  -- (R8) the store's builders at the environment (`envAus`): `kvAusG`'s at the store invariant,
  -- the writer's floor (`writer_floor`)
  ihave #Haus : apply.envAus ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) (srvApi.srvChan γA ρ.lw) $$ []
  · -- (auth-lease S4 item 7b F4) the builders with the lessor-window tie; (d6 round (B) B2, part 1) at the server's link
    -- (`envAus_tie_link`, at `stq = ⅛`, the late slot published above)
    iapply (srvApi.envAus_tie_link Hp Hr _
      (clusterNoSnap ρ.rd.raft.raft.cl → decide (ρ.rd.kv.lm ≠ lease.Mode.none) = false) rfl γA TRow.triv γ ρ.lw nmP
      (HnmP.1.trans (by rfl)) rfl)
    iframe Hcons HpubP
    isplitr
    · iexact HkvSG
    iunfold srvApi.winTieRes
    iexists γwt
    isplitr
    · ipureintro; rfl
    simp only
    rw [Hγl]
    isplitr
    · iexact HwTie
    iexact Hlrdinv
  ihave #Hbo : apply.backendOptsOk ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) (srvApi.srvChan γA ρ.lw) uopts $$ []
  · obtain ⟨Hu1, Hu2, Hu3, Hu4, Hu5, Hu6, Hu7, Hu8, Hu9, Hu10, Hu11, Hu12⟩ := Huopts
    iunfold apply.backendOptsOk
    simp only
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
    · iapply isApplyLessor_legacy; iExactEq Hapl; rfl
    isplitr
    · iexact Hast
    isplitr
    · iapply snap_isAlarmStore_ord (U := membership.memUrls (memBoot γ.boot)) M alst astl lp bc.cl' ({ d with cm := true } : mvcc.KBReal)
        (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) hook Hhknn HalB
        (fun _ => iprop(True))
      iframe HalA HBs Hhooks
    isplitr
    · iapply isCluster_noRW
      iapply snap_isCluster (U := membership.memUrls (memBoot γ.boot)) M alst astl lp bc.cl' ({ d with cm := true } : mvcc.KBReal)
        (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) hook Hhknn ⟨HmB, HcB⟩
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
    · -- (lease stage B, ruling 1 (b)) `E.LE`'s lending, the server's (`srvLeLend`)
      iunfold apply.leLend; (try simp only); iapply (srvLeLend s ρ.rd.kv (mvcc.api.mvccLeases γm)); rw [Hγl]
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
        iapply (wp_ci_getQ (Rw := TRow.triv) (Lk := srvLink γ ρ.lw) (hM := lkMoveK_srvLink γA γ ρ.lw) h83 _ γA cq cil cb crt cst hcp) $$ [Hcst Hcb Hcrt]
        · iframe Hcipkg Hcons HisCI; iframe Hcst Hcb Hcrt
          ileft; ipureintro; exact stLoaded_self_k0 γA cst (hLoaded cst)
        iintro ⟨Hcst, Hcb, Hcrt⟩
        rw [hLoaded]
        iframe Hcst Hcb Hcrt
        ipureintro; rfl
      · iintro %w ⟨HΦ', %Hw, HP⟩
        subst Hw
        iapply HΦ' $$ HP
  ihave Hul := Hulate $$ %({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) %(srvApi.srvChan γA ρ.lw) %ρ.rd.kv %γA %cil %γ.cl Hbo []
  · -- (the claim tie's ghost) the server's backend and its lease-primary resource (`srvLpCtx`)
    iunfold srvLpCtx
    ihave #HbeHkA := srvBeHookedAny_of $$ HbeHk
    iframe HbeHkA
    isplitl []
    · first | iexact Hpkg | iPkgInit
    isplitr
    · ipureintro; exact ⟨Hhknn, rfl⟩
    -- (#90 S7b, pg34) the applied index's invariant, allocated above (`srvIndices_allocM`)
    iexists ρ.rd; iexact Hai
  icases Hul with ⟨#Hui, Huo⟩
  isplitr [Hwtok HsnapB]
  rotate_left
  · iframe Hwtok HsnapB
  iapply srvUberRowM_of_On
  iexists ua
  iframe uberApply
  isplitr
  · -- (E3k) the base applier's auth layer, at the server's store and lessor
    iunfold srvUberBase
    iexists _, _
    iframe authStore lessor
    iunfold apply.uberBaseAuth
    isplitr
    · iexists up, uopts
      iframe Hui
      ipureintro; exact ⟨Hua, Huopts.2.2.2.1, Huopts.2.2.2.2.1⟩
    -- (E3s) the range check at a reader's lower bound, from the construction
    isplitr
    · iexact HstLb
    -- (E3l) the store's checks at the latest state, from the construction
    iexists astl
    isplitr
    · ipureintro; exact Hastl
    -- (E3t) publication, from the construction
    isplitr
    · iexact HstPub
    iframe HstL
    iexact HbBk
  isplitr
  · iunfold apply.applierFor
    iexists up, uopts
    iframe Hui
    ipureintro; exact Hua
  -- (auth-lease S4 item 7b F4) at the apply thread's window `wb` (none when no lease is granted)
  iunfold srvApplyKVW
  iexists wb
  isplitr
  · ipureintro; exact Hwb
  iunfold apply.applyKV
  simp only [bootKVOn]
  iexists up
  isplitr
  · ipureintro; exact Hua
  isplitl [Huo]
  -- (the chain's auth layer is the environment's mode: by `HM`, not by unfolding)
  · icases HM with %HM'
    iExactEq Huo
    simp only [apply.AEnv.authOn, HM'.1]
    rfl
  -- (M2's apply side, A1) the compaction resources at `-1`: the right (`True` off) and the
  -- write-back supply (`True` off; on, the stock's)
  isplitr [Hopn Hcr0]; rotate_left
  · iunfold apply.cmpOwn
    iframe Hopn
    -- (live289) the ordinary right is the quarter: `cmpRight false` is `crOwn`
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
  iframe Hlrd2 Hlrvk
  isplitl [Hlown]
  · iexact Hlown
  isplitr [HWt]; rotate_left
  · iexact HWt
  iunfold apply.liveHalf
  isplitr [Hdom]; rotate_left
  · iExactEq Hdom; rfl
  iunfold apply.ltHalf
  simp only [apply.AEnv.lg_eq, KVNames.lg_fold]
  cases ρ.rd.kv.lg
  · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  · simp only [↓reduceIte]; iframe Hlt1

set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
/-- **`NewServer.specGAtA`** (CS-6, 2026-12-02: the corollary of `wp_proofGAtA_keeps`): the partial keep row dropped
but for the stop's token, which recombines the keep-mode built part into `srvBuiltG` (`srvBuiltGK_unkeep`). -/
theorem NewServer.wp_proofGAtA
    (h0 : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (h1 : zap.Error.spec (GF := GF) (hG := hG))
    (h2 : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (h3 : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (h4 : v2stats.NewServerStats.spec (GF := GF) (hG := hG))
    (h5 : membership.RaftCluster.String.spec (GF := GF) (hG := hG))
    (h6 : v2stats.NewLeaderStats.spec (GF := GF) (hG := hG))
    (h7 : types.ID.String.spec (GF := GF) (hG := hG))
    (h8 : bootstrappedRaft.newRaftNode.spec (GF := GF) (hG := hG))
    -- (2026-10-27) the node API's node specs, at the cluster's storage model
    (h9 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr; node.Ready.spec (GF := GF) (hG := hG))
    (h10 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Advance.spec (GF := GF) (hG := hG))
    -- (2026-10-30, the repair) `node.Stop` (until then `node.Advance.dynamicSpec`)
    (h10d : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Stop.spec (GF := GF) (hG := hG))
    (h11 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr; node.Tick.spec (GF := GF) (hG := hG))
    (h12 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReadIndex.spec (GF := GF) (hG := hG))
    (h13 : types.URLs.StringSlice.spec (GF := GF) (hG := hG))
    (h14 : idutil.NewGenerator.spec (GF := GF) (hG := hG))
    (h15 : notify.NewNotifier.spec (GF := GF) (hG := hG))
    (h16 : addFeatureGateMetrics.spec (GF := GF) (hG := hG))
    (h17 : prometheus.GaugeVec.With.spec (GF := GF) (hG := hG))
    (h18 : membership.RaftCluster.SetVersionChangedNotifier.spec (GF := GF) (hG := hG))
    (h19 : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (h20 : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (h21 : EtcdServer.FeatureEnabled.spec (GF := GF) (hG := hG))
    (h22 : time.Duration.Seconds.spec (GF := GF) (hG := hG))
    (h23 : math.Ceil.spec (GF := GF) (hG := hG))
    (h24 : lease.NewLessor.specAt (GF := GF) (hG := hG))
    (hTP : authSrvTPBuiltH (GF := GF) (hG := hG))
    -- (step 6 of the auth-mode merge) what the uber-applier's contracts with auth on are built from
    (hKit : uberKitM (GF := GF) (hG := hG))
    (h26 : mvcc.api.New.spec (GF := GF) (hG := hG))
    -- (R6, 2026-11-07, the `lean` merge) mvcc's API laws the boot uses (the store over its
    -- storage, `BootStore.boot_storage`; the store invariant, `bootStore_holds`; the readers'
    -- census of the error paths, `stop_census`; the compactor's revision getter)
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hfresh : mvcc.api.mvccImage_fresh.law (GF := GF))
    (hopen : mvcc.api.etcdStorage_open.law (GF := GF))
    (hrest : mvcc.api.backendRest_open.law (GF := GF))
    (hRS : mvcc.api.mvccReaders_split.law (GF := GF))
    (hRevOf : mvcc.api.mvccRevTok_of.law (GF := GF))
    (hRevP : mvcc.api.mvccRevTok_persistent.law (GF := GF))
    (hCR : mvcc.api.mvccClosed_rest.law (GF := GF))
    (hSR : mvcc.api.mvccStorageFor_rest.law (GF := GF))
    (h27 : newCorruptionChecker.spec (GF := GF) (hG := hG))
    -- (#99 walx, 2026-12-19) `HashStorage()`'s two contracts (the bridge's `answerH`), at the thread bound the
    -- hash storage's read pool needs, which `NewServer`'s own `threadBound GF ≤ backend.rdPoolN` premise gives
    (h28 : ThreadBoundLe GF (2 ^ 30) → mvcc.api.watchableStore.HashStorage.answerH (GF := GF) (hG := hG))
    (h29 : schema.NewAuthBackend.spec (GF := GF) (hG := hG))
    (h31 : v3compactor.New.spec (GF := GF) (hG := hG))
    (h32 : EtcdServer.restoreAlarms.spec (GF := GF) (hG := hG))
    (h33 : EtcdServer.NewUberApplier.spec (GF := GF) (hG := hG))
    (h34 : EtcdServer.getTxPostLockInsideApplyHook.spec (GF := GF) (hG := hG))
    (hLLC : EtcdServer.loadLeaseClaim.spec (GF := GF) (hG := hG))
    (h35 : backend.backend.SetTxPostLockInsideApplyHook.spec (GF := GF) (hG := hG))
    (h36 : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG))
    (h37 : membership.RaftCluster.ID.spec (GF := GF) (hG := hG))
    -- (prove-ps2-bootstage1, 2026-11-23) the cluster's `Version()`, for `bootOk`'s former `Hclok`/`Hcvm`/`Hisc` rows
    (hRCV : membership.RaftCluster.Version.spec (GF := GF) (hG := hG))
    (h38 : rafthttp.Transport.Start.spec (GF := GF) (hG := hG))
    (h39 : rafthttp.Transport.AddRemote.spec (GF := GF) (hG := hG))
    (h41 : rafthttp.Transport.AddPeer.spec (GF := GF) (hG := hG))
    (hPeerStop : rafthttp.peer.stop.spec (GF := GF) (hG := hG))
    (hRemoteStop : rafthttp.remote.stop.spec (GF := GF) (hG := hG))
    (h42 : mvcc.api.watchableStore.Close.spec (GF := GF) (hG := hG))
    (h46 : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (h47 : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (h48 : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (h49 : lease.lessor.GetLease.spec (GF := GF) (hG := hG))
    (h50 : lease.lessor.Attach.spec (GF := GF) (hG := hG))
    (h51 : lease.lessor.Detach.spec (GF := GF) (hG := hG))
    (h52 : lease.lessor.SetRangeDeleter.spec (GF := GF) (hG := hG))
    (h53 : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (h54 : lease.lessor.Grant.specDomain (GF := GF) (hG := hG))
    (h55 : lease.lessor.Checkpoint.spec (GF := GF) (hG := hG))
    (h56 : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (h57 : lease.lessor.Promote.spec (GF := GF) (hG := hG))
    (h58 : lease.lessor.Demote.spec (GF := GF) (hG := hG))
    (h59 : lease.lessor.ExpiredLeasesC.spec (GF := GF) (hG := hG))
    (h60 : backend.backend.ConcurrentReadTx.spec (GF := GF) (hG := hG))
    (h61 : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (h62 : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (h63 : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))
    (h64 : backend.backend.Size.spec (GF := GF) (hG := hG))
    (h65 : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (h66 : backend.concurrentReadTx.RLock.spec (GF := GF) (hG := hG))
    (h67 : backend.concurrentReadTx.RUnlock.spec (GF := GF) (hG := hG))
    (h68 : backend.concurrentReadTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (h69 : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (h70 : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (h71 : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (h72 : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (h73 : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (h74 : backend.batchTxBuffered.UnsafeSeqPut.spec (GF := GF) (hG := hG))
    (h75 : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (h76 : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (h77 : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (h78 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Propose.spec (GF := GF) (hG := hG))
    (h79 : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (h80 : EtcdServer.Leader.spec (GF := GF) (hG := hG))
    (h81 : EtcdServer.Term.spec (GF := GF) (hG := hG))
    (h82 : EtcdServer.ForceSnapshot.spec (GF := GF) (hG := hG))
    (h83 : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (h84 : EtcdServer.ClusterVersion.spec (GF := GF) (hG := hG))
    (h85 : MemoryStorage.Snapshot.spec (GF := GF) (hG := hG))
    (h86 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ApplyConfChange.spec (GF := GF) (hG := hG))
    -- (2026-10-30, the repair) the fresh `MemoryStorage`'s methods `StartNode`'s `bootStorage` runs
    -- (`srvMem_bootStorage`; until then `node.ApplyConfChange.dynamicSpec`)
    (h86d : MemoryStorage.InitialState.spec (GF := GF) (hG := hG))
    (h86e : MemoryStorage.LastIndex.spec (GF := GF) (hG := hG))
    (h86f : MemoryStorage.FirstIndex.spec (GF := GF) (hG := hG))
    (h86g : MemoryStorage.Term.spec (GF := GF) (hG := hG))
    (h86h : MemoryStorage.Entries.spec (GF := GF) (hG := hG))
    -- (D21 M2) the inbound path: raft's `Step` and reports, the server's `Process` and co.
    (h87 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr; node.Step.spec (GF := GF) (hG := hG))
    (h88 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReportUnreachable.spec (GF := GF) (hG := hG))
    (h89 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReportSnapshot.spec (GF := GF) (hG := hG))
    (h90 : EtcdServer.Process.spec (GF := GF) (hG := hG))
    (h91 : EtcdServer.IsIDRemoved.spec (GF := GF) (hG := hG))
    (h92 : EtcdServer.ReportUnreachable.spec (GF := GF) (hG := hG))
    (h93 : EtcdServer.ReportSnapshot.spec (GF := GF) (hG := hG))
    -- (leases T3, 2026-10-25) the backend's delete, for the lessor's in the store's contract
    (h94 : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    -- (the lease-revoke plan, 2026-10-31) the lessor's `Revoke`, for `isApplyLessor`'s clause
    (h95 : lease.lessor.Revoke.specDomain (GF := GF) (hG := hG))
    -- (2026-11-01, J8a-5) the alarm store's `Get` with no alarm, for the uber-applier's construction
    (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG))
    -- (R-D1, 2026-11-04) the error paths' `b.Close()` (until then `bootOk`'s `#Hclose`)
    (hBSC : bootstrappedServer.Close.spec (GF := GF) (hG := hG))
    -- (M2) the compacting store's backend contract's specs, and the compactor's run precondition's (the
    -- server's `Rev` and `Compact`, `CompactEnv.lean`); unconditional since the `cmp` removal's Stage B′
    (hLSR : backend.backend.LockForSafeRangeDelete.spec (GF := GF) (hG := hG))
    (hUSR : backend.backend.UnlockForSafeRangeDelete.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hCmpS : EtcdServer.Compact.spec (GF := GF) (hG := hG))
    -- (the import tiers, 2026-11-18) the node's start composed over raft's linked results
    (hNodeStart : raftNode_of_StartNode.law (GF := GF) (hG := hG))
    -- (keepfix (c), sub-goal 1; pending until the bootlaw merge) `bootstrap`'s contract's `srvTermPos`
    (hTermPos : srvTermPos_of_cluster.law (GF := GF))
    -- (cluster-writers, 2026-12-08) the cluster's remaining apply rows, proved (until then `bootOk`'s `Hisc`)
    (hClR : clusterRestLaw.spec (GF := GF) (hG := hG))
    -- (2026-12-11) `Members()` of the apply thread's members (the AddPeer loop; `members_wp_dir`)
    (hMem : membership.RaftCluster.Members.specMem (GF := GF) (hG := hG)) :
    NewServer.specGAtA (GF := GF) (hG := hG) := by
  intro cfg U γ id ctxs ρ E₀ N Φs γn dir γd m γl γa R HρRaft Hrule Hscum Hc0 Hch0 Hlog0 Hcbl Hmrb Hmto Hcb HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC HnmF Hrnc Hmtc Hdirs Hauthcfg Hlbc Hbco Hbcf Hbwb
  letI : MemStorReg GF := ⟨γ.reg⟩
  wp_start_folded
  iapply (NewServer.wp_proofGAtA_keeps h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h10d h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 hTP hKit h26 Hp Hr hsh hfresh hopen hrest hRS hRevOf hRevP hCR hSR h27 h28 h29 h31 h32 h33 h34 hLLC h35 h36 h37 hRCV h38 h39 h41 hPeerStop hRemoteStop h42 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84 h85 h86 h86d h86e h86f h86g h86h h87 h88 h89 h90 h91 h92 h93 h94 h95 hAG hBSC hLSR hUSR hUP hCmpS hNodeStart hTermPos hClR hMem
      cfg U γ id ctxs ρ E₀ N Φs γn dir γd m γl γa R HρRaft Hrule Hscum Hc0 Hch0 Hlog0 Hcbl Hmrb Hmto Hcb HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC HnmF Hrnc Hmtc Hdirs Hauthcfg Hlbc Hbco Hbcf Hbwb) $$ [Hpre]
  · iexact Hpre
  iintro !> %srv %err ⟨HR, Hpost⟩
  iapply HΦ
  iframe HR
  icases Hpost with (Hl | ⟨%He, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %Hq, #Hreg, Hkeep, Hstk, Hwb, Hbuilt, Hrest⟩)
  · ileft; iexact Hl
  iright
  isplitr
  · ipureintro; exact He
  iframe Htok
  iexists γA, ci, TM, E, γrn, b, γk, τ
  isplitr
  · ipureintro; exact Hq
  isplitr
  · iexact Hreg
  ihave Hst := srvKeepRowP_stop (GF := GF) γ id cfg.DataDir' cfg.DedicatedWALDir' γrn $$ Hkeep
  ihave Hbuilt := srvBuiltGK_unkeep (GF := GF) _ _ _ _ _ _ _ _ _ _ _ _ _ _ $$ [Hst Hbuilt]
  · iframe Hst Hbuilt
  iframe Hstk Hwb Hbuilt Hrest

/-- **`NewServer.specGAt` from `specGAtA`** (#50 F7 S2, P-A1): the auth names allocated first
(`srvAuthNamesFresh_alloc`), unused with auth off; the post's mode `.on γa` weakened to `∃ γa`. -/
theorem NewServer.wp_proofGAt
    (h0 : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (h1 : zap.Error.spec (GF := GF) (hG := hG))
    (h2 : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (h3 : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (h4 : v2stats.NewServerStats.spec (GF := GF) (hG := hG))
    (h5 : membership.RaftCluster.String.spec (GF := GF) (hG := hG))
    (h6 : v2stats.NewLeaderStats.spec (GF := GF) (hG := hG))
    (h7 : types.ID.String.spec (GF := GF) (hG := hG))
    (h8 : bootstrappedRaft.newRaftNode.spec (GF := GF) (hG := hG))
    -- (2026-10-27) the node API's node specs, at the cluster's storage model
    (h9 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr; node.Ready.spec (GF := GF) (hG := hG))
    (h10 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Advance.spec (GF := GF) (hG := hG))
    -- (2026-10-30, the repair) `node.Stop` (until then `node.Advance.dynamicSpec`)
    (h10d : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Stop.spec (GF := GF) (hG := hG))
    (h11 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr; node.Tick.spec (GF := GF) (hG := hG))
    (h12 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReadIndex.spec (GF := GF) (hG := hG))
    (h13 : types.URLs.StringSlice.spec (GF := GF) (hG := hG))
    (h14 : idutil.NewGenerator.spec (GF := GF) (hG := hG))
    (h15 : notify.NewNotifier.spec (GF := GF) (hG := hG))
    (h16 : addFeatureGateMetrics.spec (GF := GF) (hG := hG))
    (h17 : prometheus.GaugeVec.With.spec (GF := GF) (hG := hG))
    (h18 : membership.RaftCluster.SetVersionChangedNotifier.spec (GF := GF) (hG := hG))
    (h19 : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (h20 : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (h21 : EtcdServer.FeatureEnabled.spec (GF := GF) (hG := hG))
    (h22 : time.Duration.Seconds.spec (GF := GF) (hG := hG))
    (h23 : math.Ceil.spec (GF := GF) (hG := hG))
    (h24 : lease.NewLessor.specAt (GF := GF) (hG := hG))
    (hTP : authSrvTPBuiltH (GF := GF) (hG := hG))
    -- (step 6 of the auth-mode merge) what the uber-applier's contracts with auth on are built from
    (hKit : uberKitM (GF := GF) (hG := hG))
    (h26 : mvcc.api.New.spec (GF := GF) (hG := hG))
    -- (R6, 2026-11-07, the `lean` merge) mvcc's API laws the boot uses (the store over its
    -- storage, `BootStore.boot_storage`; the store invariant, `bootStore_holds`; the readers'
    -- census of the error paths, `stop_census`; the compactor's revision getter)
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hfresh : mvcc.api.mvccImage_fresh.law (GF := GF))
    (hopen : mvcc.api.etcdStorage_open.law (GF := GF))
    (hrest : mvcc.api.backendRest_open.law (GF := GF))
    (hRS : mvcc.api.mvccReaders_split.law (GF := GF))
    (hRevOf : mvcc.api.mvccRevTok_of.law (GF := GF))
    (hRevP : mvcc.api.mvccRevTok_persistent.law (GF := GF))
    (hCR : mvcc.api.mvccClosed_rest.law (GF := GF))
    (hSR : mvcc.api.mvccStorageFor_rest.law (GF := GF))
    (h27 : newCorruptionChecker.spec (GF := GF) (hG := hG))
    -- (#99 walx, 2026-12-19) `HashStorage()`'s two contracts (the bridge's `answerH`), at the thread bound the
    -- hash storage's read pool needs, which `NewServer`'s own `threadBound GF ≤ backend.rdPoolN` premise gives
    (h28 : ThreadBoundLe GF (2 ^ 30) → mvcc.api.watchableStore.HashStorage.answerH (GF := GF) (hG := hG))
    (h29 : schema.NewAuthBackend.spec (GF := GF) (hG := hG))
    (h31 : v3compactor.New.spec (GF := GF) (hG := hG))
    (h32 : EtcdServer.restoreAlarms.spec (GF := GF) (hG := hG))
    (h33 : EtcdServer.NewUberApplier.spec (GF := GF) (hG := hG))
    (h34 : EtcdServer.getTxPostLockInsideApplyHook.spec (GF := GF) (hG := hG))
    (hLLC : EtcdServer.loadLeaseClaim.spec (GF := GF) (hG := hG))
    (h35 : backend.backend.SetTxPostLockInsideApplyHook.spec (GF := GF) (hG := hG))
    (h36 : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG))
    (h37 : membership.RaftCluster.ID.spec (GF := GF) (hG := hG))
    -- (prove-ps2-bootstage1, 2026-11-23) the cluster's `Version()`, for `bootOk`'s former `Hclok`/`Hcvm`/`Hisc` rows
    (hRCV : membership.RaftCluster.Version.spec (GF := GF) (hG := hG))
    (h38 : rafthttp.Transport.Start.spec (GF := GF) (hG := hG))
    (h39 : rafthttp.Transport.AddRemote.spec (GF := GF) (hG := hG))
    (h41 : rafthttp.Transport.AddPeer.spec (GF := GF) (hG := hG))
    (hPeerStop : rafthttp.peer.stop.spec (GF := GF) (hG := hG))
    (hRemoteStop : rafthttp.remote.stop.spec (GF := GF) (hG := hG))
    (h42 : mvcc.api.watchableStore.Close.spec (GF := GF) (hG := hG))
    (h46 : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (h47 : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (h48 : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (h49 : lease.lessor.GetLease.spec (GF := GF) (hG := hG))
    (h50 : lease.lessor.Attach.spec (GF := GF) (hG := hG))
    (h51 : lease.lessor.Detach.spec (GF := GF) (hG := hG))
    (h52 : lease.lessor.SetRangeDeleter.spec (GF := GF) (hG := hG))
    (h53 : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (h54 : lease.lessor.Grant.specDomain (GF := GF) (hG := hG))
    (h55 : lease.lessor.Checkpoint.spec (GF := GF) (hG := hG))
    (h56 : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (h57 : lease.lessor.Promote.spec (GF := GF) (hG := hG))
    (h58 : lease.lessor.Demote.spec (GF := GF) (hG := hG))
    (h59 : lease.lessor.ExpiredLeasesC.spec (GF := GF) (hG := hG))
    (h60 : backend.backend.ConcurrentReadTx.spec (GF := GF) (hG := hG))
    (h61 : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (h62 : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (h63 : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))
    (h64 : backend.backend.Size.spec (GF := GF) (hG := hG))
    (h65 : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (h66 : backend.concurrentReadTx.RLock.spec (GF := GF) (hG := hG))
    (h67 : backend.concurrentReadTx.RUnlock.spec (GF := GF) (hG := hG))
    (h68 : backend.concurrentReadTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (h69 : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (h70 : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (h71 : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (h72 : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (h73 : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (h74 : backend.batchTxBuffered.UnsafeSeqPut.spec (GF := GF) (hG := hG))
    (h75 : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (h76 : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (h77 : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (h78 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Propose.spec (GF := GF) (hG := hG))
    (h79 : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (h80 : EtcdServer.Leader.spec (GF := GF) (hG := hG))
    (h81 : EtcdServer.Term.spec (GF := GF) (hG := hG))
    (h82 : EtcdServer.ForceSnapshot.spec (GF := GF) (hG := hG))
    (h83 : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (h84 : EtcdServer.ClusterVersion.spec (GF := GF) (hG := hG))
    (h85 : MemoryStorage.Snapshot.spec (GF := GF) (hG := hG))
    (h86 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ApplyConfChange.spec (GF := GF) (hG := hG))
    -- (2026-10-30, the repair) the fresh `MemoryStorage`'s methods `StartNode`'s `bootStorage` runs
    -- (`srvMem_bootStorage`; until then `node.ApplyConfChange.dynamicSpec`)
    (h86d : MemoryStorage.InitialState.spec (GF := GF) (hG := hG))
    (h86e : MemoryStorage.LastIndex.spec (GF := GF) (hG := hG))
    (h86f : MemoryStorage.FirstIndex.spec (GF := GF) (hG := hG))
    (h86g : MemoryStorage.Term.spec (GF := GF) (hG := hG))
    (h86h : MemoryStorage.Entries.spec (GF := GF) (hG := hG))
    -- (D21 M2) the inbound path: raft's `Step` and reports, the server's `Process` and co.
    (h87 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr; node.Step.spec (GF := GF) (hG := hG))
    (h88 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReportUnreachable.spec (GF := GF) (hG := hG))
    (h89 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReportSnapshot.spec (GF := GF) (hG := hG))
    (h90 : EtcdServer.Process.spec (GF := GF) (hG := hG))
    (h91 : EtcdServer.IsIDRemoved.spec (GF := GF) (hG := hG))
    (h92 : EtcdServer.ReportUnreachable.spec (GF := GF) (hG := hG))
    (h93 : EtcdServer.ReportSnapshot.spec (GF := GF) (hG := hG))
    -- (leases T3, 2026-10-25) the backend's delete, for the lessor's in the store's contract
    (h94 : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    -- (the lease-revoke plan, 2026-10-31) the lessor's `Revoke`, for `isApplyLessor`'s clause
    (h95 : lease.lessor.Revoke.specDomain (GF := GF) (hG := hG))
    -- (2026-11-01, J8a-5) the alarm store's `Get` with no alarm, for the uber-applier's construction
    (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG))
    -- (R-D1, 2026-11-04) the error paths' `b.Close()` (until then `bootOk`'s `#Hclose`)
    (hBSC : bootstrappedServer.Close.spec (GF := GF) (hG := hG))
    -- (M2) the compacting store's backend contract's specs, and the compactor's run precondition's (the
    -- server's `Rev` and `Compact`, `CompactEnv.lean`); unconditional since the `cmp` removal's Stage B′
    (hLSR : backend.backend.LockForSafeRangeDelete.spec (GF := GF) (hG := hG))
    (hUSR : backend.backend.UnlockForSafeRangeDelete.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hCmpS : EtcdServer.Compact.spec (GF := GF) (hG := hG))
    -- (the import tiers, 2026-11-18) the node's start composed over raft's linked results
    (hNodeStart : raftNode_of_StartNode.law (GF := GF) (hG := hG))
    -- (keepfix (c), sub-goal 1; pending until the bootlaw merge) `bootstrap`'s contract's `srvTermPos`
    (hTermPos : srvTermPos_of_cluster.law (GF := GF))
    -- (cluster-writers, 2026-12-08) the cluster's remaining apply rows, proved (until then `bootOk`'s `Hisc`)
    (hClR : clusterRestLaw.spec (GF := GF) (hG := hG))
    -- (2026-12-11) `Members()` of the apply thread's members (the AddPeer loop; `members_wp_dir`)
    (hMem : membership.RaftCluster.Members.specMem (GF := GF) (hG := hG)) :
    NewServer.specGAt (GF := GF) (hG := hG) := by
  intro cfg U γ id ctxs ρ E₀ N Φs γn dir γd m γl HρRaft Hrule Hscum Hc0 Hch0 Hlog0 Hcbl Hmrb Hmto Hcb HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC HnmF Hrnc Hmtc Hdirs Hauthcfg Hlbc Hbco Hbcf Hbwb
  letI : MemStorReg GF := ⟨γ.reg⟩
  wp_start_folded
  have hA : ⊢ |==> ∃ γa : auth.AuthNames, srvAuthNamesFresh (GF := GF) γa := srvAuthNamesFresh_alloc
  imod hA with ⟨%γa, Ha⟩
  iapply (NewServer.wp_proofGAtA h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h10d h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 hTP hKit h26 Hp Hr hsh hfresh hopen hrest hRS hRevOf hRevP hCR hSR h27 h28 h29 h31 h32 h33 h34 hLLC h35 h36 h37 hRCV h38 h39 h41 hPeerStop hRemoteStop h42 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84 h85 h86 h86d h86e h86f h86g h86h h87 h88 h89 h90 h91 h92 h93 h94 h95 hAG hBSC hLSR hUSR hUP hCmpS hNodeStart hTermPos hClR hMem
      cfg U γ id ctxs ρ E₀ N Φs γn dir γd m γl γa iprop(emp) HρRaft Hrule Hscum Hc0 Hch0 Hlog0 Hcbl Hmrb Hmto Hcb HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC HnmF Hrnc Hmtc Hdirs Hauthcfg Hlbc Hbco Hbcf Hbwb) $$ [Ha Hpre]
  · isplitl [Ha]
    · iexact Ha
    -- (2026-11-27) `bootstrap`'s contract at the empty frame
    icases Hpre with ⟨Hlslot', #Hpkg', Htok', #Hfg', #Hlcp', #Hboot', Htail⟩
    isplitl [Hlslot']; · iexact Hlslot'
    isplitr; · iexact Hpkg'
    isplitl [Htok']; · iexact Htok'
    isplitr; · iexact Hfg'
    isplitr; · iexact Hlcp'
    isplitr
    · iexact Hboot'
    isplitr; · iempintro
    iexact Htail
  iintro !> %srv %err ⟨-, Hpost⟩
  iapply HΦ
  icases Hpost with (Hl | ⟨%He, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %Hq, -, Hrest⟩)
  · ileft; iexact Hl
  iright
  isplitr
  · ipureintro; exact He
  iframe Htok
  iexists γA, ci, TM, E, γrn, b, γk, τ
  isplitr
  · ipureintro; exact ⟨Hq.1, ⟨γa, Hq.2.1⟩, Hq.2.2⟩
  iexact Hrest

set_option maxHeartbeats 0 in
/-- **`NewServer.specG` from `specGAt`** (F7 step 2): the lessor's slot allocated first (`lease.lessorSlot_alloc`),
at a fresh name. -/
theorem NewServer.wp_proofG
    (h0 : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (h1 : zap.Error.spec (GF := GF) (hG := hG))
    (h2 : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (h3 : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (h4 : v2stats.NewServerStats.spec (GF := GF) (hG := hG))
    (h5 : membership.RaftCluster.String.spec (GF := GF) (hG := hG))
    (h6 : v2stats.NewLeaderStats.spec (GF := GF) (hG := hG))
    (h7 : types.ID.String.spec (GF := GF) (hG := hG))
    (h8 : bootstrappedRaft.newRaftNode.spec (GF := GF) (hG := hG))
    -- (2026-10-27) the node API's node specs, at the cluster's storage model
    (h9 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr; node.Ready.spec (GF := GF) (hG := hG))
    (h10 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Advance.spec (GF := GF) (hG := hG))
    -- (2026-10-30, the repair) `node.Stop` (until then `node.Advance.dynamicSpec`)
    (h10d : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Stop.spec (GF := GF) (hG := hG))
    (h11 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr; node.Tick.spec (GF := GF) (hG := hG))
    (h12 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReadIndex.spec (GF := GF) (hG := hG))
    (h13 : types.URLs.StringSlice.spec (GF := GF) (hG := hG))
    (h14 : idutil.NewGenerator.spec (GF := GF) (hG := hG))
    (h15 : notify.NewNotifier.spec (GF := GF) (hG := hG))
    (h16 : addFeatureGateMetrics.spec (GF := GF) (hG := hG))
    (h17 : prometheus.GaugeVec.With.spec (GF := GF) (hG := hG))
    (h18 : membership.RaftCluster.SetVersionChangedNotifier.spec (GF := GF) (hG := hG))
    (h19 : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (h20 : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (h21 : EtcdServer.FeatureEnabled.spec (GF := GF) (hG := hG))
    (h22 : time.Duration.Seconds.spec (GF := GF) (hG := hG))
    (h23 : math.Ceil.spec (GF := GF) (hG := hG))
    (h24 : lease.NewLessor.specAt (GF := GF) (hG := hG))
    (hTP : authSrvTPBuiltH (GF := GF) (hG := hG))
    -- (step 6 of the auth-mode merge) what the uber-applier's contracts with auth on are built from
    (hKit : uberKitM (GF := GF) (hG := hG))
    (h26 : mvcc.api.New.spec (GF := GF) (hG := hG))
    -- (R6, 2026-11-07, the `lean` merge) mvcc's API laws the boot uses (the store over its
    -- storage, `BootStore.boot_storage`; the store invariant, `bootStore_holds`; the readers'
    -- census of the error paths, `stop_census`; the compactor's revision getter)
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hfresh : mvcc.api.mvccImage_fresh.law (GF := GF))
    (hopen : mvcc.api.etcdStorage_open.law (GF := GF))
    (hrest : mvcc.api.backendRest_open.law (GF := GF))
    (hRS : mvcc.api.mvccReaders_split.law (GF := GF))
    (hRevOf : mvcc.api.mvccRevTok_of.law (GF := GF))
    (hRevP : mvcc.api.mvccRevTok_persistent.law (GF := GF))
    (hCR : mvcc.api.mvccClosed_rest.law (GF := GF))
    (hSR : mvcc.api.mvccStorageFor_rest.law (GF := GF))
    (h27 : newCorruptionChecker.spec (GF := GF) (hG := hG))
    -- (#99 walx, 2026-12-19) `HashStorage()`'s two contracts (the bridge's `answerH`), at the thread bound the
    -- hash storage's read pool needs, which `NewServer`'s own `threadBound GF ≤ backend.rdPoolN` premise gives
    (h28 : ThreadBoundLe GF (2 ^ 30) → mvcc.api.watchableStore.HashStorage.answerH (GF := GF) (hG := hG))
    (h29 : schema.NewAuthBackend.spec (GF := GF) (hG := hG))
    (h31 : v3compactor.New.spec (GF := GF) (hG := hG))
    (h32 : EtcdServer.restoreAlarms.spec (GF := GF) (hG := hG))
    (h33 : EtcdServer.NewUberApplier.spec (GF := GF) (hG := hG))
    (h34 : EtcdServer.getTxPostLockInsideApplyHook.spec (GF := GF) (hG := hG))
    (hLLC : EtcdServer.loadLeaseClaim.spec (GF := GF) (hG := hG))
    (h35 : backend.backend.SetTxPostLockInsideApplyHook.spec (GF := GF) (hG := hG))
    (h36 : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG))
    (h37 : membership.RaftCluster.ID.spec (GF := GF) (hG := hG))
    -- (prove-ps2-bootstage1, 2026-11-23) the cluster's `Version()`, for `bootOk`'s former `Hclok`/`Hcvm`/`Hisc` rows
    (hRCV : membership.RaftCluster.Version.spec (GF := GF) (hG := hG))
    (h38 : rafthttp.Transport.Start.spec (GF := GF) (hG := hG))
    (h39 : rafthttp.Transport.AddRemote.spec (GF := GF) (hG := hG))
    (h41 : rafthttp.Transport.AddPeer.spec (GF := GF) (hG := hG))
    (hPeerStop : rafthttp.peer.stop.spec (GF := GF) (hG := hG))
    (hRemoteStop : rafthttp.remote.stop.spec (GF := GF) (hG := hG))
    (h42 : mvcc.api.watchableStore.Close.spec (GF := GF) (hG := hG))
    (h46 : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (h47 : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (h48 : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (h49 : lease.lessor.GetLease.spec (GF := GF) (hG := hG))
    (h50 : lease.lessor.Attach.spec (GF := GF) (hG := hG))
    (h51 : lease.lessor.Detach.spec (GF := GF) (hG := hG))
    (h52 : lease.lessor.SetRangeDeleter.spec (GF := GF) (hG := hG))
    (h53 : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (h54 : lease.lessor.Grant.specDomain (GF := GF) (hG := hG))
    (h55 : lease.lessor.Checkpoint.spec (GF := GF) (hG := hG))
    (h56 : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (h57 : lease.lessor.Promote.spec (GF := GF) (hG := hG))
    (h58 : lease.lessor.Demote.spec (GF := GF) (hG := hG))
    (h59 : lease.lessor.ExpiredLeasesC.spec (GF := GF) (hG := hG))
    (h60 : backend.backend.ConcurrentReadTx.spec (GF := GF) (hG := hG))
    (h61 : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (h62 : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (h63 : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))
    (h64 : backend.backend.Size.spec (GF := GF) (hG := hG))
    (h65 : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (h66 : backend.concurrentReadTx.RLock.spec (GF := GF) (hG := hG))
    (h67 : backend.concurrentReadTx.RUnlock.spec (GF := GF) (hG := hG))
    (h68 : backend.concurrentReadTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (h69 : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (h70 : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (h71 : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (h72 : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (h73 : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (h74 : backend.batchTxBuffered.UnsafeSeqPut.spec (GF := GF) (hG := hG))
    (h75 : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (h76 : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (h77 : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (h78 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.Propose.spec (GF := GF) (hG := hG))
    (h79 : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (h80 : EtcdServer.Leader.spec (GF := GF) (hG := hG))
    (h81 : EtcdServer.Term.spec (GF := GF) (hG := hG))
    (h82 : EtcdServer.ForceSnapshot.spec (GF := GF) (hG := hG))
    (h83 : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (h84 : EtcdServer.ClusterVersion.spec (GF := GF) (hG := hG))
    (h85 : MemoryStorage.Snapshot.spec (GF := GF) (hG := hG))
    (h86 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ApplyConfChange.spec (GF := GF) (hG := hG))
    -- (2026-10-30, the repair) the fresh `MemoryStorage`'s methods `StartNode`'s `bootStorage` runs
    -- (`srvMem_bootStorage`; until then `node.ApplyConfChange.dynamicSpec`)
    (h86d : MemoryStorage.InitialState.spec (GF := GF) (hG := hG))
    (h86e : MemoryStorage.LastIndex.spec (GF := GF) (hG := hG))
    (h86f : MemoryStorage.FirstIndex.spec (GF := GF) (hG := hG))
    (h86g : MemoryStorage.Term.spec (GF := GF) (hG := hG))
    (h86h : MemoryStorage.Entries.spec (GF := GF) (hG := hG))
    -- (D21 M2) the inbound path: raft's `Step` and reports, the server's `Process` and co.
    (h87 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr; node.Step.spec (GF := GF) (hG := hG))
    (h88 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReportUnreachable.spec (GF := GF) (hG := hG))
    (h89 : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      node.ReportSnapshot.spec (GF := GF) (hG := hG))
    (h90 : EtcdServer.Process.spec (GF := GF) (hG := hG))
    (h91 : EtcdServer.IsIDRemoved.spec (GF := GF) (hG := hG))
    (h92 : EtcdServer.ReportUnreachable.spec (GF := GF) (hG := hG))
    (h93 : EtcdServer.ReportSnapshot.spec (GF := GF) (hG := hG))
    -- (leases T3, 2026-10-25) the backend's delete, for the lessor's in the store's contract
    (h94 : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    -- (the lease-revoke plan, 2026-10-31) the lessor's `Revoke`, for `isApplyLessor`'s clause
    (h95 : lease.lessor.Revoke.specDomain (GF := GF) (hG := hG))
    -- (2026-11-01, J8a-5) the alarm store's `Get` with no alarm, for the uber-applier's construction
    (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG))
    -- (R-D1, 2026-11-04) the error paths' `b.Close()` (until then `bootOk`'s `#Hclose`)
    (hBSC : bootstrappedServer.Close.spec (GF := GF) (hG := hG))
    -- (M2) the compacting store's backend contract's specs, and the compactor's run precondition's (the
    -- server's `Rev` and `Compact`, `CompactEnv.lean`); unconditional since the `cmp` removal's Stage B′
    (hLSR : backend.backend.LockForSafeRangeDelete.spec (GF := GF) (hG := hG))
    (hUSR : backend.backend.UnlockForSafeRangeDelete.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hCmpS : EtcdServer.Compact.spec (GF := GF) (hG := hG))
    -- (the import tiers, 2026-11-18) the node's start composed over raft's linked results
    (hNodeStart : raftNode_of_StartNode.law (GF := GF) (hG := hG))
    -- (keepfix (c), sub-goal 1; pending until the bootlaw merge) `bootstrap`'s contract's `srvTermPos`
    (hTermPos : srvTermPos_of_cluster.law (GF := GF))
    -- (cluster-writers, 2026-12-08) the cluster's remaining apply rows, proved (until then `bootOk`'s `Hisc`)
    (hClR : clusterRestLaw.spec (GF := GF) (hG := hG))
    -- (2026-12-11) `Members()` of the apply thread's members (the AddPeer loop; `members_wp_dir`)
    (hMem : membership.RaftCluster.Members.specMem (GF := GF) (hG := hG)) :
    NewServer.specG (GF := GF) (hG := hG) := by
  intro cfg U γ id ctxs ρ E₀ N Φs γn dir γd m HρRaft Hrule Hscum Hc0 Hch0 Hlog0 Hcbl Hmrb Hmto Hcb HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC HnmF Hrnc Hmtc Hdirs Hauthcfg Hlbc Hbco Hbcf Hbwb
  letI : MemStorReg GF := ⟨γ.reg⟩
  wp_start_folded as Hpre
  -- at this section's instances (the WP's `fupd`), not `GooseGlobalGS`'s
  have hA : ⊢ |={⊤}=> ∃ γl : GName, ⌜γl ∉ ([] : List GName)⌝ ∗
      ghostMapAuth (GF := GF) γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl :=
    lease.lessorSlot_alloc (Gg := hG.goose_globalGS) ⊤ []
  imod hA with ⟨%γl, -, Hl, Hslot⟩
  wp_apply (NewServer.wp_proofGAt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h10d h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 hTP hKit h26 Hp Hr hsh hfresh hopen hrest hRS hRevOf hRevP hCR hSR h27 h28 h29 h31 h32 h33 h34 hLLC h35 h36 h37 hRCV h38 h39 h41 hPeerStop hRemoteStop h42 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84 h85 h86 h86d h86e h86f h86g h86h h87 h88 h89 h90 h91 h92 h93 h94 h95 hAG hBSC hLSR hUSR hUP hCmpS hNodeStart hTermPos hClR hMem
      cfg U γ id ctxs ρ E₀ N Φs γn dir γd m γl HρRaft Hrule Hscum Hc0 Hch0 Hlog0 Hcbl Hmrb Hmto Hcb HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC HnmF Hrnc Hmtc Hdirs Hauthcfg Hlbc Hbco Hbcf Hbwb) $$ [Hl Hslot Hpre]
    as %srv %err Hpost
  · isplitl [Hl Hslot]
    · ihave Hls : ghostMapAuth (GF := GF) γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl
          $$ [Hl Hslot]
      · isplitl [Hl]
        · iexact Hl
        iexact Hslot
      iexact Hls
    isplitr
    · iexact Hpkg
    iexact Hpre
  (try wp_auto)
  iapply HΦ
  icases Hpost with (Hl | ⟨%He, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %Hq, Hrest⟩)
  · ileft; iexact Hl
  iright
  isplitr
  · ipureintro; exact He
  iframe Htok
  iexists γA, ci, TM, E, γrn, b, γk, τ
  isplitr
  · ipureintro; exact ⟨Hq.1, Hq.2.1⟩
  iexact Hrest

end proof

end EtcdGrove
end Perennial
