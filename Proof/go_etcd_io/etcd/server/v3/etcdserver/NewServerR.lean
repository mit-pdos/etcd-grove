/-
`NewServer(cfg)` at a restart: `NewServer.wp_proofR`, the proof of `NewServer.specR`
(`Spec/go_etcd_io/etcd/server/v3/etcdserver/NewServer.lean`). Lean-first.

(Restart S6 B2, 2026-11-14, decided by etcd-grove-81: D1's fallback, `notes/decisions.md`, "Restart S6
B2") A separate proof, not a `SrvBoot` instance of `NewServer.wp_proofG`: the first-start proof's boot
steps (the bootstrap contract, the WAL, the node, the store, the snapshot directory, the apply rows) are
replaced by the restart's (`bootstrapRestartContract`, `wal.restartOk_start`, `raftNode_of_RestartNode`,
`boot_storageR`, the image's directory invariant and counter), and the tail follows `wp_proofG`'s. In
its own module: `NewServer.lean`'s compile has reached 80 GB. Proved with no `sorry` and linked
(`NewServer.wp_proofR`, `wp_NewServerR`), 2026-11-14. The auth store's kit is `hTP`'s (`authStoreKit` takes
the auth bucket at `authBoot` with auth off since restart S5's leftovers, 2026-11-14).
Follow-up: factor the shared tail of the two proofs.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVChainAt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RootTok
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRawBoot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyThreadQ
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaReadAnyBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__loadLeaseClaim
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClusterLaws
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.clusterRestLaw
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.KVBuild
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerShared
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuiltRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRFacts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootClusterImage
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServerR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRAt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkClose
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NodeStartLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashSteps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Proof.go_etcd_io.etcd.server.v3.storage.SnapHeld
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartImg
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopCensus
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopReadFacts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageNonEmpty
public import Proof.go_etcd_io.raft.v3.DurableLogView
import Perennial.Golang.Theory.FloatRound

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

-- (copied from `NewServer.lean`: private there)
/-- (AR-10 graceful, 2026-12-04) **(B4) a WAL base at index 0 has term 0**: raft's durable log view puts the
durable state's base at the end of a full log (`FullOk`), so at index 0 it is `base0`, and the records' base, at
or above the durable base, has the durable log's term there (`StorageHoldsHF`). -/
private theorem baseTerm0_of_full {S : RaftState} {σ : StorContents} {fp : List EntryM}
    (hf : FullOk S.base fp) (hs : StorageHoldsHF S σ) (h0 : σ.b = 0) : σ.base.term' = W64 0 := by
  obtain ⟨hle, ht, -⟩ := hs
  obtain ⟨hlen, -, hlast⟩ := hf
  have hσ : uint.Z σ.base.index' = 0 := by unfold StorContents.b at h0; word
  have hS : uint.Z S.base.index' = 0 := by have := uint_Z_nonneg S.base.index'; omega
  have hfp : fp = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hfp
  simp only [plogLast, List.getLast?_nil] at hlast
  unfold plogTermAt at ht
  rw [hσ, hS] at ht
  simp at ht
  rw [← ht, ← hlast]; rfl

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

/-- (R8) `n` of the store's reader tokens are `n` single ones (`mvccReaders_split.law`). -/
private theorem mvccReaders_rep (hRS : mvcc.api.mvccReaders_split.law (GF := GF))
    (γ : mvcc.api.MvccName) :
    ∀ n, mvcc.api.mvccReaders (GF := GF) γ n ⊢
      [∗list] _x ∈ List.replicate n (), mvcc.api.mvccReaders γ 1
  | 0 => by
    rw [List.replicate_zero]
    iintro -
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | n + 1 => by
    iintro H
    icases (hRS γ n 1).1 $$ H with ⟨H, H1⟩
    ihave Hs := mvccReaders_rep hRS γ n $$ H
    iapply rep_cons1 _ _ $$ Hs H1

/-- `a` copies of `P` are `b`, at `a = b` (the premise after the copies, so that `a` is known when
it is proved). -/
private theorem rep_cast (P : IProp GF) (a b : Nat) :
    ⊢ ([∗list] _x ∈ List.replicate a (), P) -∗ ⌜a = b⌝ -∗ [∗list] _x ∈ List.replicate b (), P := by
  iintro H %h
  subst h
  iexact H

set_option linter.unusedVariables false in
set_option maxRecDepth 100000 in
set_option pp.maxSteps 200000 in
set_option maxHeartbeats 0 in
/-- **`NewServer(cfg)` at a restart** (`NewServer.specR`), over `wp_proofG`'s callee specs at auth
off and no compaction (the restart's scope); (D6 T4, 2026-11-24) stated at `bootstrap`'s contract at the
image (`NewServer.specRAt`), which both the graceful and the crash contract give. -/
theorem NewServer.wp_proofRG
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
    -- (M6b-1 step 4, 2026-12-10) the store's persistent `Rev` right, which a compactor's calls borrow (`srvCompactR`)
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
    -- (M6b-1 step 4, 2026-12-10) the compactor's run precondition's `Compact` (`compactableOk_server_mode`)
    (hCmpS : EtcdServer.Compact.spec (GF := GF) (hG := hG))
    -- (cluster-writers, 2026-12-08) the cluster's remaining apply rows, proved (until then `bootOk`'s `Hisc`)
    (hClR : clusterRestLaw.spec (GF := GF) (hG := hG))
    -- (2026-12-11) `Members()` of the apply thread's members (the AddPeer loop; `members_wp_dir`)
    (hMem : membership.RaftCluster.Members.specMem (GF := GF) (hG := hG)) :
    NewServer.specRAt (GF := GF) (hG := hG) := by
  haveI := Hp.1
  intro cfg U γ id ρ ρo E₀ N Φs γn dir m S σ i₀ A₀ D₀ mb₀ M γl γa HρRaft HrN Hrule Hnsm Hc0 Hch0 Hau Hlmr Hlog0 Hcbl
    Hmrb Hmto Hcb HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC HnmF Hrnc Hmtc Hdirs Hauthcfg Hlbc Hbco Hfnc
    Hdwd Hbwb
  have Hslg : ∃ m' : lease.Mode, lease.runCfg (GF := GF) ρ.rd.kv.lm m' := ⟨m, lease.bootCfg_run Hlbc⟩
  -- (m5a) the lease premise at the deployment's auth setting (`Hau`), the lessor's grant guard's key
  have HlbcOn : lease.bootCfg (GF := GF) ρ.rd.kv.lm m ρ.rd.kv.au := by rw [Hau]; exact Hlbc
  replace Hbnd : threadBound GF ≤ 2 ^ 28 := Hbnd
  -- (srvloops2, 2026-11-21) `tickMu`'s pool of reader slots (the installer's)
  have HtickB : threadBound GF ≤ 2 ^ 29 := by omega
  -- the stopped names' raft names the restarted ones (`restartNames`)
  have Hρo : ρo.rd.raft = ⟨γ, [], W64 0⟩ := by rw [← HrN.1]; exact HρRaft
  letI : MemStorReg GF := ⟨γ.reg⟩
  wp_start
  imod machineClockLb_min with #Hmclk
  iNamed Hpre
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
  wp_auto_lc 1
  wp_apply wp_with_defer as %defer defer
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  -- the stopped member's image
  iunfold srvDiskImageAt at Himg
  icases Himg with ⟨Hvac, HrS, %Himr, #HA, %Himp, ⟨%u₀, #Hmvi⟩, #Hpair, %Hbl, #Hconf, %Hcsm, Hwsi, Hrauth, HMc,
    Hfiles, HrDirs0, Hsdimg⟩
  -- (R3-34, 2026-11-29) the image's snapshot row (`snapRowB2`): the WAL's snapshot at or below the backend's
  -- index (`Hsb`), or above it with its `.snap.db` saved (the `.snap.db` recovery)
  icases Hsdimg with ⟨%γd, %γt, %ct₀, %Hsloc, Hrow, #Hsd0, Hdf0, Hall0, Hγt⟩
  -- (F1 option 2, 2026-12-04) the handle, the prefix's (a crash image's) or the open one (a graceful stop's), lent to
  -- `bootstrap`, which gives the open one back; its bare one for the `.snap.db` recovery's take
  -- (row 6b-2, 2026-12-19) a graceful image's: the open handle and the defragmentation names, lent to `bootstrap`
  -- (`g = true`) and given back for the stop slot
  ihave #Hsdir := snapDirInvH_bare _ _ _ _ $$ Hsd0
  iunfold snapRowB2 at Hrow
  -- (bkarea, 2026-11-22) the data directory shorter than `2^60` bytes (`srvSnapRO`'s)
  -- (row 3, 2026-11-28) the files' history, which the restart contract passes through; (item 3) its
  -- dangling snapshot records valid (`walDanglingValid`), for the restart's invariant
  -- (AR-10 graceful rows, 2026-12-03) at a named WAL area `aw`, with the area's share (lent to `bootstrap`)
  icases Hfiles with ⟨%Hs, %aw, Hfiles, Hiarea, #Hdang⟩
  icases srvFilesRA_pure _ _ _ _ _ aw ((srvFilesCH_dataDir_len _ _ _ _ _).trans sep_elim_left) $$ Hfiles with
    ⟨Hfiles, %Hddl⟩
  -- (item 2, 2026-11-28) its indices within raft's room, for the restart's handover
  icases srvFilesRA_pure _ _ _ _ _ aw ((srvFilesCH_idxLe _ _ _ _ _).trans sep_elim_right) $$ Hfiles with
    ⟨Hfiles, %Hidx⟩
  -- (row 3, 2026-11-29) its read's commit within its last index, for the restart's handover
  icases srvFilesRA_pure _ _ _ _ _ aw ((srvFilesCH_commitLe _ _ _ _ _).trans sep_elim_right) $$ Hfiles with
    ⟨Hfiles, %Hcle⟩
  -- (R3-38, review F1) its saved commits monotone, for the restart's handover
  icases srvFilesRA_pure _ _ _ _ _ aw ((srvFilesCH_commitMono _ _ _ _ _).trans sep_elim_right) $$ Hfiles with
    ⟨Hfiles, %Hcmono⟩
  -- (2026-12-12, ledger "SnapPos carried at rest by `walFilesFactsC`") every snapshot record above index 0, for the
  -- restart's handover
  icases srvFilesRA_snapPos _ _ _ _ _ aw $$ Hfiles with ⟨Hfiles, %Hsp⟩
  rw [Hρo] at Himp
  ihave #HA0 : srvRLogLb ⟨γ, [], W64 0⟩ A₀ $$ []
  · rw [← Hρo]; iexact HA
  obtain ⟨Hiz, Himg, Hist, Hclm⟩ := Himp
  simp only [List.nil_append] at Himg Hclm
  have HiA : uint.nat i₀ = A₀.length := by simp at Hiz; word
  icases wal.stopImage_readFacts _ _ _ _ $$ Hwsi with ⟨Hwsi, %Hwrf⟩
  icases wal.stopImage_elim _ _ _ _ $$ Hwsi with ⟨%Hsw, #Hcert, ⟨%l', #Hl', %Hl'b, %Hag⟩⟩
  ihave #HkvI : kvInv ρ.rd.raft ρ.rd.kv $$ []
  · iexact Hkvinv
  -- (A-1, 2026-11-28) raft's `TermPos` of the durable state, in the server's cluster (non-empty boot log)
  icases srvRaftLogInv_bootLen_pos _ $$ Hsrl with %Hbp
  icases raftState_termPos γ.cl _ S (by rw [HρRaft] at Hbp; exact Hbp) $$ HrS with ⟨HrS, %Htp⟩
  -- (A-1) the records' hard state has a non-zero term at a non-zero index at or below the commit:
  -- `σ.commit ≤ S.commit` (`StorageHoldsHF`), `σ.hs.Term' = S.term`, raft's `TermPos` of `S`
  have Hterm : ∀ k : w64, uint.nat k ≤ σ.commit → uint.nat k = 0 ∨ σ.hs.Term' ≠ W64 0 := by
    intro k hk
    by_cases hi : uint.nat k = 0
    · exact Or.inl hi
    · right
      obtain ⟨-, -, -, hT, -, -, hSc, -⟩ := Hsw.1
      have h1 := Htp (by word)
      rw [hT]; intro h0; rw [h0] at h1; revert h1; word
  -- (AR-10 graceful, 2026-12-04) the graceful contract's antecedents from the cluster: its bootstrap log the server's
  -- and not empty, its committed terms positive (`srvTermPos`), and (B4) a WAL base at index 0 of term 0 (raft's
  -- durable log view at the durable state `S`, `baseTerm0_of_full`)
  ihave #HsrlG : srvRaftLogInv ⟨γ, [], W64 0⟩ $$ []
  · rw [← HρRaft]; iexact Hsrl
  ihave #HtpC : srvTermPos γ.cl $$ []
  · iapply (srvRaftLogInv_termPos srvTermPos_of_cluster_holds ⟨γ, [], W64 0⟩) $$ HsrlG
  ihave #HclG := HsrlG
  iunfold srvRaftLogInv at HclG
  icases HclG with ⟨-, #HclG, -⟩
  iunfold srvClusterOk at HclG
  icases HclG with ⟨#HisC, -, -, -, -, -, -, -, %HbLenG, -⟩
  have HbLen' : γ.cl.bootLen = γ.boot.length := HbLenG
  have Hbp' : 0 < γ.cl.bootLen := by have h := Hbp; rw [HρRaft] at h; exact h
  imod raftState_logView γ.cl _ S _ $$ [HisC HrS] with ⟨HrS, %fp, %Hfp, -, #HcLogS⟩
  · iframe HisC HrS
  have HB4 : σ.b = 0 → σ.base.term' = W64 0 := baseTerm0_of_full Hfp.1 Hsw.1
  -- (I-W; ledger 5fcb33bfa0e, option (b)) the records' read committed where raft's durable state is
  have HrcS : ReadCmt σ (strip ((fp ++ S.ents).take (uint.nat S.commit))) := ReadCmt.of_holds Hsw.1 Hfp.1 Hfp.2.2
  clear Hfp
  -- `bootstrap`'s restart contract at the image (D6 T4: its instance, `bootstrapAtR`)
  ihave #Hboot' := HbootR
  iunfold bootstrapAtR at Hboot'
  icases Hboot' with ⟨#Hboot1, #Hboot2⟩
  -- (R3-34 S2, 2026-11-29) the call of `bootstrap`, in both cases of the snapshot row, as one triple whose
  -- post is the restarted image at its witnesses (`i₀ A₀ D₀ mb₀ ct₀ u₀`): the image's (its first case,
  -- `bootstrap` keeps the backend file) or the snapshot file's (the second, the `.snap.db` recovery: the
  -- revived WAL snapshot's file, at its index `j = σ.b`, a longer committed log `A'`)
  -- (d6 round (B) B2, part 1) at the server's link `srvLink γ ρ.lw`, half the fresh late slot as its boot part
  iunfold srvLateFresh at Hlw
  ihave ⟨HlwB, HlwK⟩ := dghostVar_halves ρ.lw (none : Option SrvLate) $$ Hlw
  ihave Hbc : iprop(∀ Φ, (zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ bootCfgRO cfg U ∗ threadTok ∗
        dghostVar ρ.lw (DFrac.own (1 : Qp).half) (none : Option SrvLate)) -∗
      ▷ (∀ (b : Loc) (err : GoInterface), threadTok ∗ (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
        ∃ (i' : w64) (A' : List EntryModel) (D' : backend.Data) (mb' : Membership) (ct' : Nat) (u' : Bool),
          ⌜σ.b ≤ uint.nat i' ∧ uint.nat i' ≤ σ.commit ∧ γ.cl.bootLen ≤ uint.nat i' ∧
            uint.nat i' = A'.length ∧ imageRestAt ρo.rd.kv γ.boot i' A' D' ∧
            imageStOk (kvModel ρo.rd.kv A') (crevOf ρo.rd.kv A') ∧
            (∀ cs, v3ConfStateIs D' cs → confStateIs cs mb') ∧ ct' ≤ uint.nat i' + 1 ∧
            (∀ f, ((restModel (W64 0) γ.boot A').mem.lookup f).map apply.MemberM.peerURLs =
              ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
            ((A', D') = (A₀, D₀) ∨ (A₀ <+: A' ∧ A₀.length < A'.length)) ∧
            -- (claim tie step 4, A3) the image's claim key's number the claim of its log (`dbImage`'s)
            (claimNum (backend.dget D' go_etcd_io.etcd.server.v3.storage.schema.metaName
              go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρo.rd.kv A' ∧ mvcc.svKeyOk D')⌝ ∗
          srvRLogLb ⟨γ, [], W64 0⟩ A' ∗
          mvcc.api.mvccImage D' (kvModel ρo.rd.kv A') (crevOf ρo.rd.kv A') u' ∗
          (⌜i' = W64 0⌝ ∨ srvCIPair γ.cl i' (metaTermOf D')) ∗
          confAt γ.cl (uint.nat i') mb' ∗
          monoNatAuthOwn γt 1 ct' ∗ memStorCells M ∗
          snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
            (fun j => monoNatLbOwn γt (uint.nat j + 1)) ∗ snapDirAll γd ∗
          snap.defragTmpOwn (config.snapDirOf cfg.DataDir') ∗
          bootOkR cfg γ id N dir σ Hs i' A' D' M b (Lk := srvLink γ ρ.lw) (rd := !ρ.rd.kv.au)) -∗ Φ (PairV #b #err)) -∗
      WP (App (Val (@! bootstrap)) (Val #cfg)) {{ Φ }}) $$ [Hrow Hrauth HMc Hfiles Hiarea HrDirs0 Hγt Hlc1 Hdf0 Hall0]
  · iintro %Φ ⟨Hz, Hf, Hv, Hcr, Htk, HlwB⟩ HΦ
    icases Hrow with (%Hrow | Hrow)
    · -- the first case: the WAL's snapshot at or below the backend's index; the image restarts as it is
      obtain ⟨Hsb, Hct⟩ := Hrow
      -- the contract's antecedents: the cluster version (`restart_clusterVerLogOk`) and the members'
      -- peer URLs at `A₀` the boot log's (clause (G), `restart_peerURLs`)
      imod restart_clusterVerLogOk ρ.rd.raft ρ.rd.kv A₀ (by rw [HρRaft]) $$ HkvI Hsrl [] with %Hcvl
      · rw [HρRaft]; iexact HA0
      rw [HρRaft] at Hcvl
      simp only [List.nil_append] at Hcvl
      imod restart_peerURLs ρ.rd.raft ρ.rd.kv A₀ (by rw [HρRaft]) $$ HkvI Hsrl [] with %Hpurl
      · rw [HρRaft]; iexact HA0
      rw [HρRaft] at Hpurl
      -- (#84 (ii), 2026-12-05) and its members voters (`restart_voters`)
      imod restart_voters ρ.rd.raft ρ.rd.kv A₀ (by rw [HρRaft]) $$ HkvI Hsrl [] with %Hvot
      · rw [HρRaft]; iexact HA0
      rw [HρRaft] at Hvot
      -- (F12, 2026-12-10, #84 7579604207) the rest model's buckets at `A₀` an image of its members
      -- (`restart_clusterImageOk`: `A₀` is the committed log from the start, past the boot log)
      imod restart_clusterImageOk ⟨γ, [], W64 0⟩ A₀ rfl Hcvl $$ [HsrlG HA0] with %Hcio
      · iframe HsrlG HA0
      have HbA0 : γ.boot.length ≤ A₀.length := by rw [← HiA, ← HbLen']; exact Hbl
      simp only at Hcio
      rw [Nat.min_eq_right HbA0, restModelAt_full _ _ _ _ (Nat.le_refl _)] at Hcio
      ihave Hc1 := Hboot1 $$ %Hs %aw %γd %γt %ct₀ %(srvLink γ ρ.lw) %(fun _ => iprop(True)) %(!ρ.rd.kv.au) %true %(iprop(emp) : IProp GF) [] [] [] []
      · ipureintro
        exact ⟨Hsb, Hsw.2, Hwrf, Nat.le_trans Hbl Hsw.2, HB4, Hbl, Hbp', HbLen', Hbco, Hfnc, Hdwd, Hdisk.1, Hdisk.2,
          Hbwb, Hpurl, Hvot, ⟨Hcvl, Hcio⟩, Hterm i₀ Hsw.2, Hbnd⟩
      · ipureintro; rw [Hau]; rfl
      · iexists ρo.rd.kv, A₀, u₀
        iframe Hmvi
        ipureintro; exact ⟨Himr.2, Himg, Hist, Hclm.2⟩
      · iexact Hpair
      iapply Hc1 $$ [Hz Hf Hv Hcr Hrauth HMc Hfiles Hiarea HrDirs0 Hγt Htk Hdf0 Hall0 HlwB]
      · rw [srvLink_B]
        -- (row 6b-2) the graceful arm (`g = true`): the open handle and the names
        ihave Harm := snapDirArm_grace (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
          (fun j => monoNatLbOwn γt (uint.nat j + 1)) (iprop(emp) : IProp GF)
          (snap.defragTmpOwn (config.snapDirOf cfg.DataDir')) $$ [Hdf0 Hall0]
        · iframe Hdf0 Hall0; iExactEq Hsd0; rfl
        iframe
        isplitr
        · iexact HtpC
        isplitr
        · ipureintro; first | exact ⟨Hsloc, Hct⟩ | exact Hsloc
        try (ipureintro; exact Hct)
        try (iapply snapDirArm_grace; iframe Hdf0 Hall0; iExactEq Hsd0; rfl)
        try (iintro %_; itrivial)
      inext
      iintro %b %err ⟨Htk, Hb⟩
      iapply HΦ
      iframe Htk
      icases Hb with (%Herr | ⟨%Herr, Hb, HMc, Hγt, #Hsdo, Hall, Harm⟩)
      · ileft; ipureintro; exact Herr
      icases Harm with (⟨%hg, -⟩ | ⟨-, Hdf⟩)
      · cases hg
      iright
      isplitr
      · ipureintro; exact Herr
      iexists i₀, A₀, D₀, mb₀, ct₀, u₀
      iframe HA0 Hmvi Hpair Hconf Hγt HMc Hb Hsdo Hall Hdf
      ipureintro
      -- (claim tie A3 G2(a)) the stopped image's claim, `srvDiskImageAt`'s
      exact ⟨Hsb, Hsw.2, Hbl, HiA, Himg, Hist, Hcsm, Hct, Hpurl, Or.inl rfl, Hclm⟩
    · -- the second case: the WAL's snapshot `j = σ.b` above the backend's index, its `.snap.db` saved
      icases Hrow with ⟨%j, %Hj, #Hsv, Hcf⟩
      -- the snapshot's file, sealed with the counter at `j + 1` (`storage.snapHeld`; AR-7: never opened
      -- here, the contract's `OpenSnapshotBackend` opens it): out of the directory (`snapDir_take`, the
      -- counter raised to `j + 1`), or, the install having taken it before the stop or crash, given back
      -- by the row as a plain file, sealed here (`snapHeld_intro`) with the counter, already at `j + 1`
      ihave Hft : iprop(|NC={⊤}=> monoNatAuthOwn γt 1 (uint.nat j + 1) ∗ ∃ Ds : backend.Data,
          storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Ds iprop(True) ∗
          □ srvImageM γ j Ds) $$ [Hcf Hγt Hlc1]
      · iintro Hnc
        icases Hcf with (%Hcle' | ⟨%Hceq, %Ds, Hfa, #HimgS⟩)
        · ihave #Hsdir' : snapDirInvB (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
              (snapRmM γt) $$ []
          · iExactEq Hsdir; rfl
          ihave Htake := snapRmM_take (GF := GF) γt j ct₀ (by omega)
          icases Htake with ⟨Hno, Hup⟩
          imod snapDir_takeQ (config.snapDirOf cfg.DataDir') γd (srvImageM γ) (snapRmM γt) j
              (monoNatAuthOwn γt 1 ct₀) iprop(True) (monoNatAuthOwn γt 1 (uint.nat j + 1))
              $$ Hlc1 Hsdir' Hsv Hγt Hno [Hup] Hnc with ⟨Hnc, Hγt, %Ds, Hheld, #HimgS⟩
          · iintro HR
            imod Hup $$ HR with ⟨HQ, #Hrm⟩
            imodintro
            isplitr
            · itrivial
            iframe HQ Hrm
          imodintro
          iframe Hnc Hγt
          iexists Ds
          iframe Hheld HimgS
        · imodintro
          iframe Hnc
          isplitl [Hγt]
          · rw [Hj.1, ← Hceq]
            iexact Hγt
          iexists Ds
          iframe HimgS
          iapply storage.snapHeld_intro
          isplitl [Hfa]
          · iexact Hfa
          itrivial
      iapply (wp_ncfupd _ _ rfl)
      iintro Hnc
      imod Hft $$ Hnc with ⟨Hnc, Hγt, %Ds, Hfa, #HimgS⟩
      imodintro
      iframe Hnc
      -- its image certificate, at the KV names' start values (no-mode N3 m5a: every server's, the auth applier's)
      ihave #HimgS' : srvImageOn γ j Ds $$ []
      · rw [← srvImageM_on]; iexact HimgS
      iunfold srvImageOn at HimgS'
      icases HimgS' with ⟨⟨%γk, %Hγk, #Hdb⟩, #HpairS⟩
      have h0 : γk.c0 = ρo.rd.kv.c0 := by rw [Hγk.1, Himr.2]
      have h1 : γk.ch0 = ρo.rd.kv.ch0 := by rw [Hγk.2.1, HrN.2.1.2.2.1, Hch0]
      have h2 : γk.log0 = ρo.rd.kv.log0 := by rw [Hγk.2.2.1, HrN.2.1.2.2.2.1, Hlog0]
      -- (#90 pg64) the certificate's minimum lease TTL the cluster's, the member's (`kvInv_mt`)
      ihave %HmtK := kvInv_mt ρ.rd.raft ρ.rd.kv $$ HkvI
      have h3 : γk.lt.mt = ρo.rd.kv.lt.mt := by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht, -⟩ := HrN.2.1
        rw [Hγk.2.2.2, ht, HmtK, HρRaft]
      ihave #Hdb' := dbImageOn_kv_congr (γk' := ρo.rd.kv) h0 h1 h2 h3 $$ Hdb
      iunfold dbImageOn at Hdb'
      icases Hdb' with ⟨%A', %u', #HA', %HimS, #HmviS⟩
      simp only [List.nil_append] at HimS
      obtain ⟨HjA, HimgJ, HstJ, HclJ⟩ := HimS
      -- (no-mode N3 m5a) the snapshot's auth state the start's: the deployment never enables auth
      -- (`kvAuth_st0_of_lb`, at `au = false`), so the image is at `imageRestAt`'s body
      imod kvAuth_st0_of_lb ρ.rd.raft ρ.rd.kv A' Hau $$ HkvI Hsrl [] with %HauA
      · rw [HρRaft]; iexact HA'
      have HauA' : kvAuth ρo.rd.kv A' = srvAuthSt0 := by
        rw [← HauA]; simp only [kvAuth, kvFold, HrN.2.1.2.1, HrN.2.1.2.2.1, HrN.2.1.2.2.2.1]
      replace HimgJ := imageRestAt_of_on HimgJ HauA'
      have HjA' : uint.nat j = A'.length := by simp at HjA; word
      -- the snapshot's log extends the image's: both committed, and `|A₀| = i₀ < σ.b = j = |A'|`
      ihave %Hpfx := srvRLogLb_prefix ⟨γ, [], W64 0⟩ A₀ A' $$ [HA0 HA']
      · iframe HA0 HA'
      have HAA : A₀ <+: A' ∧ A₀.length < A'.length := by
        have hl : A₀.length < A'.length := by omega
        refine ⟨?_, hl⟩
        rcases Hpfx with h | h
        · exact h
        · have := h.length_le; omega
      -- its configuration point (`restart_imageConf`, the stop's lemma at the snapshot file)
      ihave #Hsrl0 : srvRaftLogInv ⟨γ, [], W64 0⟩ $$ []
      · rw [← HρRaft]; iexact Hsrl
      ihave #Hcl0 := Hsrl0
      iunfold srvRaftLogInv at Hcl0
      icases Hcl0 with ⟨-, #Hcl0, -⟩
      iunfold srvClusterOk at Hcl0
      icases Hcl0 with ⟨-, -, -, -, -, -, -, -, %HbL, -⟩
      have Hboot0 : (⟨γ, [], W64 0⟩ : ServerRaftNames).raft.boot.length ≤ A'.length := by
        simp only at HbL ⊢; omega
      imod restart_imageConf ⟨γ, [], W64 0⟩ ρo.rd.kv A' Ds j rfl HjA' Himr.2 Hboot0
          (by simp only [List.nil_append]; exact HimgJ) $$ [Hsrl0 HA'] with ⟨#HconfJ, %HcsJ⟩
      · iframe Hsrl0 HA'
      -- the contract's antecedents at the snapshot's log `A'`
      imod restart_clusterVerLogOk ρ.rd.raft ρ.rd.kv A' (by rw [HρRaft]) $$ HkvI Hsrl [] with %HcvlJ
      · rw [HρRaft]; iexact HA'
      rw [HρRaft] at HcvlJ
      simp only [List.nil_append] at HcvlJ
      imod restart_peerURLs ρ.rd.raft ρ.rd.kv A' (by rw [HρRaft]) $$ HkvI Hsrl [] with %HpurlJ
      · rw [HρRaft]; iexact HA'
      rw [HρRaft] at HpurlJ
      imod restart_voters ρ.rd.raft ρ.rd.kv A' (by rw [HρRaft]) $$ HkvI Hsrl [] with %HvotJ
      · rw [HρRaft]; iexact HA'
      rw [HρRaft] at HvotJ
      -- (F12, 2026-12-10) the rest model's buckets at `A'` an image of its members
      imod restart_clusterImageOk ⟨γ, [], W64 0⟩ A' rfl HcvlJ $$ [Hsrl0 HA'] with %HcioJ
      · iframe Hsrl0 HA'
      simp only at HcioJ Hboot0
      rw [Nat.min_eq_right Hboot0, restModelAt_full _ _ _ _ (Nat.le_refl _)] at HcioJ
      have Hjc : uint.nat j ≤ σ.commit := by rw [Hj.1]; exact Hwrf.2.2.1
      ihave Hc2 := Hboot2 $$ %Hs %j %A' %Ds %(iprop(True) : IProp GF) %aw %γd %γt %(uint.nat j + 1) %(srvLink γ ρ.lw)
        %(fun _ => iprop(True)) %(!ρ.rd.kv.au) %true %(iprop(emp) : IProp GF) [] [] [] [] []
      · ipureintro
        exact ⟨Hj.2, Hj.1, ⟨imageRestAt_metaIs Himg, Hclm.2⟩, Hwrf, by omega, HbLen', by have := Hj.2; omega, HB4, Hbco, Hfnc,
          Hdwd, Hdisk.1, Hdisk.2, Hbwb, HpurlJ, HvotJ, ⟨HcvlJ, HcioJ⟩, Hterm j Hjc, imageRestAt_ne_empty Himg, Hbnd⟩
      · ipureintro; rw [Hau]; rfl
      · iexact Hpair
      · iexists ρo.rd.kv, A', u'
        iframe HmviS
        ipureintro; exact ⟨Himr.2, HimgJ, HstJ, HclJ.2⟩
      · iexact HpairS
      iapply Hc2 $$ [Hz Hf Hv Hcr Hrauth HMc Hfiles Hiarea HrDirs0 Hfa Hγt Htk Hdf0 Hall0 HlwB]
      · rw [srvLink_B]
        -- (row 6b-2) the graceful arm (`g = true`): the open handle and the names
        ihave Harm := snapDirArm_grace (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
          (fun j => monoNatLbOwn γt (uint.nat j + 1)) (iprop(emp) : IProp GF)
          (snap.defragTmpOwn (config.snapDirOf cfg.DataDir')) $$ [Hdf0 Hall0]
        · iframe Hdf0 Hall0; iExactEq Hsd0; rfl
        iframe
        isplitr
        · iexact HtpC
        isplitr
        · ipureintro; first | exact ⟨Hsloc, by have := Hj.1; omega⟩ | exact Hsloc
        try (ipureintro; have := Hj.1; omega)
        try (iapply snapDirArm_grace; iframe Hdf0 Hall0; iExactEq Hsd0; rfl)
        try (iintro %_; itrivial)
      inext
      iintro %b %err ⟨Htk, Hb⟩
      iapply HΦ
      iframe Htk
      icases Hb with (%Herr | ⟨%Herr, Hb, -, HMc, Hγt, #Hsdo, Hall, Harm⟩)
      · ileft; ipureintro; exact Herr
      icases Harm with (⟨%hg, -⟩ | ⟨-, Hdf⟩)
      · cases hg
      iright
      isplitr
      · ipureintro; exact Herr
      iexists j, A', Ds, Membership.simple γ.cfg, uint.nat j + 1, u'
      iframe HA' HmviS HpairS HconfJ Hγt HMc Hb Hsdo Hall Hdf
      ipureintro
      exact ⟨by omega, Hjc, by omega, HjA', HimgJ, HstJ, HcsJ, Nat.le_refl _, HpurlJ, Or.inr HAA, HclJ⟩
  have HbLenA : γ.cl.bootLen = γ.boot.length := HbLen'
  clear HB4 HbLen' HbLenG Hbp'
  -- the restarted image, at its witnesses (`i A D mb ct u`; the image's are `i₀ A₀ D₀ mb₀ ct₀ u₀`): what the rest reads
  wp_apply Hbc $$ [Htok HlwB] as %b %err ⟨Htok, Hb⟩
  · iframe Hcfgro Hzlg Hvoff Htok HlwB
    iright; iexact Hfg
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
  iclear HA HA0 Hmvi Hpair Hconf
  icases Hb with ⟨%i, %A, %D, %mb, %ct, %u, %Hpk, #HA0, #Hmvi, #Hpair, #Hconf, Hγt, HMc, #Hsdir, Hall, HdfT, Hb⟩
  obtain ⟨Hsb, Hsw2, Hbl, HiA, Himg, Hist, Hcsm, Hct, Hpurl, Hrel, HclD⟩ := Hpk
  -- (claim tie step 4, A3) the claim of the image's log, the apply thread's (no raft prefix)
  have HclD' : claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = srvClaimM ρ.rd A := by
    rw [HclD.1, ← restartNames_kvClaim HrN, srvClaimM_pre_nil _ _ (by rw [HρRaft])]
  have Hsw : _ ∧ uint.nat i ≤ σ.commit := And.intro Hsw.1 Hsw2
  iNamed Hb
  -- (F12 (A3), 2026-12-10) past the boot log (`bootLen ≤ i`), the recovered members and `Members()`' ids are the boot
  -- log's (`restModelAt_min_full`, `take_min_full`)
  have HbLi : γ.boot.length ≤ uint.nat i := by rw [← HbLenA]; exact Hbl
  rw [restModelAt_min_full _ _ _ _ HbLi, take_min_full _ _ _ Hraft.2.2.2.2.2.2.2.2.2.1.symm HbLi]
  -- (prove-ps2-bootstage1, 2026-11-23, #34 stage 1) the cluster's contracts `bootOk` held as trusted
  -- rows until then, proved of its lock (`Hrc`, with the version slot) and its id (`Hcid`)
  ihave #Hpmem0 : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Hclok := clusterOk_of hRCV bc.cl' $$ []
  · iframe #
  ihave #Hcvm := clusterVersionMono_ex hRCV bc.cl' Hclnn $$ []
  · iframe #
  -- (premise fixes 5) the Key bucket's size bound, proved
  ihave #Hsz := mvcc.keySized_at (GF := GF) d.P
  -- the restart's indices (probe P6): `σ.b ≤ |A| ≤ σ.commit`, `bootLen ≤ σ.commit`
  obtain ⟨Hba, Hac, Hblc⟩ := restart_idx σ i (W64 0) A γ.cl.bootLen (by simp; have := HiA; word) rfl
    Hsb Hsw.2 Hbl
  -- the WAL: its read facts, and its durability at the restart's view (`wal.restartOk_start`) over
  -- the committed log up to the records' base
  icases wal.restartOk_facts _ _ _ _ _ _ $$ Hwal with ⟨Hwal, %Hwrf⟩
  have Hl0len : (srvLE ⟨γ, [], W64 0⟩ (A.take σ.b)).length = σ.b := by
    simp [srvLE]; omega
  ihave #Hl0 : isCommittedLogLb γ.cl (srvLE ⟨γ, [], W64 0⟩ (A.take σ.b)) $$ []
  · ihave #HA0' := HA0
    iunfold srvRLogLb at HA0'
    icases HA0' with ⟨#H, -⟩
    iapply isCommittedLogLb_mono _ _ _ ?_ $$ H
    simp only [srvLE, List.nil_append, List.map_take]
    exact List.take_prefix _ _
  ihave Hwsi := wal.stopImage_intro γ.cl S σ i Hsw.1 Hsw.2 Hwrf $$ [Hcert Hl']
  · iframe Hcert
    iexists l'
    iframe Hl'
    ipureintro; exact ⟨Hl'b, Hag⟩
  -- (P5, 2026-11-25: until then the durability allocated here, `wal.restartOk_start`) the restart's
  -- handover of the WAL, for the crash-aware durability `bootstrappedRaft.newRaftNode` allocates
  icases wal.restartOk_startRK cfg id cid bw.w' σ Hs γ.cl (γ.snapLoc id) S i _ Hl0len Hidx Hcle Hcmono Hsp $$ [Hwal Hwsi Hl0] with
    ⟨%hw, %Hhw, Hwrec, %Hwvok, Hwsi, Hwalo, Hwmeta, Hwpurge, %HwDir, Hwarea⟩
  · iframe Hwal Hwsi Hl0 Hdang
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
    rw [Hraft.2.2.2.2.2.2.2.2.1] at hl5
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
  -- `b.raft.newRaftNode(b.ss, b.storage.wal.w, b.cluster.cl)`: raft's node restarted
  -- (`NodeStartSpecR`, `raftNode_of_RestartNode`)
  have hNS := raftNode_of_RestartNode (GF := GF) h8 h86d h85 h86e h86f h86g h86h h9 h10 h11 h10d h12
    h87 h88 h89 h78 h86
  obtain ⟨Hrcfg, Hrhb, Hrlg, Hrid, Hrps, Hrnodup, Hr0, Hrmem, Hrvs, Hrbok⟩ := Hraft
  ihave #Hrzl : zapLoggerOk bv.lg' $$ []
  · rw [Hrlg]; iexact Hzlg
  have Hdirps : (∀ f, dir f ≠ [] ↔ f ∈ ps) ∧ ps.length ≤ 2 ^ 20 :=
    ⟨fun f => by rw [← Hrvs]; exact rafthttp.bootCfg_mem Hdirs f,
      by rw [← Hrvs]; exact Nat.le_trans (rafthttp.bootCfg_len Hdirs) (by decide)⟩
  have Hrpslen : (ps.length : Int) < 2 ^ 62 := by have := Hdirps.2; omega
  imod (srvSendKey_alloc (GF := GF)) with ⟨%γk, Hk⟩
  -- the backend's conf state the voters' (the image's, D4): the membership at `|A|` is the voters'
  icases Hrest with ⟨%cs, %Hcs, Hrest⟩
  ihave #Hsrl0 : srvRaftLogInv ⟨γ, [], W64 0⟩ $$ []
  · rw [← HρRaft]; iexact Hsrl
  ihave #HAc : isCommittedLogLb γ.cl (srvLE ⟨γ, [], W64 0⟩ A) $$ []
  · ihave #HA0' := HA0
    iunfold srvRLogLb at HA0'
    icases HA0' with ⟨#H, -⟩
    iexact H
  ihave #HconfA : confAt γ.cl A.length mb $$ []
  · rw [← HiA]; iexact Hconf
  imod srv_confAt_eq_simple ⟨γ, [], W64 0⟩ (srvLE ⟨γ, [], W64 0⟩ A) A.length mb (by simp [srvLE]) ⊤
    (by simp) (by simp) $$ [$Hsrl0 $HAc $HconfA] with %Hmb
  have Hcfg0 : W64 0 ∉ γ.cfg := fun h0 => Hr0 (by
    unfold SrvRaft.cfg at h0; rw [Hrvs] at h0; exact (GMap.elem_of_list_to_set _ _).1 h0)
  have Hcfgsz : GMap.size γ.cfg < 2 ^ 62 := by
    unfold SrvRaft.cfg; rw [Hrvs, GMap.size_list_to_set ps Hrnodup]; omega
  have Hcfg20 : GMap.size γ.cfg ≤ 2 ^ 20 := by
    unfold SrvRaft.cfg; rw [Hrvs, GMap.size_list_to_set ps Hrnodup]; exact Hdirps.2
  have Hcsv : confStateIs cs (Membership.simple γ.cfg) := by rw [← Hmb]; exact Hcsm cs Hcs
  ihave #Hclu : isCluster γ.cl srvClusterN $$ []
  · iunfold srvRaftLogInv at Hsrl0
    icases Hsrl0 with ⟨-, Hco, -⟩
    iunfold srvClusterOk at Hco
    icases Hco with ⟨#H, -⟩
    iexact H
  ihave #Hrf : readyFits γ.cl srvClusterN $$ []
  · iunfold srvRaftLogInv at Hsrl0
    icases Hsrl0 with ⟨-, Hco, -⟩
    iunfold srvClusterOk at Hco
    icases Hco with ⟨-, -, -, #H, -⟩
    iexact H
  ihave Hvac : (∃ x, nodeVacantA γ.cl cv.ID' x) $$ [Hvac]
  · rw [Hrid]; iexact Hvac
  ihave HrS : raftState γ.cl cv.ID' S $$ [HrS]
  · rw [Hrid]; iexact HrS
  -- (I-W; ledger 5fcb33bfa0e, option (b)) the handover from the files' history: the share and the abstract state
  -- allocated, the reads from the history's end committed (its only read, raft's durable state's)
  icases Hwrec with ⟨%Hs', Hwh, #Hwsy, %Hwp, #Hwdg⟩
  ihave #Hwdur0 := walSnapDurTriv_of_read (GF := GF) Hwp.2.1
  imod (rnRestartWal_allocRK ⊤ γ.cl (γ.snapLoc id) hw hw.md (fun _ => iprop(True)) σ Hs' _ Hwp HrcS)
    $$ Hwh Hwsy Hwdg HcLogS Hwdur0 with ⟨%γhs, %γab, Hwrec, #Hwacc⟩
  ihave Hwrec : (∃ (γhs γab : GName) (mdw : Robust.WalMeta) (k : Nat),
      rnRestartWal γ.cl (γ.snapLoc cv.ID') hw γhs (walAbsPartK γab mdw) (fun _ => iprop(True)) σ k ∗
      walHistAccK hw γhs (walAbsPartK γab mdw) γ.cl (fun _ => iprop(True)) k) $$ [Hwrec]
  · rw [Hrid]; iexists γhs, γab, hw.md, Hs'.length; iframe Hwrec Hwacc
  ihave #Hctx : peersCtx pv ([] : List (List w8)) $$ []
  · rw [Hrcfg.peersNil]; iunfold peersCtx; iapply BigSepL2.bigSepL2_nil.2; itrivial
  -- (d6 (3b) step 2) the received snapshot's hook at the trivial `sdK` (`NodeStartSpec`'s premise)
  ihave #Hsdr0 : □ (∀ j : w64, □ (∀ γd : GName, ⌜γ.snapLoc cv.ID' = some γd⌝ -∗ snapSaved γd j) -∗
      £ 1 -∗ |NC={⊤}=> □ iprop(True)) $$ []
  · iintro !> %j #- - Hnc !>
    iframe Hnc
    try (iintro !>; itrivial)
  -- (member-start lead 24a) `NodeStartSpecR`'s membership form: raft's view at `A` the applied members' ids from the
  -- whole boot log (the voters, `srvMemIds_cfg_inv`), `confView`'s `confAt` arm
  imod srvMemIds_cfg_inv ⟨γ, [], W64 0⟩ γ.boot.length A ⊤ (by simp) (Nat.le_max_left _ _) $$ [Hsrl0 HA0] with %HidsR
  · iframe Hsrl0 HA0
  simp only [List.nil_append] at HidsR
  ihave #HconfV : confView γ.cl A.length mb $$ []
  · iunfold confView; ileft; iexact HconfA
  -- and the records' snapshot durable at it
  wp_apply (hNS γ (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A) id (srvTrKey γn γk)
      (srvTrStopK γk)) bs.raft' bs.ss' bw.w' bc.cl' (config.snapDirOf cfg.DataDir') (DFrac.own 1) bv cv lok γs hw pv [] ρ.ids.issued
      σ cs S mb A γ.boot.length (fun _ => iprop(True)) (fun _ => iprop(True)))
    $$ [Hbv Hc Hrest Hpeers Hvac HrS Hwrec]
    as %r ⟨%γrn, %rvr, %Hrnames, #Hsws, Hrd1, Hrd2, Hr, Hrtm, #HstepI, Hloop, Happly, Hrunh, Hinst, Hbv, -, #Hminv,
      Hmsmeta, Hmsnone, Hrsc, #Hdur, #Hbcw, Hwstop, Hwapp⟩
  · iframe Hbv Hc Hrest Hpeers Hvac HrS Hwrec
    iframe #
    ipureintro
    exact ⟨⟨Hrcfg, by rw [Hrhb]; exact raftNode.bootCfg_heartbeat cfg Hrnc, by rw [Hhw], by omega, Hcfg0,
      Hcfgsz, Hba, Hac, Hblc, Hsw.1, walReadFacts_F3 σ Hwrf, by rw [Hmb]; exact Hcsv,
      restart_cs_bound cs γ.cfg Hcsv Hcfgsz, Hnsm, by rw [Hmb, HidsR]⟩, Hγsz, Hwvok⟩
  clear Hrcfg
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
  -- (`hClR`) and the field's notifier (until then of `bootOkR`'s trusted `Hisc`)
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
  -- (restart) the storage over the image (`boot_storageR`), at the restarted names' KV model of `A`
  ihave #Hmvi' : mvcc.api.mvccImage D (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) u $$ []
  · rw [restartNames_kvModel HrN, restartNames_crevOf HrN]; iexact Hmvi
  -- (the backend-model predicate stage, part 2) the hook values' bit at the open, `true`: the boot
  -- data's meta keys are the protocol's (`Hm0`)
  icases bootNewPool_hvV _ _ _ _ _ _ _ $$ Hnew with ⟨Hnew, #Hhv0⟩
  ihave #Hhv : backend.hvV d.γB true $$ [Hhv0]
  · iExactEq Hhv0; rw [backend.hvWInit_of_wf (KBReal_hvWfD_of_metaIs d Hm0.1 HclD.2)]
  imod (boot_storageR hopen hrest Hbnd N HrbN ({ d with cm := true } : mvcc.KBReal)
      (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P)) D E₀ γbe HbP HlP rfl (kvModel ρ.rd.kv A)
      (crevOf ρ.rd.kv A) u)
    $$ [Hnew Hlate HγbW]
    with ⟨%γp, #HWBp, #HWA0, HWreg, #Hstock, HstoF, #HB, #HSC, Hhook, Hrbo, HbkP, HoB, HrdA, Hopen, HrtA,
      Hwb, HrtX, HnOk⟩
  · iframe Hmvi'
    isplitl [Hnew]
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
  ihave HrdA : iprop(backend.rdAuth d.γB d.P d.be ∗ backend.rbClaimToks d.γB d.P (fun n => ¬ membership.memberBkts n) ∗
      backend.rbNoClaim d.γB d.P membership.memberBkts) $$ [HrdA]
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
  -- (restart) `lease.NewLessor` over the image's `lease` bucket: its records (as `applySnapshot`'s
  -- `Recover`, `imageLeasesAt_recs`), the requested TTLs the applied table's (`tableReq`)
  -- (m5a) the merged model's table (`appliedTableM`), the image's rest buckets but the auth ones
  have HbkR : bkRestAtNAL ρ.rd.kv.lt.mt (appliedTableM ρ.rd A) ρ.rd.kv.c0 ρ.rd.raft.raft.boot (ρ.rd.raft.pre ++ A) D := by
    rw [appliedTableM_true, HρRaft]; simp only [List.nil_append]
    rw [restartNames_bkRestAtNAL HrN]; exact Himg.2.2.1
  -- (2026-12-09) and the records' TTLs at most `maxLeaseTTL` (`hrecB`, `Recover`'s premise)
  obtain ⟨recs, hrecs, hperm, hrem0, hge, hrecB, hrecT⟩ :=
    imageLeasesAtT_recs (appliedTableM_nodup ρ.rd A) (imageLeasesAtT_of_NAL d HbkR)
  have hreq := tableReq_le_recs (appliedTableM ρ.rd A) recs (appliedTableM_nodup ρ.rd A) hperm hge
  imod restart_noGrant ρ.rd A (by rw [HρRaft]) $$ HkvI Hsrl [] with %Hng
  · rw [HρRaft]; iexact HA0
  -- (#90 pg65, S8c's (B)) the records' TTLs at the server's TTL pin (`leaseTTLsMt`, `grantTTL_idem`)
  imod restart_ttlPin ρ.rd A (by rw [HρRaft]) minTTLsecs Hmteq recs hperm hrecT $$ HkvI Hsrl [] with #HWt
  · rw [HρRaft]; iexact HA0
  have hGA : ρ.rd.kv.lg = true ∨ recs.map (·.1) = [] := by
    cases hlg : ρ.rd.kv.lg
    · right; exact List.Perm.eq_nil (by rw [← Hng hlg]; exact hperm)
    · left; rfl
  ihave HU0 := backend.rbUpdS_true (GF := GF) (fun _ => True) (backend.rbData d.P D)
    ((backend.rbData d.P D).insert go!"lease" (((backend.rbData d.P D).lookup go!"lease").getD ∅))
  wp_apply (h24 cfg.Logger' _ _ d (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) (1 : Qp).half
      (srvGrantGuard ρ.rd.kv.lg ρ.rd.kv.au) (fun _ => True) (backend.rbData d.P D) (decide (m = .mono))
      recs (tableReq (appliedTableM ρ.rd A)) (appliedTableM ρ.rd A).ids γl
      (srvWl ρ.rd.kv) (srvWlp ρ.rd.kv) (srvWlg ρ.rd.kv) (srvWlt ρ.rd.kv) (srvWls ρ.rd.kv) (fun _ => iprop(True)) trivial HlP hrecs hreq
      hperm.symm hrem0 hrecB Hmtb)
    $$ [$HU0 Hopen Hwl Hrbo Hlslot]
    as %l ⟨Hopen, Hrbo, %lp, %Hl, #Hlinv, #Hlmode, #Hlcfg, #Hlmt0, #Hlexp, #Hlgd, Hlrd, HlPA, Hlown, HlWt, HlEv,
      Hlrvk, Hro, HleOn, #Hlbe, Hlstop, #HlReq, ⟨%ls, %Hls, HlAt0⟩, Hleh, #Hlee, #Hlpins, #HltPin, #HlsPin⟩
  · iframe HB Hclok
    iunfold backend.rbOwn at Hrbo
    icases Hlslot with ⟨Hlhalf, Hlsl⟩
    iframe Hopen Hwl Hrbo Hlhalf Hlsl
    isplitr; · iright; iexact Hzlg
    isplitr; · ipureintro; left; simp
    isplitr
    · imodintro
      rcases hGA with hg | hn
      · iapply (BigSepL.bigSepL_intro (P := iprop(emp))
          (fun {_ _} _ => by
            unfold srvGrantGuard
            exact pure_intro hg))
        iempintro
      · rw [hn]; iapply BigSepL.bigSepL_nil.2; itrivial
    isplitr; · iexact HWt
    ipureintro; exact Nat.le_trans Hbnd (by decide)
  -- (restart) the boot's buckets: the image's lease bucket put back (`D`'s)
  ihave Hrbo : backend.rbOwnIn d.γB (fun _ => True)
      ((backend.rbData d.P D).insert go!"lease" ((D.lookup go!"lease").getD ∅)) $$ [Hrbo]
  · iExactEq Hrbo
    congr 2
    cases D !! go!"lease" <;> rfl
  -- (restart) the lessor's live set's ghost variable at the applied table's ids (the lessor's
  -- `leaseOwn γl Lr ∅`): one half to the boot's `leasesLive`, the other to the apply thread's image
  imod (ghostVar_alloc (GF := GF) (appliedTableM ρ.rd A).ids) with ⟨%γlt, Hlt⟩
  -- (restart) the lessor's history starts at the recovered snapshot (`HlAt0`, `NewLessor`'s), not
  -- `lessorAt_empty`'s
  ihave ⟨Hlt1, HltS⟩ := (ghostVar_split_half (GF := GF) γlt 1 (appliedTableM ρ.rd A).ids).1 $$ Hlt
  (try wp_auto)
  -- `auth.NewTokenProvider`
  ihave #Hapkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  -- (auth-schema-fix S1 option A) the token provider's readiness cell, pending (its other half to
  -- `start`, `srvTpPend`, with the variable `srv` read-only once `NewServer` returns): the index
  -- waiter's closure reads `srv.applyWait`, which `start` sets
  -- (no-mode N3 m5a) the cell is the auth names' (`srvAuthNamesFresh γa`, the caller's), as the first start's
  -- with auth on (`srvTpInv_allocA`)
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
    ihave Hst : iprop([∗list] _x ∈ List.replicate (backend.rdStockN - 2) (),
        backend.bOpen (GF := GF) d.γB backend.rdOpen) $$ [Hst]
    · iExactEq Hst; rw [mvcc.api.etcdStorage_rest]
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
    ihave Hshares := rep_cons1 _ _ $$ Hst HoA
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
  -- (m5a) the mode `on` at `γa` (`HM0`); the env's `authOff` vacuous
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
  -- (restart) `New.spec` at the image's state (`kvModel A`, `crevOf A`, `u`), the lessor's owner
  -- part at the applied table's ids (`NewLessor`'s `leaseOwn γl Lr ∅`): the image's history attaches
  -- no lease (`LogNoLease`, the KV invariant's plain log), so no item; an unfinished compaction (`u`)
  -- resumed through the unset hook (`plHook d.γB nil`, as `applySnapshot`'s `Restore`), given back
  ihave #HAr : srvRLogLb ρ.rd.raft A $$ []
  · rw [HρRaft]; iexact HA0
  -- (m5a) the merged `kvInv`'s log at the lease mode, not `revocable` (the restart specs' premise `Hlmr`)
  imod kv_log_plainOn ρ.rd.raft ρ.rd.kv A $$ HkvI Hsrl HAr with %Hpl0
  have hnl : mvcc.LogNoLease (kvModel ρ.rd.kv A) := by
    have hl0 : mvcc.LogNoLease ρ.rd.kv.log0 := by
      rw [Hlog0]; intro cs hcs c hc; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hcs
      rcases hcs with rfl | rfl <;> simp at hc
    unfold kvModel kvFold
    exact (kvRaftOfOn_restorableNR _ _ Hlmr (srvAuthSt0, ρ.rd.kv.log0, []) _ (kvMask_forall Hpl0 (fun _ _ _ hd => absurd rfl hd)) hl0).1
  have hpi : mvcc.pendItems (kvModel ρ.rd.kv A) [] = ∅ := by
    rw [mvcc.api.pendItems_nil]
    exact mvcc.leaseItemsOf_zero _ (mvcc.stateAfter_leaseZero _ hnl)
  -- (the `cmp` removal's Stage A, 2026-12-06) the restored floor: none, or a compaction's permit (until then
  -- `crevOf = -1`, at `cmp = false`)
  imod crevOf_permitOn ρ.rd.raft ρ.rd.kv A $$ HkvI Hsrl HAr with #Hcper
  have Hreach : mvcc.api.MvccReachable (srvApi.stAt (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A)) := by
    rw [restartNames_kvModel HrN, restartNames_crevOf HrN]; exact Hist.1
  imod kvInvOn_keysA ρ.rd A $$ HkvI Hsrl HAr with %hkA
  imod kvAuth_st0_of_lb ρ.rd.raft ρ.rd.kv A Hau $$ HkvI Hsrl HAr with %HauA0
  have h0A : ([[], []] : mvcc.Log) <+: kvModel ρ.rd.kv A := by
    have := kvModel_prefix ρ.rd.kv [] A (List.nil_prefix)
    rwa [show kvModel ρ.rd.kv [] = ρ.rd.kv.log0 from rfl, Hlog0] at this
  have hNew := fun c r0 => h26 cfg.Logger' (lease.lessorIface lp) c
    (mvcc.api.etcdStorage ({ d with cm := true } : mvcc.KBReal)) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P))
    γl r0 (srvApi.stAt (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A)) u (appliedTableM ρ.rd A).ids
    (DFrac.own (1 : Qp).half) func.nil iprop(True) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) iprop(True) iprop(True) iprop(True)
  simp only [hsv, srvApi.stAt_log, srvApi.stAt_crev] at hNew
  ihave ⟨Hhk0, Hupre⟩ : iprop((if u then iprop(True) else backend.plHook d.γB func.nil) ∗
      (if u then iprop(mvcc.api.storageHook (mvcc.api.etcdStorage ({ d with cm := true } : mvcc.KBReal)) (DFrac.own (1 : Qp).half) func.nil ∗
        ⌜func.nil = func.nil ∨ DFrac.own (1 : Qp).half = DFrac.discard⌝ ∗ True ∗
        mvcc.api.hookRun (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) func.nil iprop(True) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P))
          (mvcc.api.storageBL (mvcc.api.etcdStorage ({ d with cm := true } : mvcc.KBReal))) ∗
        ((batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) ={⊤}=∗ (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) ∗ True) ∗ True ∗
        mvcc.api.storageReq (mvcc.api.etcdStorage ({ d with cm := true } : mvcc.KBReal)) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) iprop(True) iprop(True))
       else iprop(True))) $$ [Hhook]
  · cases u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      isplitl [Hhook]
      · iexact Hhook
      itrivial
    · simp only [↓reduceIte]
      rw [mvcc.api.etcdStorage_hook]
      iframe Hhook
      isplitr; · ipureintro; simp
      isplitr; · itrivial
      isplitr
      · unfold mvcc.api.hookRun
        rw [if_pos rfl]
        iintro ⟨H, -⟩; imodintro; iexact H
      isplitr; · iintro H; imodintro; iframe H
      isplitr; · itrivial
      iapply mvcc.api.storageReq_true
  wp_apply (hNew _ _) $$ [HstoF Hlrd Hro Hlown Hupre]
    as %ws ⟨%γm, %Hγl, #HisKV, Hst0, Hopn, HmB, Hrds, HrevL, Hrdat, Hlown, #HrcA, Hupost⟩
  · iframe #; iframe HstoF Hlrd Hro Hlown
    isplitr
    · iapply zapLoggerOk_orNil; iexact Hzlg
    isplitr
    · ipureintro; exact ⟨Hcbl, Hreach, rfl⟩
    isplitr
    · ipureintro; intro it lid hl; rw [hpi] at hl; simp at hl
    iExactEq Hupre; simp
  ihave Hhook : backend.plHook d.γB func.nil $$ [Hhk0 Hupost]
  · cases u
    · iExactEq Hhk0; simp
    · simp only [↓reduceIte]
      icases Hupost with ⟨Hh, -, -⟩
      iExactEq Hh; rw [mvcc.api.etcdStorage_hook]
  rw [hpi]
  clear hNew hsv
  -- (M6b-1 step 4, 2026-12-10) the store's `Rev` pool lent for good: the persistent `Rev` right, which the
  -- compactor's calls borrow (`srvCompactR`), as a first start's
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
      go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws) γm ρ.rd false E₀.γs) := by
    rw [srvApi.kvStoreInv_eq]; exact srvApi.kvStoreInvG_persistent Hp _ _ _ _ _
  haveI hCpP : ∀ c, Persistent (kvCpAt (GF := GF) ρ.rd c) := fun c => by
    infer_instance
  haveI hCpT : ∀ c, Timeless (kvCpAt (GF := GF) ρ.rd c) := fun c => by
    infer_instance
  haveI := srvApi.kvStoreInvG_persistent Hp (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws) γm (srvApi.kvNx ρ.rd)
      (kvCpAt ρ.rd) E₀.γs
  imod (restartStore_holds Hp (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws) γm ρ.rd E₀.γs A (crevOf ρ.rd.kv A)
      h0A hkA rfl)
    $$ [$HisKV $Hst0 $Hkvs $HAr $HrcA] with ⟨#HkvS, Hw0, Hcr0⟩
  · iexact Hcper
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
  -- (mrm-noax, 2026-12-05, coordinator-E #50 7433436655) the members buckets' permanent since `Finalize`
  -- (`rbNoClaim`, for the backend's facts `srvBeRO`)
  icases HrdA with ⟨HrdA, HtokAll, #HnoC⟩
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
    %(batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P)) %(srvOpenQ M)
    %((backend.rbData d.P D).insert go!"lease" ((D.lookup go!"lease").getD ∅))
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
    -- (m5a) the mode `on`: the kit reads the image's auth buckets, at the start state (`imageRestAt`'s)
    refine ⟨by omega, Htpnn, Hab, Or.inr ⟨HM0.1, ?_, auth.authRestartHist_boot⟩, HauB, HauUB, HauRB⟩
    exact authBucketsAt_congr srvAuthSt0 _ (backend.rbData d.P D)
      (fun n hn => by rcases hn with rfl | rfl | rfl <;> rw [GMap.lookup_insert_ne _ _ (by decide)])
      (authBucketsAt_rbData d D srvAuthSt0 (imageRestAt_authAt Himg))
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
    -- removal's Stage B; at a restart since M6b-1 step 4, 2026-12-10: until then dead, retention 0)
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
      (DFrac.own 1) (kitSet M) (((((backend.rbData d.P D).insert go!"lease" ((D.lookup go!"lease").getD ∅)).insert
        go!"auth" authBoot).insert go!"authUsers" ∅).insert go!"authRoles" ∅)
      (kvAlarms (W64 0) A) (kitSet_of M _ (by simp [authBkts, auth.authBkts])) HalB (kvAlarms_noSpaceOnlyOn _ Hpl0))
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
      GMap.lookup_insert_ne _ _ (by decide), GMap.lookup_insert_ne _ _ (by decide),
      rbData_real_lookup d D _ (by decide)]
    exact ⟨by rw [imageRestAt_alarm _ _ _ _ _ Himg, Himr.2], kvAlarms_nodup _ _⟩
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
  -- (the claim tie's ghost) the claim loaded is the claim of the backend's log `A` (its stored index `i`, `HiA`)
  -- (claim tie step 4, G1(a) part 2) the client's half of the backend's open-value keys' flag at `0`, with the
  -- open's record (`bootOkR`'s `Hnew`, `boot_storageR`'s): lent to the loader's reader with its token
  ihave HnOk : backend.okCl (GF := GF) d.γB d.P D $$ [HnOk]
  · iExactEq HnOk; rfl
  iunfold backend.okCl at HnOk
  icases HnOk with ⟨HokO, #HokP⟩
  wp_apply (hLLC none s ρ.rd.kv γcl ρ.rd.kv.lg ρ.rd.kv.au _ _ iprop(mvcc.bkRTx d.γB d.P d.be ∗ backend.okOwn d.γB 0) (W64 0) ρ.rd A
      (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes)
      (by first | exact HclD' | (rw [hMo]; exact HclD') | (subst hMo; exact HclD'))) $$ [HrtX HokO HclA]
      as ⟨⟨HrtX, HokO⟩, HclA⟩
  · dsimp only
    iframe # HclA
    isplitl [HrtX HokO]
    · iframe HokO; iunfold mvcc.bkRTx; iunfold apply.bkRT at HrtX; iExactEq HrtX; rfl
    iintro !> %Φ' !> - HΦ'
    wp_apply (h61 d.γB d.P _ _ (fun _ => iprop(True)) d.be) $$ [$HB] as %rt #Hrtf
    iapply HΦ'
    iapply (bk_claimReadTxV h69 h70 h71 h46 h47 h48 d (by first | exact Hci0 | exact HhP) _ _ d.be rt D)
    iframe Hbkpkg Hschpkg HB Hrtf HokP
  ihave HclA : dghostVar (GF := GF) γcl (DFrac.own (1 : Qp).half) (srvClaimM ρ.rd A) $$ [HclA]
  · iexact HclA
  ihave HrtX : apply.bkRT (GF := GF) ({ d with cm := true } : mvcc.KBReal) $$ [HrtX]
  · iunfold apply.bkRT; iunfold mvcc.bkRTx at HrtX; iExactEq HrtX; rfl
  (try wp_auto)
  -- (2026-11-01, J8a-5) the store at the start's alarm set: `Get` answers of it under the user's half
  ihave #Hv3apkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm $$ []
  · iPkgInit
  ihave #Hget := alarmGetIs_st hAG alst d.be (kvAlarms (W64 0) A) $$ [$Hv3apkg $HalS]
  ihave #HquotaBe := apply.quotaBackend_of_isBackend _ _ _ _ _ $$ HB
  wp_apply (h33 s cfg.Logger' alst bc.cl' _ _ _ _ _ _ cfg.QuotaBackendBytes'
      cfg.WarningApplyDuration' (DFrac.own 1) (alarmSt alst d.be (kvAlarms (W64 0) A)) (kvAlarms (W64 0) A)) $$ [be HalOn]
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
    rw [← Hci]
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
  obtain ⟨Hrn1, Hrn5, Hrn6, Hrn7, Hrn8, Hrnν, Hrnsd, Hrnsdo, Hrnss, Hrna0, Hrnt0, Hrnc0, Hrns0, Hrnk0, Hrn10, Hrn11, Hrn12, Hrn13,
    Hrn14⟩ := Hrnames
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
  ihave Hwtl : rnWalTokL γrn (srvRAddr s) $$ [Hwtl Hwstop Hwmeta Hwpurge Hrd1]
  · iunfold rnWalTokL
    iframe Hwtl Hbcw
    iframe Hwstop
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
  -- (restart) the member's snapshot directory: the image's invariant (its first start's, at raft's
  -- names for the member), the data directory's snapshot directory's (wal-link, 2026-11-19: the
  -- invariant over the directory string, which the snapshotter's `isSnapshotter` names; until then
  -- reused through the paths, `snapDirInv_ss_congr` and `Hssp`), and the member's removal counter, at
  -- most one past the image's index (in place of `snapDir_init` and a fresh counter at `0`)
  ihave #Hsdir : snapDirInvH (config.snapDirOf cfg.DataDir') γd γn.N.img (snapRmM γt) $$ []
  · rw [Hγn.1]; iExactEq Hsdir; rfl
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
  ihave #Hprocok : srvProcOk γn s id γd $$ []
  · iunfold srvProcOk
    iexists cfg.Logger', bc.cl', sstats, γrn
    rw [← Hid]
    iframe stats memberID HNodeC cluster lg HstepI Hrc Hkind Hzlg HssI
    ipureintro
    exact ⟨by rw [Hrn5, Hrid, Hid], Hssnn, by rw [Hγn.1, Hrn1],
      by rw [Hrn1]; (first | (rw [Hid]; exact Hsloc) | (rw [← Hid]; exact Hsloc) | exact Hsloc)⟩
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
    first
      | word
      | (have h4 : n.toInt < BitVec.toInt bc.remotes'.len := (Classical.byContradiction fun hc => by simp [hc] at Hif <;> exact Bool.false_ne_true (go.intoVal_inj Hif)); have := Hrmsl.1; have := Hrmsl.2; have := Hn.1; omega)
  -- `for _, m := range b.cluster.cl.Members() { … tr.AddPeer(…) }`: (D21 M2) the members'
  -- records, each naming its member's own URLs (`bootOk`'s `Hmembers`, the directory `dir`)
  -- (2026-12-11) of the apply thread's members (`Hmem`), the recovered ones, the directory's (`Hmembers`)
  ihave %HmdB := Hmembers
  ihave #Hmbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  icases Hmem with ⟨Hmem, Hvt⟩
  wp_apply (members_wp_dir hMem bc.cl' _ _ dir HmdB) $$ [Hmem]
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
  -- compactor's (`srvCompactR`; M6b-1 step 4, 2026-12-10) and `adjustTicks`'s (`srvMonitorRes`); the rest
  -- for the inner pool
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
  -- (restart) the certificates' bound at the image's KV model
  imod (ghostVar_update (kvModel ρ.rd.kv A).length _ _) $$ Hkhi with Hkhi
  icases hHalves _ _ $$ Hkhi with ⟨Hkhi1, Hkhi2⟩
  ihave #Hrlb := Hrlb0
  -- (R8) the writer's facts at the boot (`srvApi.writer_facts`): a floor of the store's log
  ihave #HkvSG : srvApi.kvStoreInvG (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws) γm (srvApi.kvNx ρ.rd)
      (kvCpAt ρ.rd) E₀.γs $$ []
  · iExactEq HkvS; rw [srvApi.kvStoreInv_eq]; cases false <;> rfl
  iunfold srvApi.crOwn at Hcr0
  imod srvApi.compactFloor_of_share Hp _ γm (srvApi.kvNx ρ.rd) (kvCpAt ρ.rd) E₀.γs
    (1 : Qp).half.half (crevOf ρ.rd.kv A) $$ HkvSG Hcr0 with ⟨Hcr0, #Hfloor0⟩
  imod srvApi.writer_facts (srvApi.kvNx ρ.rd) (kvCpAt ρ.rd) Hp Hr _ γm E₀.γs (kvModel ρ.rd.kv A)
    (crevOf ρ.rd.kv A) $$ HkvSG Hw0 with ⟨Hw0, #Hlb0, #Hnx0, -, -⟩
  -- (auth-lease S4 item 7b F4) the lessor-window tie (`srvApi.tie_alloc`), as `NewServer`'s: the apply thread's half
  -- of the store's state split, a quarter to its `kvOwn` (`stq := ¼`), a quarter to the tie; the first window at the
  -- image's log (no item, `hpi`); with no lease granted (`lg = false`) the window freed at once (`tie_free`)
  ihave #Hlrdinv : lease.lessorRdInv (GF := GF) γl $$ []
  · ihave #Hli := Hlinv
    iunfold lease.lessorInv at Hli
    icases Hli with ⟨-, -, -, #H⟩
    iexact H
  ihave ⟨Hw0, Hst4⟩ : srvApi.wStQ E₀.γs (1 : Qp).half.half (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) ∗
      ghostVar E₀.γs.st (1 : Qp).half.half ((kvModel ρ.rd.kv A), (none : Option (List mvcc.Change))) $$ [Hw0]
  · icases Hw0 with ⟨Hs, Hc⟩
    ihave ⟨Hs1, Hs2⟩ := (ghostVar_split_half E₀.γs.st (1 : Qp).half _).1 $$ Hs
    isplitl [Hs1 Hc]
    · isplitl [Hs1]
      · iexact Hs1
      iexact Hc
    iexact Hs2
  -- (d6 round (B) B2, part 1) the apply thread's quarter split again: an eighth to its `kvOwn` (`stq := ⅛`), an eighth to
  -- the server's link, published here at the image's log `A` (`srvLink_publish_at`), once the protocol's `eff` is raised from
  -- the restart's `0` to `p` (`srvLink_effRaise`: no identity row needed)
  ihave ⟨Hw0, Hst8⟩ : srvApi.wStQ E₀.γs (1 : Qp).half.half.half (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) ∗
      ghostVar E₀.γs.st (1 : Qp).half.half.half ((kvModel ρ.rd.kv A), (none : Option (List mvcc.Change))) $$ [Hw0]
  · icases Hw0 with ⟨Hs, Hc⟩
    ihave ⟨Hs1, Hs2⟩ := (ghostVar_split_half E₀.γs.st (1 : Qp).half.half _).1 $$ Hs
    isplitl [Hs1 Hc]
    · isplitl [Hs1]
      · iexact Hs1
      iexact Hc
    iexact Hs2
  icases Hthr with ⟨%kth, Hthr, %Hkth, #HsupT⟩
  have hci : ciEff γA kth = i := by
    unfold ciEff
    rcases Hkth with h | h
    · split <;> (try rw [h]) <;> exact Hm0.2.1
    · rw [if_pos h]; exact Hm0.2.1
  imod (srvLink_effRaise γA γ ρ.lw ⟨kth, γA.m0.1, W64 0, false⟩ γA.m0.1 rfl (by simp only; rw [hci, Hm0.2.1]; exact Int.le_refl _))
    $$ [$Hcons $HlwK $Hthr] with ⟨HlwK, Hthr⟩
  -- (2026-12-14, #92 7705547907) the backend's claim-key half split: `⅜` to the apply thread (`claimHalf`), `⅛` to
  -- the link's claim slot, at the image's log's claim (`HclD'`)
  ihave ⟨Hck, HckSl⟩ := apply.ckHalf_split γA.ph.ck _ $$ Hck
  imod (srvLink_publish_at γA TRow.triv γ ρ.lw ⟨E₀.γs, ρ.rd.kv, [], W64 0, ρ.lw, ρ.lw, ρ.lw, ρ.lw⟩
      ⟨kth, γA.m0.1, γA.m0.1, false⟩ A none (by simp only; rw [Hm0.2.1]; have := HiA; word)
      A (by simp only; rw [Hm0.2.1]; have := HiA; word))
    $$ [HlwK Hthr Hst8 HckSl] with ⟨%nmP, #HpubP, %HnmP, HlhP, HubP, Hthr⟩
  · iframe Hcons HbtEnd HlwK Hthr Hst8
    isplitr
    · iExactEq HA0; rfl
    isplitr
    · unfold idRows
      imodintro
      iintro %j %hj
      exfalso; simp only at hj; omega
    isplitr
    · iExactEq HA0; rfl
    have hA3 : claimOfP d.P D = kvClaim ρ.rd.kv A := by rw [claimOfP_KB d D]; exact HclD'
    simp only
    rw [← hA3]
    iexact HckSl
  ihave #HsupT2 := ciLoadSup_eff _ γA _ γA.m0.1 $$ HsupT
  have h0T : (∅ : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) =
      srvApi.itemsOfLog (kvModel ρ.rd.kv A) := by rw [← hpi]; rfl
  ihave Hlown := (lease.leaseOwn_eq h0T) $$ Hlown
  imod (srvApi.tie_alloc (srvApi.kvNx ρ.rd)
      (clusterNoSnap ρ.rd.raft.raft.cl → decide (ρ.rd.kv.lm ≠ lease.Mode.none) = false) γl E₀.γs _
      (kvModel ρ.rd.kv A) (kvModel ρ.rd.kv A) none _ (List.prefix_refl _) rfl)
    $$ [HlWt Hlown Hst4] with ⟨%γwt, %s0, #HwTie, Hlown, HWt⟩
  · iframe Hlrdinv HlWt Hlown Hst4
    isplitr
    · imodintro; iexact Hnx0
    imodintro; iexact Hnx0
  ihave Hwb : |={⊤}=> ∃ wb : Option lease.LWin, ⌜ρ.rd.kv.lg = false → wb = none⌝ ∗
      lease.leaseOwnW γl (appliedTableM ρ.rd A).ids (srvApi.itemsOfLog (kvModel ρ.rd.kv A)) wb ∗ srvApi.winTok γwt wb $$ [Hlown HWt]
  · cases hlg : ρ.rd.kv.lg
    · imod (srvApi.tie_free (srvApi.kvNx ρ.rd) _ (fun _ => hlg) γl E₀.γs γwt _ _ _)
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
  imod (leaseTags.new_gate (GF := GF) (appliedTableM ρ.rd A).ids) with ⟨%δjournal,Hpermit,Hgate⟩
  imod srvTag_raw_boot ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) ρ.rd A δjournal γl (appliedTableM ρ.rd A).ids
    (srvApi.itemsOfLog (kvModel ρ.rd.kv A)) wb Hγl rfl rfl rfl
    (fun _ => Iff.rfl)
    $$ [$Hpermit $Hgate $Hlown $Hlrvk $Hlrdinv $HAr] with
      ⟨Hlown, Hlrvk, Hdom, Htag, #Hjournal⟩
  have hγs : envAgree (GF := GF)
      ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) E₀ :=
    -- (R8) the stand-in's witness the server's (`specG`'s premise `E₀.Nx = kvNxM ρ.rd`)
    ⟨rfl, HNx0.symm, rfl⟩
  -- the indices
  -- (#90 S7b, pg34) T3′'s floor's `¼` of `γcl`, split off the apply thread's half (`loadLeaseClaim`'s), for the
  -- applied index's invariant (`appliedFloor`)
  icases (dghostVar_quarters _ _).2 $$ HclA with ⟨HclA, HclF⟩
  -- the indices (restart: the apply thread's ghost applied index at the image's `i`)
  imod (srvIndices_allocR s
      ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) ρ.rd ⊤ A i
      (by rw [HρRaft]) (by have := HiA; word) (srvClaimM ρ.rd A) (by unfold srvClaimM; exact Int.le_refl _))
    $$ [appliedIndex] [committedIndex] [term] Hap Hcm Hlogs Hpend [] HAr [] HclF
    with ⟨#Hai, Haown, #Hal0, #Hcmi, Hcmown, #Hti⟩
  · iapply hU64; iexact appliedIndex
  · iapply hU64; iexact committedIndex
  · iapply hU64; iexact term
  · iexact Hlb0
  · -- (m5a) the published start state at the image's index (`au = false`: the image's auth state the
    -- start's, `kvAuth_st0_of_lb`)
    iapply (appliedPubM_restart _ ρ.rd A i (by rw [HρRaft]) (by have := HiA; word) HauA0)
    · iexact HAr
    · iExactEq Hpub0; rfl
    · iExactEq Hfloor0; rfl
  -- the KV invariants (restart: the certificates at the image's KV model)
  have hlenA : (kvModel ρ.rd.kv A).length < 2 ^ 63 := by
    rw [restartNames_kvModel HrN]; have := Hist.2; omega
  imod (kvCertInv_allocR ρ.rd.raft ρ.rd.kv ⊤ A (by rw [Hlog0]; simp) hlenA) $$ [Hcok] Hkhi1 HAr
    with ⟨#Hkci, #HkcA⟩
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
  ihave #Henv : rnEnvOk (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A) id (srvTrKey γn γk) (srvTrStopK γk)) γrn $$ []
  · iapply (rnEnvOk_of_clusterM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A) γrn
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
        (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A) id (srvTrKey γn γk) (srvTrStopK γk)).S
        (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A) id (srvTrKey γn γk) (srvTrStopK γk)).ST
        (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A) id (srvTrKey γn γk) (srvTrStopK γk)).SB $$ []
    · rw [show (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A) id (srvTrKey γn γk) (srvTrStopK γk)).S = srvTrKey γn γk
        from rfl,
        show (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A) id (srvTrKey γn γk) (srvTrStopK γk)).ST = srvTrStopK γk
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
  -- (restart, P3) `run`'s snapshot contract at the restart point: the storage's snapshot at
  -- `|A.take σ.b| = σ.b`, the base's term (`restart_snapOnceR`, `restart_lastTerm`)
  ihave %HlastT := restart_lastTerm γ A σ (by omega) (walReadFacts_F3 σ Hwrf) $$ [HA0 Hcert]
  · iframe HA0 Hcert
  -- (I-N; member-start lead 15) the applied members at `A` are the voters (`k0` the boot log's length; step D
  -- feeds `restart_snapOnceR` from `bootConfRows_of_image` instead)
  imod srvMemIds_cfg_inv ⟨γ, [], W64 0⟩ γrn.k0 A ⊤ (by simp) (by rw [Hrnk0]; exact Nat.le_max_left _ _)
    $$ [Hsrl0 HA0] with %HidsR
  · iframe Hsrl0; first | iexact HA0 | (rw [← HρRaft]; iexact HA0)
  simp only [List.nil_append] at HidsR
  ihave ⟨%msR, #HmsR, HsnapR⟩ := restart_snapOnceR h85 _ γrn (srvRAddr s) bv.storage' γs σ cs
      ρ.rd.raft A Hrn7 Hrns0 (by omega) (by rw [HρRaft]; simp only [List.nil_append]; rw [HidsR]; exact Hcsv)
      (by rw [HρRaft]; simp only [List.nil_append]; rw [HidsR]; exact Hcfg20)
      $$ Hpkg Hrn [] Hmsnone [Hcursor]
  · rw [Hrn1]; iExactEq Hminv; rfl
  · iExactEq Hcursor; rfl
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
  -- (restart, route (C)) at the ghost index `0 + |A|`, the image's counter `c ≤ i + 1`
  ihave HsnapB : srvSnapOwn s cil
      ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF)
      ρ.rd γA (W64 0 + W64 A.length) $$ [Hγt Hopen Hpath]
  · iunfold srvSnapOwn
    iexists γt, ct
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
          by rw [HρRaft]; exact ⟨false, rfl, fun _ => rfl⟩, by omega, Hddl,
          Hbco.2.2.2.2.2.2.1⟩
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
    isplitr
    · ipureintro
      rw [show (W64 0 + W64 A.length : w64) = i by have := HiA; word]; omega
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
  imod srvAcTok_install ρ.rd.raft ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) γa
      (ciEff γA (⟨W64 0, W64 0, W64 0, false⟩ : ApplyState).k) (HM0.2.1 trivial)
    $$ [HFI] with ⟨HTR, -, #HrootSource⟩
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
  -- (R2b-3d stage 5b, 2026-11-05) with auth off, the store's `Close` (`srvCleanupOwn`, for the stop)
  -- (K7) the lease service's server facts: the peers' round tripper, the lessor's reader side
  ihave #HlessRd : srvLessorRd s (mvcc.api.mvccLeases γm) $$ []
  · iunfold srvLessorRd
    iexists lp
    iframe lessor
    rw [Hγl]; iexact Hlinv
  ihave #HlPool' : lease.lessorRdPool (GF := GF) (mvcc.api.mvccLeases γm) $$ []
  · rw [Hγl]; iexact HlPool
  -- (2026-11-04, the lease-expiry plan's Part C) the lease subsystem's slot
  -- (restart) at the snapshot `NewLessor` recovered of the image's `lease` bucket
  ihave HLsrv : lease.srvInvAt s ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) m
      (lease.recMap (recs.zip ls), ∅, lease.recTTLs minTTLsecs recs) $$ [HpeerRt HlessRd HlPool' HlAt0]
  · iapply lease.srvInvAt_intro
    iframe HpeerRt HlessRd HlPool'
    simp only
    rw [Hγl]
    iframe Hlmode HlAt0
  -- (2026-11-04, R2b-3d) what the stop needs of the construction (the stop's slot, `srvStop.keep`): the raft loop's
  -- stop claim, the registry's authority, the lessor's stop right, the WAL's directory
  -- (2026-11-05, R2b-3d gap 4) the apply thread's reader of the store (`apply.kvOwn`'s, below), and
  -- the rest of the store's readers kept for the stop (until then dropped)
  -- the compactor's reader token, kept for the stop at any retention (M6b-1, 2026-12-10: a compactor
  -- holds the store's `Rev` right instead, `mvccRevTok`; until then kept only when there was no compactor)
  ihave HrdKeep : mvcc.api.mvccReaders γm (srvKeepRdN + 1) $$ [HrdKeep HrdC]
  · iapply (hRS γm _ _).2; iframe HrdKeep HrdC
  -- (no-mode N3 m5a) the store's cost field and its `Authenticate` side, as a first start's
  ihave #HBF : iprop(□ srvAuthStoreOn s M RD) $$ []
  · iintro !>
    ihave ⟨⟨%c, #Hc⟩, #Hau⟩ := Hbc $$ %(by rw [HM0.1])
    iunfold srvAuthStoreOn
    iexists astl, c
    rw [← Hastl]
    iframe authStore Hc Hau
  ihave HStopK : srvStop.keep (GF := GF) s cfg
      ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF)
      γrn γk $$ [Hrsc Hrauth HMc Hmsmeta Hlstop HrdKeep Hwarea HrDirs HdfT]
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
    isplitl [Hrauth HMc Hmsmeta]
    · rw [show γrn.node.reg = MemStorReg.memStorRegName (GF := GF) by rw [Hrn1]; rfl]
      iexists _
      iframe Hrauth
      -- (AR-10 graceful, 2026-12-03) the image's cells and the restarted storage's, out of its
      -- `memStorMeta` (until then dropped here), absent from the image's registry (`bootOkR`'s `HMn`)
      icases memStorMeta_cell _ _ _ $$ Hmsmeta with ⟨%n, Hcell⟩
      iapply memStorCells_insert _ _ _ n HMn $$ [HMc Hcell]
      iframe HMc Hcell
    iframe DataDirS DedicatedWALDirS
    isplitr [Hwarea HrDirs HdfT]
    · iexists rvr.raftNodeConfig'.storage'
      iframe storageC
      ipureintro
      rw [Hrnν]; exact HwDir
    -- (AR-10 graceful rows, 2026-12-03) the WAL area's share at the reopened WAL (`wal.restartOk_startRK`'s,
    -- option A)
    isplitl [Hwarea]
    · rw [Hrnν]; iexact Hwarea
    -- (AR-10 graceful rows, 2026-12-03) the data and member directories (`bootOkR`'s `HrDirs`); (row 6b-2) the
    -- defragmentation names `bootstrap` gave back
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
    (⟨t, c⟩ : SrvTr GF), σ.base.term', A, D, ρ.rd.raft.raft.boot.length
  isplitr
  · icases HM with %HM; ipureintro; exact ⟨hγs, HM.2.1 trivial, Hrel, Hγl⟩
  isplitl [HsvStk]
  · iexact HsvStk
  iframe Hserve HSV HMon HCR Hrc Hnm HtokP HServe
  iframe ClientCertAuthEnabledS HStopK HBF HrootAt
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
  -- (restart) the post: `srvBuiltR` (= `srvBuiltRC .off`), `wp_proofG`'s assembly of `srvBuiltG`
  -- retargeted at `srvBuiltRC`'s rows (handoff, "B2 proof in progress"), and the lessor's records
  isplitr [HLsrv]
  rotate_left
  · iexists recs, ls, minTTLsecs
    iframe HLsrv
    ipureintro
    rw [rbData_real_lookup d D _ (by decide)] at hrecs
    exact ⟨hrecs, Hls⟩
  have hργ : ρ.rd.raft.raft = γ := by rw [HρRaft]
  have hpre : ρ.rd.raft.pre = [] := by simp [HρRaft]
  have hidr : γrn.id = id := by rw [Hrn5, Hrid]
  unfold srvBuiltR srvBuiltRC
  simp only [AuthC.isOn]
  ihave #HsCIρ : isServerCI (GF := GF) s γA cil ρ.rd.raft.raft.cl TRow.triv (srvLink ρ.rd.raft.raft ρ.lw) $$ []
  · rw [HρRaft]; iexact HsCI
  iframe Htpp' HsCIρ Hrdone Hcci Hwci Hai Hti Hcmi Hrn Hrvkb Hwth Hwtl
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
    unfold srvFieldsBuilt
    try dsimp only [SrvLent.tmhOpt]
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
  · -- `#Hrdb`: with the KV's rows (`srvReadBuilt`, not `NK`), the store's log at the image's
    iexists { (⟨null, GoInterface.nil, lease.lessorIface lp, ast, cfg.Logger',
      cfg.WarningApplyDuration', GoInterface.nil, null, fcn, null⟩ : ReadFields) with
      kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws }
    unfold srvReadBuilt
    dsimp only
    iframe kv HisKV firstCommitInTerm Hast Hti WarningApplyDurationS lessor authStore lg
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply isApplyLessor_legacy; iExactEq Hapl; rfl
    isplitr
    · iexact Hzlg
    iexists kvModel ρ.rd.kv A
    iframe Hlb0
    ipureintro; exact ⟨by have := h0A.length_le; simpa using this, hkA.1⟩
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
    -- (M6b-1 step 4) the store's log at the image's (`writer_facts`'s floor), at least `[[], []]` (`h0A`)
    iunfold srvRevLb
    iexists kvModel ρ.rd.kv A
    iframe Hlb0
    isplitr
    · imodintro; iexact Hnx0
    ipureintro; have := h0A.length_le; simp only [List.length_cons, List.length_nil] at this ⊢; omega
  isplitr
  · -- `#Hsab`
    unfold srvApplyAllBuilt
    iexists _
    iframe NHmsc Hinfl
    isplitr
    · iexists γrn
      iframe NHmsci HNodeC HstepI
      isplitr
      · ipureintro; simp [Hrn1, HρRaft]
      rw [hidr, ← Hid]; iexact memberID
    isplitr
    · iexists (transportIface t), γn, id, srvTrKey γn γk, iprop(False)
      iframe Htrf Htrall
      ipureintro; rw [Hγn.1, ← hργ]
    ipureintro; exact ⟨Hc0, Hlog0⟩
  isplitr
  · -- `#Hkvi` (`srvKVInvsU`'s, as the component's; m5a: at `.on γa`, as `NewServer`'s on arm)
    iapply (srvKVInvsM_C (GF := GF) (.on γa) s _ ρ.rd).1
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
    refine ⟨?_, rfl, ?_⟩
    rotate_left
    · simp [Hrn6]
    unfold srvErM
    simp only
    exact (srvCM_agree ρ _ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A) hγs).symm
  isplitl [Hrunh]
  · iunfold named; iExactEq Hrunh; rfl
  isplitr
  · ipureintro; exact Hdisk
  isplitr
  · ipureintro; exact Hslg
  isplitr
  · rw [hidr, ← Hid]; iexact memberID
  isplitr
  · ipureintro
    rw [hidr]
    try rw [hργ]
    unfold SrvRaft.cfg
    rw [Hrvs, GMap.elem_of_list_to_set, ← Hrid]
    exact Hrmem
  isplitr
  · unfold srvMetaSnap; rw [show ρ.rd.raft.raft = γ by rw [HρRaft]]; iexact HmetaSnap
  isplitr [Hsend w applyWait done stop stopping ctx cancel read leaderChanged leasePrimaryKickC leaseConf SnapshotCountS SnapshotCatchUpEntriesS wg wgMu Hcmown Hnot Hlr3 Hlr4 Hfcr HWreg Hwtok]
  · -- `HBr`: the restart point (`srvBuiltRestartR .off` at `P := A.take σ.b`)
    iunfold srvBuiltRestartR
    iexists List.take σ.b A
    rw [Hrna0]
    iframe Hloop Happly
    isplitr
    · ipureintro; exact ⟨List.take_prefix _ _, HlastT⟩
    isplitl [HsnapR]
    · iexists msR
      iframe HmsR
      iExactEq HsnapR
      rw [Hrn1, Hrn8]
      rfl
    isplitr [HsnapB]
    rotate_left
    · iExactEq HsnapB; rfl
    -- the apply thread's resources at the image's log `A` (`applyBuiltR .off`, P3's table)
    iunfold applyBuiltR
    -- (AR-9) the state loaded or not, with its load supply
    ihave #HsupT' : ciLoadSup ρ.rd.raft.raft.cl γA ⟨kth, γA.m0.1, γA.m0.1, false⟩ $$ []
    · rw [show ρ.rd.raft.raft = γ by rw [HρRaft]]; iexact HsupT2
    have hci : ciEff γA kth = i := by
      unfold ciEff
      rcases Hkth with h | h
      · split <;> (try rw [h]) <;> exact Hm0.2.1
      · rw [if_pos h]; exact Hm0.2.1
    iexists ⟨kth, γA.m0.1, γA.m0.1, false⟩, W64 0, W64 0, false, i, srvAuthSt0
    -- (keepfix (c)) the apply thread's mirror, `bootOkR`'s seed
    ihave Hrt' : ciRaftTerm (GF := GF) γA.ci γrn.t0 $$ [Hrt]
    · rw [Hrnt0]; iexact Hrt
    iframe Hthr Happ Hrt' Hlr5 HrdApp Haown forceDiskSnapshot HsupT'
    isplitr
    · ipureintro
      have hlt := List.length_take_le σ.b A
      unfold loopOk
      refine ⟨⟨rfl, ?_⟩, hci.symm, ?_⟩
      · dsimp only
        rw [hci, Hm0.2.1]
        word
      · have := HiA; simp; word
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
    isplitl [Hbmr]
    · unfold srvBemuReaderAt; iexact Hbmr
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
    isplitl [uberApply Hulate HAR Hw0 HmB Hlk Hopn Hcr0 HRD2 Hlrd2 Hlrvk Hdom Hlown Hlt1 HWt]
    · -- the uber-applier (`wp_proofG`'s `Hua`, at the restart's KV state)
      ihave #Haus : apply.envAus ({ kv := interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #ws, γ := γm, γs := E₀.γs, Nx := srvApi.kvNx ρ.rd, Pk := fun _ => batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P), f := hook, RD := RD, γrev := E₀.γrev, authMode := M, authOff := hMoff, FS := srvFS s, ciC := srvCiC γA cil, RO := srvRestOwnH M d.γB bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot))), RW := iprop(False), γbe := γbe, γlv := γlv, γl := γlk, Cp := kvCpAt ρ.rd, BkTie := srvBkTie ({ d with cm := true } : mvcc.KBReal), cret := ρ.rd.kv.cret, lm := ρ.rd.kv.lm, adminGate := (ρ.rd.kv.au = true), γlt := γlt, Wt := srvApi.winTok γwt, stq := (1 : Qp).half.half.half, NxT := srvNxT γ ρ.lw, γcl := γcl, γck := γA.ph.ck, γok := d.γB.okf, LR := srvLR s ρ.rd.kv γcl γbe γlv (decide (ρ.rd.kv.lm ≠ .none)), LE := srvLessorEpoch s ρ.rd.kv (mvcc.api.mvccLeases γm), LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none)), GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv, mt := ρ.rd.kv.lt.mt, rawTag := if ρ.rd.kv.lm = .revocable then some (δjournal,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases γm) ρ.rd) else none } : apply.AEnv GF) (srvApi.srvChan γA ρ.lw) $$ []
      · -- (auth-lease S4 item 7b F4) the builders with the lessor-window tie (`envAus_tie`, at `stq = ¼`)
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
          rw [Hci]
          iexists ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #cil⟩
          isplitr
          · ipureintro; rfl
          iintro !> %C %x %HC
          obtain ⟨cq, cst, cb, crt, hC, hcp, hld, hx⟩ := HC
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
              ileft; ipureintro; exact stLoaded_self_k0 γA cst hld
            iintro ⟨Hcst, Hcb, Hcrt⟩
            rw [hld]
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
        -- (#90 S7b, pg34) the applied index's invariant, allocated above (`srvIndices_allocR`)
        iexists ρ.rd; iexact Hai
      icases Hul with ⟨#Hui, Huo⟩
      iexists ua
      iframe uberApply
      isplitl [HAR]
      · -- (m5a) the row at `.on γa` (`acRes_any`): the base applier's auth layer (as `NewServer`'s, E3k) and
        -- the auth apply resource
        iapply (acRes_any (.on γa) s _ ua srvAuthSt0).2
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
      -- (auth-lease S4 item 7b F4) at the apply thread's window `wb` (none when no lease is granted)
      iunfold srvApplyKVW
      iexists wb
      isplitr
      · ipureintro; exact Hwb
      iunfold apply.applyKV
      simp only [restartKV]
      iexists up
      isplitr
      · ipureintro; exact Hua
      isplitl [Huo]
      · icases HM with %HM'
        have hchR := kvChainAt_restored (on := true) ρ.rd.kv A Hc0 Hch0 (kvAlarms_noSpaceOnlyOn (W64 0) Hpl0)
        iExactEq Huo
        rw [← hchR]
        simp only [apply.AEnv.authOn, HM'.1]
        first | done | rfl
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
      iexists (appliedTableM ρ.rd A).ids
      isplitr
      · iapply leasesKnown_noLease _ _ hnl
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
    isplitl [Hrev]
    · unfold revAuth
      iexists ∅
      iframe Hrev
      ipureintro; intro k hk; simp at hk
    isplitl [Hrdat]
    · iExactEq Hrdat; simp [Hγl]
    isplitr
    · iExactEq Hal0; rfl
    isplitl [Hkhi2]
    · -- (m5a) the merged model's state at the image's log: the start's auth state (`HauA0`)
      simp only [AuthC.isOn, kvRunM]
      unfold kvRunAtOn kvAppliedOn kvAppliedLOn
      simp only [restartKV]
      iframe HAr HkcA Hkhi2
      ipureintro
      have e : kvFold ρ.rd.kv A =
          (srvAuthSt0, kvModel ρ.rd.kv A, kvLeases ρ.rd.kv A) := Prod.ext HauA0 rfl
      simp only [e]
      -- (#89 piece E) the restart's chain is `kvChainAt` of the image's log
      simp [Hc0, HρRaft]
    isplitl [Hrbo Hmem HalOn HauthOn HleOn HclBe HltS HlEv Htag HclA Hck HokO Hleh]
    · -- the rest buckets at the image's log (`srvRest_restart`)
      -- (the claim tie's ghost) the rows, and the apply thread's half of the claim ghost at the image's log's
      -- claim (`loadLeaseClaim`'s)
      iunfold srvRestM
      isplitr [Htag HclA Hck HokO Hleh]
      rotate_left
      · isplitr [Htag]; rotate_left
        · iExactEq Htag; rfl
        iapply (apply.claimHalf_split _ _).2
        isplitl [HclA]
        · iExactEq HclA
          first | rfl | simp [srvClaimM, hpre]
        -- (claim tie step 4) the backend's claim-key ghost's half (`bootOkR`'s `Hck`), at the image's claim
        · have hA3 : claimOfP d.P D = srvClaimM ρ.rd A := by
            rw [claimOfP_KB d D]; exact HclD'
          isplitl [Hck]
          · iExactEq Hck
            rw [hA3]
          -- (G1(a) part 2) the open-value keys' flag's half, back from the loader at `0`
          isplitl [HokO]
          · iexists 0; iunfold backend.okOwn at HokO; first | iexact HokO | (iExactEq HokO; rfl)
          -- (ruling 1) the apply thread's half of the lessor's epoch, `NewLessor`'s at `0`
          · ihave #HlpinsW : srvWPins (GF := GF) ρ.rd.kv γl $$ []
            · isplitl []
              · iexact Hlpins
              · iframe HltPin HlsPin
            iapply (srvLessorEpoch_intro s lp ρ.rd.kv (mvcc.api.mvccLeases γm) 0 _ (Nat.zero_le _)); rw [Hγl]
            iframe lessor Hlinv Hleh HlpinsW HlPool Hlee
            -- (S5c of the promise ghost, ledger 2026-12-10 pg19) a restart is not revocable (`Hlmr`)
            iintro %hlm
            exact absurd hlm Hlmr
      iapply (srvRestM_restart _ ρ.rd A D d M bc.cl' (srvObjsOn alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot)))
        (W64 0) γ.boot rfl hpre Hc0 (by rw [HρRaft]) (by first | exact Nat.le_refl _ | simp [HρRaft] | (rw [HρRaft]; exact Nat.le_refl _)) HbkR
        (fun h => Hng h))
      iframe Hrbo Hmem
      isplitl [HalOn HauthOn HleOn HclBe]
      · iapply srvObjsOn_intro alst astl lp bc.cl' d.be (membership.memUrls (memBoot γ.boot)) (kvAlarms (W64 0) A)
          (kvAlarms_noSpaceOnlyOn (W64 0) Hpl0) $$ [$HalOn $HauthOn $HleOn $HclBe]
      isplitl [HltS]
      · iunfold apply.ltHalf
        simp only [apply.AEnv.lg_eq, KVNames.lg_fold]
        cases ρ.rd.kv.lg
        · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
        · simp only [↓reduceIte]; iexact HltS
      isplitr
      · unfold srvGrantIf srvGrantable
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
      isplitr
      · unfold srvReqsIf
        simp only [apply.AEnv.lg_eq, KVNames.lg_fold]
        by_cases hlg : ρ.rd.kv.lg = true
        · simp only [hlg, ↓reduceIte]
          iapply (srvReqs_of_recs _ _ recs (appliedTableM_nodup ρ.rd A) hperm)
          rw [Hγl]
          iexact HlReq
        · simp only [hlg, Bool.false_eq_true, ↓reduceIte]; itrivial
      iexists recs.map (·.1)
      isplitl [HlEv]
      · iunfold apply.everOwn
        simp only [apply.AEnv.lg_eq, KVNames.lg_fold]
        cases ρ.rd.kv.lg
        · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
        · simp only [↓reduceIte]; rw [Hγl]; iexact HlEv
      ipureintro
      refine ⟨fun h => ?_, fun _ u hu => appliedTableM_ids_granted ρ.rd hpre A u (hperm.subset hu)⟩
      rcases hGA with h' | h'
      · have h2 : ρ.rd.kv.lg = false := h
        rw [h2] at h'; cases h'
      · exact h'
    isplitl [Htlive]
    · -- the apply thread's membership resource at `A` (`srvMemOk` from the peer URLs, P5)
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
        · -- (2026-12-11) the apply thread's members at the start: the recovered ones
          ipureintro
          rw [Hc0, hpre, List.nil_append]; first | exact HmdB | (rw [restModelAt_len]; exact HmdB) | (simp only [restModelAt_len]; exact HmdB) | (rw [restModelAt_eq_take, List.take_of_length_le (Nat.le_refl _)]; exact HmdB)
        ipureintro
        -- (2026-12-12, ledger d8152dcf9a/4d3ef33b1ec) the directory at the boot members' URLs (`ccDirOk`), the
        -- recovered members' (`restart_peerURLs`)
        refine ccDirOk_of_mem _ _ _ _ HmdB Hdirok Hdirps.1 ?_
          (fun k => by first | exact Hpurl k | (rw [hργ]; exact Hpurl k) | (rw [HρRaft]; exact Hpurl k) | (simp only [hργ, HρRaft] at Hpurl ⊢; exact Hpurl k))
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
      · apply srvMemOk_of_keys _ _ _ (by first | exact Nat.le_refl _ | simp [hργ] | simp [HρRaft] | omega) (srvMemOk_boot _ _ ps (by rw [HρRaft])
          (by rw [hργ]; unfold SrvRaft.cfg; rw [Hrvs]) Hrnodup Hdirps.2 (by rw [hργ]; exact Hrbok) (by first | exact Nat.le_refl _ | simp [hργ] | simp [HρRaft] | omega))
        intro f
        rw [hpre, List.nil_append, List.append_nil, restModel_nil, hργ, Hc0]
        have := congrArg Option.isSome (Hpurl f)
        simpa [restBoot] using this
      · unfold SrvRaft.cfg
        rw [Hrvs, GMap.elem_of_list_to_set, Hid, ← Hrid]
        exact Hrmem
    -- (m5a) the token rights (`HTR`), at the image's index: `ciEff γA 0 = γA.m0.1 = i` (`Hm0`, `hci`)
    have hk : uint.Z (ciEff γA (W64 0)) ≤ uint.Z (ciEff γA kth) := by
      rw [hci]; unfold ciEff; rw [if_pos rfl, Hm0.2.1]; exact Int.le_refl _
    iapply (acTok_mono ρ.rd.raft (.on γa) (ciEff γA (W64 0)) (ciEff γA kth) hk)
    iexact HTR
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
    ipureintro; intro hm; exact absurd (by rw [HρRaft] at hm; exact hm) Hnsm
  isplitl [wg]
  · iexact wg
  isplitl [wgMu]
  · iexact wgMu
  isplitl [Hcmown]
  · iexists _; iexact Hcmown
  isplitl [Hnot]
  · iexact Hnot
  isplitl [Hlr3]
  · iexact Hlr3
  isplitl [Hlr4]
  · iexact Hlr4
  isplitl [Hfcr]
  · iexists fcn
    iframe firstCommitInTerm Hfcr
  isplitl [HWreg]
  · iunfold srvWTBudget; iexists γp
    iframe HWA0 HWreg
    iapply HWBp; ipureintro; rfl
  iexact Hwtok


/-- **`NewServer.specRAt`'s proof as the linker takes it** (D6 T4, 2026-11-24: the callee of the crash
restart's `NewServer.wp_proofC`; as `wp_proofR` below, which is its graceful instance) (restart S6 B2, 2026-11-14, a form): the
callees of `NewServer.wp_proof` less three of the compaction mode's four (`Compact`, since M6b-1 step 4), `NewServer.wp_proofRG` at the
auth mode on (m5a: `hTP`, the uber-applier's kit `hKit`), as `NewServer.wp_proof` builds `wp_proofG`'s. -/
theorem NewServer.wp_proofRAt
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
    -- (m5a) the token provider and auth store with auth on (`srv_auth_tp_on`, linked in `Results`)
    (hTP : authSrvTPBuiltH (GF := GF) (hG := hG))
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
    -- (M6b-1 step 4, 2026-12-10) the store's persistent `Rev` right, which a compactor's calls borrow (`srvCompactR`)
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
    (h94 : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    -- (the lease-revoke plan, 2026-10-31) the lessor's `Revoke`, for `isApplyLessor`'s clause
    (h95 : lease.lessor.Revoke.specDomain (GF := GF) (hG := hG))
    -- (2026-11-01, J8a-5) the alarm store's `Get` with no alarm, for the uber-applier's construction
    (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG))
    -- (R-D1, 2026-11-04) the error paths' `b.Close()` (until then `bootOk`'s `#Hclose`)
    (hBSC : bootstrappedServer.Close.spec (GF := GF) (hG := hG))
    -- (M6b-1 step 4, 2026-12-10) the compactor's run precondition's `Compact` (`compactableOk_server_mode`)
    (hCmpS : EtcdServer.Compact.spec (GF := GF) (hG := hG))
    -- (cluster-writers, 2026-12-08) the cluster's remaining apply rows, proved (until then `bootOk`'s `Hisc`)
    (hClR : clusterRestLaw.spec (GF := GF) (hG := hG))
    -- (2026-12-11) `Members()` of the apply thread's members (the AddPeer loop; `members_wp_dir`)
    (hMem : membership.RaftCluster.Members.specMem (GF := GF) (hG := hG)) :
    NewServer.specRAt (GF := GF) (hG := hG) :=
  NewServer.wp_proofRG h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h10d h11 h12 h13 h14 h15 h16 h17 h18 h19
    h20 h21 h22 h23 h24 hTP hKit h26 Hp Hr hsh hfresh hopen hrest hRS hRevOf hRevP hCR
    hSR h27 h28 h29 h31 h32 h33 h34 hLLC h35 h36 h37 hRCV h38 h39 h41 hPeerStop hRemoteStop h42 h46 h47 h48
    h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72
    h73 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84 h85 h86 h86d h86e h86f h86g h86h h87 h88 h89 h90
    h91 h92 h93 h94 h95 hAG hBSC hCmpS hClR hMem


/-- **`NewServer.specR`'s proof as the linker takes it** (restart S6 B2, 2026-11-14, a form): the
callees of `NewServer.wp_proof` less three of the compaction mode's four (`Compact`, since M6b-1 step 4), `NewServer.wp_proofRG` at the
auth mode on (m5a: `hTP`, the uber-applier's kit `hKit`), as `NewServer.wp_proof` builds `wp_proofG`'s. -/
theorem NewServer.wp_proofR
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
    -- (m5a) the token provider and auth store with auth on (`srv_auth_tp_on`, linked in `Results`)
    (hTP : authSrvTPBuiltH (GF := GF) (hG := hG))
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
    -- (M6b-1 step 4, 2026-12-10) the store's persistent `Rev` right, which a compactor's calls borrow (`srvCompactR`)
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
    (h94 : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    -- (the lease-revoke plan, 2026-10-31) the lessor's `Revoke`, for `isApplyLessor`'s clause
    (h95 : lease.lessor.Revoke.specDomain (GF := GF) (hG := hG))
    -- (2026-11-01, J8a-5) the alarm store's `Get` with no alarm, for the uber-applier's construction
    (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG))
    -- (R-D1, 2026-11-04) the error paths' `b.Close()` (until then `bootOk`'s `#Hclose`)
    (hBSC : bootstrappedServer.Close.spec (GF := GF) (hG := hG))
    -- (M6b-1 step 4, 2026-12-10) the compactor's run precondition's `Compact` (`compactableOk_server_mode`)
    (hCmpS : EtcdServer.Compact.spec (GF := GF) (hG := hG))
    -- (cluster-writers, 2026-12-08) the cluster's remaining apply rows, proved (until then `bootOk`'s `Hisc`)
    (hClR : clusterRestLaw.spec (GF := GF) (hG := hG))
    -- (2026-12-11) `Members()` of the apply thread's members (the AddPeer loop; `members_wp_dir`)
    (hMem : membership.RaftCluster.Members.specMem (GF := GF) (hG := hG)) :
    NewServer.specR (GF := GF) (hG := hG) :=
  NewServer.specR_of_RAt <| NewServer.wp_proofRG h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h10d h11 h12 h13 h14 h15 h16 h17 h18 h19
    h20 h21 h22 h23 h24 hTP hKit h26 Hp Hr hsh hfresh hopen hrest hRS hRevOf hRevP hCR
    hSR h27 h28 h29 h31 h32 h33 h34 hLLC h35 h36 h37 hRCV h38 h39 h41 hPeerStop hRemoteStop h42 h46 h47 h48
    h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72
    h73 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84 h85 h86 h86d h86e h86f h86g h86h h87 h88 h89 h90
    h91 h92 h93 h94 h95 hAG hBSC hCmpS hClR hMem

end proof

end EtcdGrove
end Perennial
