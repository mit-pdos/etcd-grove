/- Lean-first (no Rocq counterpart).

**Selected-owner `recoverSnapshot` and `bootstrapBackend(cfg, true)` over an abstract WAL VSE contract**
(I-W, I-B, I-S, I-L; 2026-12-13; codex-1 #92 7685082831):

* Preserves plain `applyThread` (at `1/2`), `bootView`, `BModeF`, `recInv`, `storage.OpenBackend`, and
  `BootstrapBackendVse.lean` unchanged.
* Ports both `md0 : ApplyNames → ApplyPhys → BModeF` and `bmJ : w64 → Data → ApplyNames → ApplyPhys → Fs.Ino → BModeF`
  (with `bootOpenLawRP` / `bootOpenLawRFP`), so the pending-guard mode can depend on the freshly allocated
  `(γA, π0)` / `(γA, πJ)` before open.
* Uses `consistentIndex.SetBackend.specNC` + caller-supplied `SwapAu` at both swap sites:
  - First open (`md0`): deposits `dghostVar π0.wr 1 false` into `md0`'s `KB`, swaps `γ0.cur` to `futPhys π0 γB`
    inside `SetBackend.specNC`'s AU (`ci_swap_bootR_E` + `applyThread_splitQ`), leaving `applyThreadQ γA (1/4)`.
  - Recovery arm (`bmJ`): agreement-only reads (`bootMetaAt_gateQ`, `Tie`, `vse_wp_ci_resetQ`, `wp_ci_getAtQ`) run
    at `applyThreadQ`; at rename, `SwapAu1` recovers full `applyThread γA s` from `Qo1` (where the caller retired
    the previous owner via `writer_pending_sync`) before `bmJ`'s `SetBackend.specNC` swap, returning
    `bootBackendRowsRXQ ... (1/4)` (including `bootMetaAtRT0Q`).

Proof tier. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.recoverSnapshot
public import Proof.go_etcd_io.etcd.server.v3.storage.RecoverSnapshotBackendPlain
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.ValidSnapshotEntriesTorn
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.newestSnapshotEntry
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__WALDir
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.ReadAllCallees
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__GetIndex
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndexCC
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__String
public import Spec.google_golang_org.protobuf.proto.CloneWalCs
public import Spec.google_golang_org.protobuf.proto.SizeSnapshot
public import Spec.go_uber_org.zap.Uint64
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__ConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendRestartAt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBackendLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootKB
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.NewConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.storage.NewBackendHooks
public import Spec.go_etcd_io.etcd.server.v3.storage.OpenBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenBackendPlain
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendLemmas
public import GooseLang.Ext.Fs.NoErrSpecsOpenDir
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__BatchTx
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafePut
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeRange
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.CreateMetaBucket
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__ID
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__Name
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__IsSafeRangeBucket
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__BackendPath
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Size
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__SizeInUse
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootMetaView
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Close
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.Validate
public import Spec.github_com.dustin.go_humanize.Bytes
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Error
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.syncBackendDir
public import Proof.os.SharedExt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyThreadQ
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CISaved
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetBackendNC

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

private instance vseSel_walSnapsAt_persistent (ps : List Loc) (snaps : List (w64 × w64)) :
    Persistent (walSnapsAt (GF := GF) ps snaps) := by unfold walSnapsAt; infer_instance

end proofs

end EtcdGrove
end Perennial
