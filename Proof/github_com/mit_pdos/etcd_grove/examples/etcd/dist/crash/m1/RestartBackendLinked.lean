/- Lean-first (no Rocq counterpart).

**W06 C2/3 data side: `dataR.bootstrapBackend.spec` at the born store (`X04.restart_backend`)**
(I-B, I-S, I-W, I-F; 2026-12-13; codex-1 #92 7679359049).

Linking tier:
* `storage.wp_OpenBackendIn` and `storage.wp_RecoverSnapshotBackendPrIn`: link the `rbOwnIn`-preserving
  backend/storage open chain (`newBackend.wp_proofIn` → `New.wp_proofIn` → `storage.newBackend.wp_proofIn` →
  `OpenBackend.wp_proofIn` → `OpenSnapshotBackend.wp_proofIn` → `RecoverSnapshotBackend.wp_proofPrIn`).
* `wp_bootstrapBackendVse`: links `bootstrapBackend.wp_proofVse` + `recoverSnapshot.wp_proofVse` +
  `metaSnap_rdTrue` + `metaRT0_real` + `wp_OpenBackendIn` + `wp_RecoverSnapshotBackendPrIn` at `rd = true`.
* `dataR.bootstrapBackend_holdsB`: proves `dataR.bootstrapBackend.spec` over `bootstrapBackend.specVse`,
  `existHalfIff.law`, `bornRestartBootOpenLaw`, and `BornRestartRecData` (the RT0 observation `bootMetaAtRT0` is
  the rows' `#HbootRT0`, made at the open by `bootstrapBackend.metaRT0_real`, W68 lead 3):
  - Entry (`bornRestartEntry`): opens `dataStoreB` at `BornPh.rest none none`, uses `bootClosed` (`3 ≤ n`)
    to get `d.db = some D0`, calls `restCB_facts` BEFORE `restCB_lend` for `dbCertS`, reads `optLb WLb d.prov`,
    proves `D0 ≠ ∅` (works even at index 0) and all image facts via `dbCertS_restartImgFacts`.
  - `fileutil.Exist`: `bornExistHalf_true` produces `XE b = ⌜b = true⌝`, spent at `X04.w06_vse`.
  - First open (`OpenBackend`): reuses `bornOpenGlue_holds` at `isRestart = true` with `dataOpen0KC`.
  - Empty-snaps arm: eliminated by `PostEmpty := False` (`X04.w06_vse`).
  - Kept arm (`p.1 ≤ m0.1`): completely discharged (`bornROpen_runName_closed`, `bootBackendNewIn_of_newPostKMIn`,
    `SDK` via `monoNatLbOwn γf`, `dbCertS_restartImgFacts`, `ownSnapCC` → `snapOptCC` + `recoveredSnapShape`,
    `D0 ≠ ∅` → `bk.beExist' = true`).
  - Recovery arm (`m0.1 < p.1`): takes `p.1` via `bornRestartTake` (`bornROpen_runName_closed` + `bornRun_tkSaved`
    + `bornTakeAtCeiling`), gets `Dj`, `snapHeldQ`, `□ img L p.1 Dj`, `metaIs`, `srvCIPair`, delegates rename +
    reopen + provenance to `BornRestartRecData`, and derives all image facts for `Dj` via `dbCertS_restartImgFacts`.
* `X04.restart_backend`: instantiates `dataR.bootstrapBackend_holdsB` at the member (`member c d bl i (pinInputs a)`,
  `seamWI`, `seamDM`) over `X04.w06_vse` (premise-free since WAL lead 72), `hBootOpen`,
  and `bornRestartRec_bundle`, producing the exact `hBackend` hypothesis of `X04.restart_after_snapshot`.
* `X04.restart_after_backend`: plugs `X04.restart_backend` directly into `X04.restart_after_snapshot` to yield
  `imgRestart.law`. -/
module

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
set_option maxHeartbeats 2400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-! ### Part 1: Linked `rbOwnIn`-preserving backend/storage/VSE stack -/

section linkedStack
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [HasExt reflectExt] [HasExt idIssueExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

theorem backend.wp_newBackendIn [HasExt reflectExt] :
    backend.newBackend.specIn (GF := GF) (hG := hG) :=
  backend.newBackend.wp_proofIn backend.wp_newBoltLoggerZap backend.BackendConfig.wp_mmapSize
    zap.wp_NewNop zap.wp_String zap.wp_Error zap.Logger.wp_Panic backend.wp_newBatchTxBuffered
    backend.backend.wp_run bbolt.wp_Open

theorem backend.wp_NewIn [HasExt reflectExt] :
    backend.New.specIn (GF := GF) (hG := hG) :=
  backend.New.wp_proofIn backend.wp_newBackendIn

theorem storage.wp_newBackendIn [HasExt reflectExt] :
    storage.newBackend.specIn (GF := GF) (hG := hG) :=
  storage.newBackend.wp_proofIn backend.wp_DefaultBackendConfig config.ServerConfig.wp_BackendPath
    zap.Logger.wp_Info zap.wp_Int' zap.wp_Duration backend.wp_NewIn

theorem storage.wp_OpenBackendIn [HasExt reflectExt] :
    storage.OpenBackend.specIn (GF := GF) (hG := hG) :=
  storage.OpenBackend.wp_proofIn config.ServerConfig.wp_BackendPath _root_.Perennial.time.wp_Now
    _root_.Perennial.time.wp_Since _root_.Perennial.time.wp_After zap.wp_String zap.wp_Duration
    zap.Logger.wp_Info storage.wp_newBackendIn

theorem storage.wp_OpenSnapshotBackendIn [HasExt reflectExt] :
    storage.OpenSnapshotBackend.specIn (GF := GF) (hG := hG) :=
  storage.OpenSnapshotBackend.wp_proofIn raftpb.SnapshotMetadata.wp_GetIndexCC
    snap.Snapshotter.wp_DBFilePath fmt.wp_Errorf os.wp_Rename config.ServerConfig.wp_BackendPath
    filepath.wp_Dir storage.wp_syncDir storage.wp_OpenBackendIn

theorem storage.wp_RecoverSnapshotBackendPrIn [HasExt reflectExt] :
    storage.RecoverSnapshotBackend.specPrIn (GF := GF) (hG := hG) :=
  storage.RecoverSnapshotBackend.wp_proofPrIn schema.wp_ReadConsistentIndex
    raftpb.SnapshotMetadata.wp_GetIndexCC zap.wp_Uint64 zap.Logger.wp_Info backend.backend.wp_Close
    config.ServerConfig.wp_SnapDir snap.wp_New storage.wp_OpenSnapshotBackendIn

end linkedStack

/-! ### Part 2: Generic `dataR.bootstrapBackend_holdsB` over `bootstrapBackend.specVse` -/

namespace etcd_dist
namespace Skel

open Perennial.EtcdGrove.Robust (atCtxD dataBkPath SDK)

/-! ### Part 3: Member-level linking (`X04.restart_backend`) -/

section member
open Iris.ProgramLogic Robustness Net etcdstart github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

variable [π : NetProtoGS]

end X04
end member

end Skel
end etcd_dist
end EtcdGrove
end Perennial
