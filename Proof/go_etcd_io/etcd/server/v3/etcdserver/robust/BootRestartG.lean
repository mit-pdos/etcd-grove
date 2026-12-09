/- Lean-first (no Rocq counterpart).

**`bootstrap`'s restart branch over a generic WAL lens and a generic backend open mode** (#92 M4 Bt, CORE; branch
`robust-m4-bt-core/2026-12-09`). The port of `bootstrap.wp_proofRestartBranchAt`/`wp_proofRestartRecoverAt`
(`bootstrapRestartBranch.lean`) to the crash restart's custody, generalizing B4-R's target `bootstrapCrashContractK`
(`CrashContractK.lean`, never proved) from the keep slot's rows to any lens:

* **the WAL** is lent through a lens (`Ph`, code's witness `Wt`, the rows `RowsT`/`RowsP`, the persistent `Sl` giving
  `srvFilesLent`), at the phase `o0` until `openWALFromSnapshot`'s drop moves it to `o1`; the probes are
  `wal.Exist.wp_filesLent`, `wal.Unsaved.wp_filesLent`, `bootstrapWalDirWriteable.wp_filesLent`
  (`RestartWalProbeLent.lean`, the fact `walRowAt` at `o0`), the WAL's open `bootstrapWALFromSnapshot.wp_filesLentG`
  (`robust/WalRestartBoot.lean`, the facts `walRowUnl`, `walRowDrop`, the handle step `hstep` with its result `PostW`);
* **the backend** is `bootstrapBackend.specRestartAtM` with its mode parameters (`Fx md0 i0 Qu0 Qc0 Qs Kp c2 s2 bmJ QuJ
  QcJ QrJ`) left generic: its laws are this theorem's pre conjuncts. (Lead's design decision) The WAL and the data are
  separate components: the WAL's files form `bootFwL` ignores the open's frame (code's WAL witness, the lent rows and
  the code-held part), so `specRestartAtM`'s two `□` frame conversions are identities.

Defs tier: every callee spec is a hypothesis. Status: see `SCAFFOLD.md`, section "M4 Bt-CORE".
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapshot
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendRestartAt
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapCluster
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapStorage
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedCluster__Finalize
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapRaft
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedBackend__Close
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapWalDirWriteable
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootClusterImageR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestPeers
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__MemberDir
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__WALDir
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__PeerDialTimeout
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.NewRoundTripper
public import Spec.github_com.dustin.go_humanize.Bytes
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Uint
public import Spec.go_uber_org.zap.Uint64
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.Error
public import Spec.fmt.ErrorfWrap
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndexCC
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetTermCC
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__String
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartFs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalProbe
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartWal
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartConf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartSnap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartImg
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartCore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalProbeLent
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartBoot

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The WAL's files form `bootstrapBackend` carries** (`specRestartAtM`'s `Fw`, lead's decision): code's witness at
the pre-open phase `o0`, the lent rows (`Sl`, persistent) and the WAL files' code-held part; the open's frame `Q` is
ignored (the WAL and the data are separate components), so the two frame conversions are identities.
`ValidSnapshotEntries` reads the WAL through it (`wal.ValidSnapshotEntries.specFilesAt` at this form: the store's
instance, not this file's). -/
def bootFwL {Ph : Type} (Wt : Ph → IProp GF) (Sl : IProp GF) (o0 : Ph) :
    IProp GF → WalA GF → w64 → w64 → StorContents → WalHist → IProp GF :=
  fun _ a _ _ _ _ => iprop(Wt o0 ∗ Sl ∗ walFilesH a)

/-- **The backend path's row of the restart's record** at the open's tag `t` (`bootOkRK`'s `Hpath`, word for word):
plain the whole claim, crash mode code's half (`srvRowShare`) in some directory. -/
def bootPathRow (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γd : DBNames) (t : Option Fs.Ino) :
    IProp GF :=
  match t with
  | none => backend.bPath γd (config.backendPathOf cfg.DataDir')
  | some _ => iprop(∃ J : Fs.Ino, backend.bPathQ γd (config.backendPathOf cfg.DataDir') srvRowShare J)

/-- **The path law** at an open's output (`openOutM … Qc i md`) with its inode tag: the record's path row at the tag
and the rest `Qk` (crash mode: the data component's witness the open's frame held), which the post returns. Plain
mode: `bPath` is a conjunct of the output (`Qk := True`); the slot's crash mode: `srvBPathQ_of_open0`. -/
def bootPathLaw (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Qc : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (i : Fs.Ino) (md : BModeF HasLC.hasLC GF) (Qk : IProp GF) : IProp GF :=
  iprop(□ ∀ (γB : BNames) (P : BParams) (W Pk : BNames → IProp GF),
    openOutM (config.backendPathOf cfg.DataDir') γB P W Pk cfg.UnsafeNoFsync' Qc i md -∗
    tagIno γB.db (md.at i).tagOf -∗ |={⊤}=> bootPathRow cfg γB.db (md.at i).tagOf ∗ Qk)

/-- **The handle step's result as the record takes it** (`hPostW`'s right side): the open WAL `h` at the area, its
`wal.restartOkL`, and the rest `PostH h` (the store's instance: the handle's one-shot, the store at `walRep h`, the
client's half, the history handle), which the post returns. -/
def bootWalPostG (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (id cid : w64)
    (σ : StorContents) (Hs : WalHist) (PostH : WalH GF → IProp GF) (w : Loc) : IProp GF :=
  iprop(∃ h : WalH GF, ⌜h.toWalA = a⌝ ∗ wal.restartOkL cfg id cid w h σ Hs ∗ PostH h)

end defs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable [walpb_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [raftpb_sem : go_etcd_io.raft.v3.raftpb.Assumptions]

universe u

open go_etcd_io.etcd.server.v3.etcdserver.cindex in
/-- **The callees of the restart branch** (`wp_proofRestartBranchAt`'s, with the WAL's through their lent forms: the
probes' plain specs that `…wp_filesLent` take, and `bootstrapWALFromSnapshot.wp_filesLentG`'s callees in place of
`bootstrapWALFromSnapshot.spec`; `bootstrapBackend`'s is the theorems' `hBack`). -/
structure bootRestartG.callees : Prop where
  hTouch : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], fileutil.TouchDirAll.spec (GF := GF) (hG := hG)
  hSnap : bootstrapSnapshot.spec (GF := GF) (hG := hG)
  hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
    wal.Exist.spec (GF := GF) walCodec walSrvMr
  hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
    wal.Unsaved.spec (GF := GF) walSrvMr
  hIDW : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
    go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.spec (GF := GF) (hG := hG)
  hClus : bootstrapCluster.spec (GF := GF) (hG := hG)
  hStor : bootstrapStorage.spec (GF := GF) (hG := hG)
  hImg : bootClusterImageR.spec (GF := GF) (hG := hG)
  hFin : bootstrappedCluster.Finalize.spec (GF := GF) (hG := hG)
  hBCS : buildConfStateFromV3store.spec (GF := GF) (hG := hG)
  hGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG)
  hGT : raftpb.SnapshotMetadata.GetTerm.specCC (GF := GF) (hG := hG)
  hCSS : raftpb.ConfState.String.spec (GF := GF) (hG := hG)
  hRaft : bootstrapRaft.spec (GF := GF) (hG := hG)
  hRows : bootClusterRowsR.spec (GF := GF) (hG := hG)
  hClose : bootstrappedBackend.Close.spec (GF := GF) (hG := hG)
  hMemberDir : config.ServerConfig.MemberDir.spec (GF := GF) (hG := hG)
  hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG)
  hPDT : config.ServerConfig.PeerDialTimeout.spec (GF := GF) (hG := hG)
  hNRT : rafthttp.NewRoundTripper.spec (GF := GF) (hG := hG)
  hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG)
  hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)
  hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG)
  hUint : zap.Uint.spec (GF := GF) (hG := hG)
  hUint64 : zap.Uint64.spec (GF := GF) (hG := hG)
  hStr : zap.String.spec (GF := GF) (hG := hG)
  hInt : zap.Int'.spec (GF := GF) (hG := hG)
  hErr : zap.Error.spec (GF := GF) (hG := hG)
  hWrap : fmt.ErrorfWrap.spec (GF := GF) (hG := hG)
  -- `bootstrapWALFromSnapshot.wp_filesLentG`'s
  hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG)
  hOpen : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
    [go.BasicIntoValInj], go_etcd_io.etcd.server.v3.storage.wal.Open.spec (GF := GF) walSrvMr
  hReadAll : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
    [go.BasicIntoValInj], go_etcd_io.etcd.server.v3.storage.wal.WAL.ReadAll.spec (GF := GF) walSrvP walSrvMr
  hWClose : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
    [go.BasicIntoValInj] (Sio : Fs.IoSet) [Fs.FsStepSat (Fs.NoIoErr Sio)],
    go_etcd_io.etcd.server.v3.storage.wal.WAL.Close.spec (GF := GF) (Sio := Sio) walSrvP walSrvMr
  hRepair : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
    [go.BasicIntoValInj], wal.Repair.spec (GF := GF) walSrvMr
  hRepairH : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
    [go.BasicIntoValInj], wal.Repair.specHeld (GF := GF)
  hDrop : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
    [go.BasicIntoValInj],
    go_etcd_io.etcd.server.v3.storage.wal.WAL.RecordSnapshotDrop.spec (GF := GF) walSrvP walSrvMr
  hUnm : unmarshalWALMetadata.spec (GF := GF) (hG := hG)
  hCU : bootstrappedWAL.catchUpWithBackend.spec (GF := GF) (hG := hG)
  hIDStrP : types.ID.String_ptr.spec (GF := GF) (hG := hG)
  hGCh : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG)
  hGTh : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG)
  hSRT : consistentIndex.SetRaftTerm.spec (GF := GF) (hG := hG)

/-- **The lens**: what `bootstrapWALFromSnapshot.wp_filesLentG` and the probes need of it, at the area `a`, the
incarnation `iw` and the files' read `σ`, history `Hs`, member and cluster ids; the handle step `hstep` at the result
`PostW`, which gives the record's WAL (`hPostW`). `hnp`: the files' newest valid snapshot is their base pair
(`wp_filesLentG`'s newest-or-torn fact, its left arm). -/
structure bootRestartG.lens {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (Sl : IProp GF) (a : WalA GF) (id cid : w64) (iw : Nat) (σ : StorContents) (Hs : WalHist) (o0 o1 : Ph)
    (PostW : Loc → IProp GF) : Prop where
  hlent : Sl ⊢ srvFilesLent Nk Wt RowsT RowsP
  hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask
  hrowAt : walRowAt RowsT a iw o0
  hrow : walRowUnl RowsT a iw (fun d => walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) o0
  ho : o0 ≤ o1
  hdrop : walRowDrop RowsT a iw Hs o0 o1
  hPd : iprop(▷ □ RowsP o0) ⊢ iprop(▷ □ RowsP o1)
  hnp : ∀ d : WalDur, (walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) →
    some (basePair σ) = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)
  hstep : ∀ (w : Loc) (qp : Qp), (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    Sl ∗ Wt o1 ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
    WalFs.walOpenWFI walSrvP walSrvMr w a.dir iw ∗ WalFs.walPurgeW w a.dir ∗
    WalFs.walSyncedLb a.dir iw (walRestartHist Hs).length ∗ WalFs.walLenLb w a.dir iw (walRestartHist Hs).length ∗
    WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗
    Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr ⊢
    |={⊤}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ PostW w ∗
      (Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
        WalFs.walAreaRes a.jr))

/-- **The torn tail on the lent files** (open; the torn arm of `specRestartAtM` at `FwT`): after `bootstrapBackend`
returned a backend whose snapshot is above the files' base pair (the files torn), `bootstrapWALFromSnapshot` does not
return (plain: `bootstrapWALFromSnapshot.specTorn`, `openWALFromSnapshot` `Fatal`s on the torn incarnation). Stated at
the torn form `FwT` the theorems take; `IsDirWriteable` before it on the same form (`bootstrapWalDirWriteable.spec`'s
lent analogue). A hypothesis of both cases (when `nt` is false); the store's instance is the WAL helper's. -/
def bootRestartG.tornTail.law {Ph : Type} (Wt : Ph → IProp GF) (Sl : IProp GF) (o0 : Ph)
    (FwT : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) : Prop :=
  ∀ [go.BasicIntoValInj] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bp : Loc)
    (bb : bootstrappedBackend) (so : Option SnapC) (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist)
    (qp : Qp),
  cfg.UnsafeNoFsync' = false → a.dir = cfg.DedicatedWALDir' → a.dir ≠ [] →
  WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
  snapPairOf (so.map SnapC.model) ≠ basePair σ →
  (FwT a id cid σ Hs ⊢ bootFwL Wt Sl o0 iprop(True) a id cid σ Hs) ∧
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      bp ↦ bb ∗ snapOptCC bb.snapshot' (DFrac.own 1) so ∗ FwT a id cid σ Hs ∗ walAreaHeld a qp }}
    (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bp))
  {{ (bw : Loc) (err : GoInterface), RET (PairV #bw #err); False }}


/-! ### Helpers: the plain branch's leaf lemmas at the open's tag and over the lens -/

/-- (copy of `isStopChansM_tagIno`, `bootstrapBackend.lean`, a proof module) **The open's stop channels hold its inode
tag.** -/
theorem bootRestartG.isStopChansM_tagIno (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Option Fs.Ino) :
    isStopChansM (GF := GF) γ P W Pk b t ⊢ tagIno γ.db t := by
  unfold isStopChansM isStopChansAtM bModeTag
  iintro ⟨%sc, %dc, %γsc, %γdc, -, -, -, -, -, %gm, %gc, %gt, %gk, %gic, %gout, -, -, Ht⟩
  iexact Ht

/-- **`bootBackendRowsRX` with the raft-term mirror at `t`** (`bootBackendRowsRAt` with the path row `Hp`). -/
def bootBackendRowsRAtX (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (t : w64) (Hp : IProp GF)
    (Lk : TLink GF := TLink.triv) : IProp GF :=
  iprop("%Hci" ∷ ⌜bk.ci' = ciIface cil⌝ ∗
    "#HisCI" ∷ isCI cil γA.ci (srvCIP cl γA.reg γA.dn) ∗ "#HbtEnd" ∷ bootEnded γA ∗
    "#Hcons" ∷ inv applyN (consInv γA TRow.triv Lk) ∗
    "#Hbh" ∷ (∃ lgh : Loc, storage.isBackendHooks bk.beHooks'
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #cil⟩
      lgh) ∗
    "Hthr" ∷ (∃ k : w64, applyThread γA ⟨k, γA.m0.1, W64 0, false⟩ ∗ ⌜k = γA.m0.1 ∨ k = W64 0⌝ ∗
      ciLoadSup cl γA ⟨k, γA.m0.1, W64 0, false⟩) ∗
    "Happ" ∷ ciApplying cil (W64 0) (W64 0) ∗ "Hown" ∷ ciOwner cil bk.be' ∗
    "Hrt" ∷ ciRaftTerm γA.ci t ∗
    "HmetaB" ∷ (metaSlot d.γB d.P d.be -∗ applyMeta γA bk.be') ∗
    "#HbootM" ∷ bootMetaAt γA d.γB d.P d.be bk.be' ∗
    "%HγB" ∷ ⌜γA.ph.bopn = d.γB.opn ∧ γA.ph.bcls = d.γB.cls⌝ ∗
    "#HmetaSnap" ∷ □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (Ir' : IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir')) b -∗ metaSlot γB P b -∗
          applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) ∗
    "%Hbe" ∷ ⌜bk.be' = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
      mvcc.bridgeParams d.P ∧ ciKeys d.P ∧ storage.hooksParams d.P ∧
      d.P.Wf ∧ d.P.limit = storage.openLimit cfg ∧
      mvcc.leaseParams d.P ∧
      d.P.has mvcc.alarmBI ∧ d.P.has mvcc.authBI ∧ d.P.has mvcc.authUsersBI ∧
      d.P.has mvcc.authRolesBI ∧
      d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI⌝ ∗
    "#HhkAt" ∷ backend.hooksAt d.be (storage.hooksIface bk.beHooks') ∗
    "Hlate" ∷ mvcc.api.mvccWReg d.gx ∗
    "Hpath" ∷ Hp ∗
    "#Hbfile" ∷ backend.bFile d.γB (config.backendPathOf cfg.DataDir'))

/-- `bootBackendRowsRAtX`'s pure part (as `bootBackendRowsRAt_pure`). -/
theorem bootBackendRowsRAtX_pure (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (t : w64) (Hp : IProp GF) (Lk : TLink GF) :
    bootBackendRowsRAtX (GF := GF) cfg bk γA cil d cl t Hp Lk ⊢
      bootBackendRowsRAtX cfg bk γA cil d cl t Hp Lk ∗
      ⌜bk.be' = interface.mkOk
          (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
        d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI⌝ := by
  iintro H
  iunfold bootBackendRowsRAtX at H
  iNamed H
  isplitl
  · iunfold bootBackendRowsRAtX
    iframe Hthr Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hcons Hbh HbootM HmetaSnap HhkAt Hbfile
    ipureintro; exact ⟨Hci, HγB, Hbe⟩
  · ipureintro
    exact ⟨Hbe.1, Hbe.2.2.2.2.2.2.2.2.2.2.2.1, Hbe.2.2.2.2.2.2.2.2.2.2.2.2.1, Hbe.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- `bootBackendRowsRAtX` is monotone in its path row. -/
theorem bootBackendRowsRAtX_mono (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (t : w64) (Hp Hp' : IProp GF) (Lk : TLink GF) :
    (Hp -∗ Hp') ∗ bootBackendRowsRAtX (GF := GF) cfg bk γA cil d cl t Hp Lk ⊢
      bootBackendRowsRAtX cfg bk γA cil d cl t Hp' Lk := by
  unfold bootBackendRowsRAtX
  iintro ⟨Hw, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, H17, H18⟩
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H18
  iapply Hw
  iexact H17

/-- `bootBackendNew_metaSlot` at the open's tag. -/
theorem bootBackendNewM_metaSlot (cl : Cluster) (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data)
    (tg : Option Fs.Ino) (Ir : backend.BNames → IProp GF) :
    bootBackendNewM (GF := GF) cl N γA d D tg Ir ⊢
      metaSlot d.γB d.P d.be ∗ (metaSlot d.γB d.P d.be -∗ bootBackendNewM cl N γA d D tg Ir) := by
  iintro Hn
  iunfold bootBackendNewM at Hn
  iunfold backend.newPostKM at Hn
  icases Hn with ⟨#HB, HSC, HK, HV, HH, HRB, HRd, HDl, HFk, HSr, HCl⟩
  iunfold bootLeft at HK
  icases HK with ⟨Hwb, HO⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HRd with ⟨HRd, Hslot⟩
  icases (backend.bOpen_one_shares d.γB).1 $$ HO with ⟨HOh, HOs⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HOs with ⟨HOs, HO1⟩
  isplitl [Hslot HO1]
  · iunfold metaSlot
    isplitl [Hslot]
    · iexact Hslot
    · iexact HO1
  iintro Hm
  iunfold metaSlot at Hm
  icases Hm with ⟨Hslot, HO1⟩
  ihave HRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HRd Hslot]
  · isplitl [HRd]
    · iexact HRd
    · iexact Hslot
  ihave HOs := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HOs HO1]
  · isplitl [HOs]
    · iexact HOs
    · iexact HO1
  ihave HO := (backend.bOpen_one_shares d.γB).2 $$ [HOh HOs]
  · isplitl [HOh]
    · iexact HOh
    · iexact HOs
  iunfold bootBackendNewM
  iunfold backend.newPostKM
  iframe HB HSC HV HH HRB HRd HDl HFk HSr HCl
  iunfold bootLeft
  iframe Hwb HO

include wal_sem os_sem ioutil_sem walpb_sem raftpb_sem in
/-- **The restart's WAL from the backend's snapshot, over the lens** (`bootRestart.walFromSnap_wp` with
`bootstrapWALFromSnapshot.wp_filesLentG` for `bootstrapWALFromSnapshot.spec`, the backend's rows at a path row `Hp`
and its post at a tag `tg`): the read's fact in place of `walReopened`, the handle step's `PostW`. -/
theorem bootRestartG.walFromSnap_wp (hC : bootRestartG.callees (GF := GF) (hG := hG)) [inj : go.BasicIntoValInj]
    {RPh : Type} [LE RPh] [Std.IsPreorder RPh] (Nk : Namespace) (Wt RowsT RowsP : RPh → IProp GF)
    (Sl : IProp GF) [Persistent Sl] (a : WalA GF) (id cid : w64) (iw : Nat) (σ : StorContents) (Hs : WalHist)
    (o0 o1 : RPh) (PostW : Loc → IProp GF)
    (hL : bootRestartG.lens (GF := GF) (hG := hG) Nk Wt RowsT RowsP Sl a id cid iw σ Hs o0 o1 PostW)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bkl : Loc) (bk : bootstrappedBackend) (co : Option CSC)
    (qp : Qp) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (N : Nat) (Dn : backend.Data)
    (tg : Option Fs.Ino) (Hp : IProp GF)
    (hf : cfg.ForceNewCluster' = false) (hns : cfg.UnsafeNoFsync' = false) (hdir : a.dir = cfg.DedicatedWALDir')
    (hdne : a.dir ≠ []) (hle : uint.nat γA.m0.1 ≤ uint.nat σ.hs.Commit') (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        bkl ↦ bk ∗ ownSnapCC bk.snapshot' (DFrac.own 1) ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩ ∗
        Wt o0 ∗ Sl ∗ walFilesH a ∗ walAreaHeld a qp ∗
        bootBackendRowsRX cfg bk γA cil d cl Hp Lk ∗ bootBackendNewM cl N γA d Dn tg Ir }}
      (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bkl))
    {{ (bw w hp : Loc) (esl : GoSlice) (mp : Loc), RET (PairV #bw #(GoInterface.nil));
        bw ↦ bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp ∗ bkl ↦ bk ∗
        ownSnapCC bk.snapshot' (DFrac.own 1) ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩ ∗
        bootBackendRowsRAtX cfg bk γA cil d cl σ.hs.Term' Hp Lk ∗ bootBackendNewM cl N γA d Dn tg Ir ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
           WalFs.walAreaRes a.jr)) ∗
        mp ↦ snapshotMetadata.mk id cid ∗ hsOpt hp σ.hs ∗
        ∃ (σr : StorContents) (esL : List Loc), walSrvP.hsIn hp σr.hs ∗ esl ↦*□ esL ∗
          WalFs.walEntsIn walSrvP esL σr.ents ∗
          ⌜σr.hs = σ.hs ∧ σr.ents.map walEntUnwrap = σ.ents⌝ ∗
          ⌜∃ d : WalDur, (walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) ∧
            WalEnc.walReadAllOk (d.H.map WalOpG.toM) d.cut (basePair σ) σr⌝ ∗
          PostW w }} := by
  iintro %Φ ⟨#Hpkg, #Hzap, Hbk, Hsnap, Hw, #HSl, Hfh, Harea, Hrows, Hnew⟩ HΦ
  icases walAreaHeld_facts a qp $$ Harea with ⟨Harea, %har⟩
  obtain ⟨hia, hca, hpf⟩ := har
  iunfold bootBackendRowsRX at Hrows
  iNamed Hrows
  icases Hthr with ⟨%k, Hat, %hk, #Hsup⟩
  have hs : bootWinSt γA ⟨k, γA.m0.1, W64 0, false⟩ := ⟨rfl, hk.symm⟩
  ihave #Hmb := bootMetaAt_gate γA d.γB d.P d.be bk.be' ⟨k, γA.m0.1, W64 0, false⟩ hs (Lk := Lk) $$ Hcons HbootM
  ihave #Hopen := pureMeta_open_le (GF := GF) γA.m0 σ.hs.Commit' hle (⊤ \ ↑applyN)
  ihave #Hmono : iprop(□ (∀ k : w64, ∀ t : w64, srvCIP (GF := GF) cl γA.reg γA.dn k t (W64 0) -∗
      srvCIP cl γA.reg γA.dn k t (rtMax (W64 0) σ.hs.Term'))) $$ []
  · iintro !> %k' %t Hp
    iapply srvCIP_rt0_mono $$ Hp
  icases bootBackendNewM_metaSlot cl N γA d Dn tg Ir $$ Hnew with ⟨Hslot, Hback⟩
  have hpair : snapPairOf (Option.map SnapC.model
      (some (⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩ : SnapC))) = basePair σ := rfl
  ihave #Hor : (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(□ (⌜∀ d : WalDur, (walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) →
        some (snapPairOf ((some (⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩ : SnapC)).map
          SnapC.model)) = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨
        WalFs.walTornI a.dir iw))) $$ []
  · iintro !>; ileft; ipureintro; intro d hd; rw [hpair]; exact hL.hnp d hd
  wp_apply (bootstrapWALFromSnapshot.wp_filesLentG hC.hWALDir hC.hFatal hC.hInfo hC.hErr hC.hGI hC.hGT hC.hOpen
      hC.hReadAll hC.hWClose hC.hRepair hC.hRepairH hC.hDrop hC.hUnm hC.hCU hC.hIDStrP hC.hStr hC.hUint64 hC.hGCh
      hC.hGTh hC.hSRT Nk Wt RowsT RowsP Sl a id cid iw σ Hs o0 o1 PostW hL.hlent hL.hrow hL.ho hL.hdrop hL.hPd
      hL.hstep cfg bkl (DFrac.own 1) bk (DFrac.own 1)
      (some ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩) qp (⊤ \ ↑applyN)
      (pureMeta γA.m0) iprop(metaSlot d.γB d.P d.be ∗ applyThread γA ⟨k, γA.m0.1, W64 0, false⟩)
      iprop(iprop(token γA.pend ∗ metaSlot d.γB d.P d.be) ∗ applyThread γA ⟨k, γA.m0.1, W64 0, false⟩)
      cil γA.ci (srvCIP cl γA.reg γA.dn) (W64 0) hL.hNk hf hns hdir hdne hia hca hpf Hci)
    $$ [Hbk Hsnap Hfh Hw Harea Hslot Hat Hrt]
    as %bw %w %hp %esl %mp ⟨Hbw, Hbk, Hsnap, ⟨Hslot, Hat⟩, Hrt, Hpr, Hmp, Hhs, Hrest⟩
  · simp only [snapOptCC]
    iframe Hbk Hsnap Hfh Hw Harea Hslot Hat Hrt
    iframe Hzap Hmb Hopen HisCI Hmono HSl Hor
  ihave Hnew := Hback $$ Hslot
  ihave Hrt : ciRaftTerm γA.ci σ.hs.Term' $$ [Hrt]
  · rw [rtMax_zero_left]; iexact Hrt
  iapply HΦ
  isplitl [Hbw]
  · iexact Hbw
  isplitl [Hbk]
  · iexact Hbk
  isplitl [Hsnap]
  · simp only [snapOptCC]; iexact Hsnap
  isplitl [Hat Hrt Happ Hown HmetaB Hlate Hpath]
  · iunfold bootBackendRowsRAtX
    isplitr
    · ipureintro; exact Hci
    iframe HisCI HbtEnd Hcons Hbh Happ Hown Hrt HmetaB HbootM HmetaSnap HhkAt Hlate Hpath Hbfile
    isplitl [Hat]
    · iexists k
      iframe Hat Hsup
      ipureintro; exact hk
    isplitr
    · ipureintro; exact HγB
    ipureintro; exact Hbe
  isplitl [Hnew]
  · iexact Hnew
  isplitl [Hpr]
  · iexact Hpr
  isplitl [Hmp]
  · iexact Hmp
  isplitl [Hhs]
  · iexact Hhs
  iExactEq Hrest
  rfl


/-- **The restart's conf-state read at the open's tag** (`bootRestart.confState_wp` at `tg`; its proof, the tag
untouched). -/
theorem bootRestartG.confState_wp [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hBCS : buildConfStateFromV3store.spec (GF := GF) (hG := hG))
    (hT : threadBound GF ≤ backend.rdPoolN) (lg : Loc) (d : mvcc.KBReal) (W Pk : backend.BNames → IProp GF)
    (N : Nat) (D : backend.Data) (tg : Option Fs.Ino) (hdec : membership.membersDecode (backend.rbData d.P D))
    (hm : d.P.has mvcc.membersBI) (hmr : d.P.has mvcc.membersRemovedBI) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜lg ≠ null⌝ ∗ threadTok ∗
        bootNewPostIn d.γB d.P W Pk (bootLeft N) d.be D tg ∗ backend.rbNoClaim d.γB d.P membership.memberBkts }}
      (App (App (Val (@! buildConfStateFromV3store)) (Val #lg))
        (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #d.be : GoInterface)))
    {{ (cs : raftpb.ConfState), RET #cs; threadTok ∗ bootNewPoolM d.γB d.P W Pk (bootLeft N) d.be D tg ∗
        ∃ keys : List w64,
          ⌜(∀ k, k ∈ keys ↔ ((membership.membersOfBk (backend.rbData d.P D)).1 !! k).isSome) ∧ keys.Nodup ∧
            cs = { (zero_val raftpb.ConfState) with Voters' := cs.Voters', Learners' := cs.Learners' }⌝ ∗
          cs.Voters' ↦* (keys.filter (fun k => !(membership.learnerOfBk (backend.rbData d.P D) k))) ∗
          cs.Learners' ↦* (keys.filter (membership.learnerOfBk (backend.rbData d.P D))) }} := by
  iintro %Φ ⟨#Hpkg, %Hlg, Htok, Hn, #HnNC⟩ HΦ
  iunfold bootNewPostIn at Hn
  icases Hn with ⟨#HB, HSC, HK, HV, HH, HRB, HRd, HDl, HFk, HSr, HCl⟩
  icases (backend.rbOwnIn_split_compl d.γB membership.memberBkts (backend.rbData d.P D)).1 $$ HRB
    with ⟨HRm, HRo⟩
  iapply wp_fupd
  imod bootRdToks_split hT ⊤ d.γB d.P d.be $$ HRd with ⟨#HPool, HrT, HrA, HrS⟩
  iunfold bootLeft at HK
  icases HK with ⟨Hwb, HO⟩
  icases (backend.bOpen_one_pool d.γB).1 $$ HO with ⟨HOh, HOp, HOs⟩
  icases backend.bkRPool_intro d.γB d.P d.be $$ [HPool HOp] with ⟨HkP, HO1, HO2⟩
  · iframe HOp; iexact HPool
  wp_apply (hBCS lg d (W d.γB) (Pk d.γB) (backend.rbData d.P D) hdec hm hmr) $$ [Htok HkP HRm]
    as %cs ⟨HkP, Htok, HRm, Hcs⟩
  · iframe HkP Htok HRm HB HnNC
    ipureintro; exact Hlg
  icases backend.bkRPool_shares d.γB d.P d.be $$ [HkP HO1 HO2] with ⟨-, HOp⟩
  · iframe HkP HO1 HO2
  ihave HO : backend.bOpen d.γB 1 $$ [HOh HOp HOs]
  · iapply (backend.bOpen_one_pool d.γB).2
    iframe HOh HOp HOs
  ihave HRB : backend.rbOwn d.γB (backend.rbData d.P D) $$ [HRm HRo]
  · iapply (backend.rbOwn_split d.γB membership.memberBkts (backend.rbData d.P D)).2
    isplitl [HRm]
    · iapply backend.rbOwnIn_part $$ HRm
    · iapply backend.rbOwnIn_part $$ HRo
  imodintro
  iapply HΦ
  iframe Htok
  isplitr [Hcs]
  rotate_left
  · iExactEq Hcs
    rfl
  iunfold bootNewPoolM
  iframe HB HSC HV HH HRB HPool HrT HrA HrS HDl HFk HSr HCl HnNC
  iunfold bootLeft
  iframe Hwb HO

/-- **The end of the restart branch at a crash open's tag** (`bootRestart.okR`/`bootOkR_of_parts` with the WAL's
lent form at the open WAL `h`, `wal.restartOkL` and the area's share, in place of `walReopened` and the reopen law; the
path row code's share, `bootPathRow … (some i0)`; the constructor's post at the tag `some i0`). -/
theorem bootRestartG.okRK [inj : go.BasicIntoValInj]
    (hRows : bootClusterRowsR.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (N : Nat) (dir : w64 → List GoString) (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel)
    (D : backend.Data) (M : GMap Loc MemStorNamesRec) (b : Loc) (bs : bootstrappedServer)
    (sto : bootstrappedStorage) (bk : bootstrappedBackend) (bw : bootstrappedWAL) (bc : bootstrappedCluster)
    (bv : bootstrappedRaft) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cid : w64) (cs : ConfStateM)
    (ps : List w64) (h : WalH GF) (i0 : Fs.Ino)
    (hM : M.lookup bv.storage' = none)
    (hps : ps ≠ [] ∧ ps.Nodup ∧ W64 0 ∉ ps ∧ id ∈ ps ∧ γ.vs = ps ∧ srvBootLogOk ps γ.boot)
    (hsort : membership.idsSorted (restModel (W64 0) γ.boot L).mem ps)
    (hdir : ∀ f ∈ ps, ((restModel (W64 0) γ.boot L).mem.lookup f).map apply.MemberM.peerURLs = some (dir f))
    (hid : bc.nodeID' = id) (hrm : bc.remotes' = slice.nil) (hcs : v3ConfStateIs D cs)
    (hD : bootBackendDataR γA D) (hi : γA.m0.1 = i) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF) :
    (b ↦ bs : IProp GF) ∗ bs.storage' ↦ sto ∗ sto.backend' ↦ bk ∗ sto.wal' ↦ bw ∗ bs.cluster' ↦ bc ∗
      bs.raft' ↦ bv ∗
      transport.peerRtOk bs.prt' ∗
      wal.restartOkL cfg id cid bw.w' h σ Hs ∗ (∃ qp, walAreaHeld h.toWalA qp) ∗
      snap.isSnapshotter bs.ss' (config.snapDirOf cfg.DataDir') ∗
      bootRaftBuiltR cfg id σ cs bv ∗ memStorRegAuth M ∗
      bootClusterDoneR bc.cl' d.be cid (restModel (W64 0) γ.boot L).mem ∗
      bootBackendRowsRAtX cfg bk γA cil d γ.cl σ.hs.Term' (bootPathRow cfg d.γB.db (some i0)) Lk ∗
      bootNewPoolM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) (bootLeft N) d.be D (some i0) ∗
      srvRestartDirs cfg.DataDir' ⊢
    |={⊤}=> bootOkRK cfg γ id N dir σ Hs i L D M b (some i0) (Lk := Lk) (Ir := Ir) (hw := some h) := by
  obtain ⟨hne, hnd, hnz, hin, hvs, hlog⟩ := hps
  obtain ⟨hm0, hrk0⟩ := hD
  iintro ⟨Hb, Hsto, Hbk, Hbw, Hbc, Hbv, #Hprt, Hwal, Harea, #Hss, Hr, Hrauth, Hcl, Hbe, Hnew, Hdirs⟩
  iunfold bootClusterDoneR at Hcl
  iNamed Hcl
  ihave ⟨Hmem, #Hmembers, %Hclnn⟩ := hRows bc.cl' cid _ ps dir hsort hdir $$ [Hmem]
  · iframe Hmem; iframe #
  iunfold bootRaftBuiltR at Hr
  iNamed Hr
  iunfold bootBackendRowsRAtX at Hbe
  iNamed Hbe
  imod (memStorReg_register M bv.storage' γs hM) $$ Hrauth with ⟨Hrauth, #Hreg⟩
  ihave #Hrms : bc.remotes' ↦*□ ([] : List Loc) $$ []
  · rw [hrm]; iapply ownSlice_nil
  imodintro
  iunfold bootOkRK
  iexists bs, sto, bk, bw, bc, bv, cv, lok, γs, [], ps, [], cid, cil, γA, d
  iunfold srvMembersDir at Hmembers
  iunfold bootPathRow at Hpath
  iframe Hb Hsto Hbk Hbw Hbc Hbv Hss Hc Hlok Hreg Hrauth Hmlock Hpeers Hcl Hrc Hcid Hclg Hvcn
    Hrms Hmembers HclBe Hmem HisCI HbtEnd Hcons Hbh Hthr Happ Hown Hrt HmetaB HmetaSnap HhkAt
    Hnew Hlate Hpath Hbfile Hdirs
  obtain ⟨hcfg, hhb, hlg, hcid⟩ := Hraft
  isplitr
  · iexact Hprt
  isplitl [Hwal Harea]
  · iexists h
    iframe Hwal Harea
    ipureintro; right; rfl
  isplitr
  · ipureintro
    exact ⟨hcfg, hhb, hlg, hcid, hne, hnd, hnz, by rw [hcid]; exact hin, hvs, hlog⟩
  isplitr
  · ipureintro; exact hM
  isplitl [Hrest]
  · iexists cs
    iframe Hrest
    ipureintro; exact hcs
  isplitr
  · ipureintro; exact Hγsz
  isplitr
  · ipureintro; exact hid
  isplitr
  · iapply BigSepL.bigSepL_nil.2; itrivial
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; exact Hclnn
  isplitr
  · ipureintro; exact Hci
  isplitr
  · ipureintro; exact HγB
  isplitr
  · ipureintro; exact Hbe
  ipureintro; exact ⟨hm0, hi, hrk0⟩

include wal_sem os_sem ioutil_sem walpb_sem raftpb_sem in
/-- **The restart branch, the backend kept** (`bootstrapCrashContractK.kept` over a lens and an open mode; see the
file header). Its premises: `specRestartBranchAt`'s (the raft names, the contract's pure first case, G13), the lens
(`hL`, at the result `PostW` read by `hPostW`), the torn tail (`hTT`), `bootstrapBackend`'s mode premises (`hfr`,
the file input's `Exist`). Pre: `specRestartBranchAt`'s with the WAL lent (code's witness at `o0`, `Sl`, the code-held
part) in place of `Fw`, and the backend's file input `Fx` with `specRestartAtM`'s laws (the first open's input,
certificate laws, the stop, the caller's `Kp`, the take returning the revival's bundle) and the path law at the kept
open (`bootPathLaw … Qk`). Post: `bootOkRK` at the open's tag `(md0.at i0).tagOf` and the open WAL `h`, with
`PostH h`, `Kp` and `Qk`. -/
theorem bootstrap.wp_restartKeptG (hC : bootRestartG.callees (GF := GF) (hG := hG))
    (nt : Bool) {X : Type u} (Ph : X → GoString → IProp GF) (Tk : X → w64 → IProp GF)
    {RPh : Type} [LE RPh] [Std.IsPreorder RPh] (Nk : Namespace) (Wt RowsT RowsP : RPh → IProp GF)
    (Sl : IProp GF) [Persistent Sl] (o0 o1 : RPh) (iw : Nat)
    (FwT : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF)
    (hBack : ∀ x, bootstrapBackend.specRestartAtM (GF := GF) (hG := hG) nt (bootFwL Wt Sl o0) FwT (Ph x) (Tk x))
    (hTT : nt = false → bootRestartG.tornTail.law (GF := GF) (hG := hG) Wt Sl o0 FwT)
    [ReceiptBoundLe GF (2 ^ 60)] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ps : List w64)
    (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel) (D : backend.Data)
    (M : GMap Loc MemStorNamesRec) (a : WalA GF) (cid : w64) (Rk : IProp GF)
    (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (PostW : Loc → IProp GF) (PostH : WalH GF → IProp GF)
    (hL : bootRestartG.lens (GF := GF) (hG := hG) Nk Wt RowsT RowsP Sl a id cid iw σ Hs o0 o1 PostW)
    (hPostW : ∀ w, PostW w ⊢ bootWalPostG cfg a id cid σ Hs PostH w)
    -- the backend's open mode (`specRestartAtM`'s parameters) and the kept open's path law's rest
    (Fx : IProp GF) (md0 : BModeF HasLC.hasLC GF) (i0 : Fs.Ino) (Qu0 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Qc0 Qs Kp Qk : IProp GF) (c2 : Qp) (s2 : Option Qp)
    (bmJ : w64 → Data → Fs.Ino → BModeF HasLC.hasLC GF) (QuJ QcJ : w64 → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (QrJ : w64 → Data → Fs.Ino → IProp GF)
    (hfr : fracRest c2 s2)
    -- crash mode: the open's tag its inode (the record's WAL and path rows at a crash open's tag)
    (hmd0 : (md0.at i0).tagOf = some i0)
    (hExFx : {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
      {{ (b : Bool), RET #b; Fx ∗ ⌜b = false → D = ∅⌝ }})
    -- the raft names (`specRestartBranchAt`'s)
    (Hvs : γ.vs = ps) (Hvsb : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hpsne : ps ≠ []) (Hpsnd : ps.Nodup) (Hps0 : W64 0 ∉ ps) (Hidps : id ∈ ps) (Hlog : srvBootLogOk ps γ.boot)
    (Hbl : 0 < γ.cl.bootLen) (Hbeq : γ.cl.bootLen = γ.boot.length)
    (Hid : id = bootGo.id cfg U) (HidOk : bootGo.idRaftOk cfg U)
    (Hdir : ∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f))
    -- the crash contract's first case (`specRestartBranchAt`'s), and the WAL's area the member's
    (Hpure : σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧ γ.cl.bootLen ≤ uint.nat i ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot L).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModel (W64 0) γ.boot L).mem ∧
      clusterVerLogOk L ∧ (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      threadBound GF ≤ backend.rdPoolN ∧ a.dir = srvWalDirOf cfg.DataDir')
    (Hsot : nt = false → storage.snapOpensOk) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot i L D ∧ imageStOk (kvModel γk A) (crevOf γk A)⌝ ∗
      mvcc.api.mvccImage D (kvModel γk A) (crevOf γk A) u) -∗
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth M ∗ memStorCells M ∗
        -- the WAL lent: code's witness, the rows, the code-held part, the area's share
        Wt o0 ∗ Sl ∗ walFilesH a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
        -- the backend's file input and `specRestartAtM`'s laws, the kept open's path law
        Fx ∗
        (Fx -∗ ∀ (P : BParams) (W Pk : BNames → IProp GF),
          newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qu0 (fun x => iprop(⌜x.2 = i0⌝ ∗ Qc0))
            P W Pk md0) ∗
        □ (∀ i : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg)) (md0.at i)) ∗
        □ (∀ (j : w64) (Dj : Data) (is i : Fs.Ino), bootIcLaw γ.cl (bootP (storage.openLimit cfg)) ((bmJ j Dj is).at i)) ∗
        □ (Qc0 -∗ |NC={⊤}=> Qs) ∗ Kp ∗
        bootPathLaw cfg (fun _ => Qc0) i0 md0 Qk ∗
        srvRestartDirs cfg.DataDir' ∗
        (snapDirPre (config.snapDirOf cfg.DataDir') γd img Rm ∨
          snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm) ∗
        -- the torn law's input and the revival's take, returning the revival's bundle (`specRestartAtM`'s)
        (∃ x : X, □ Ph x cfg.DataDir' ∗
          (∀ j : w64, ⌜uint.Z i < uint.Z j ∧ uint.Z σ.base.index' < uint.Z j⌝ -∗ Tk x j -∗ Rk -∗ £ 1 -∗
            |NC={⊤}=> ∃ (Dj : backend.Data) (Rj : IProp GF),
              storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Dj Rj ∗
              ⌜metaIs Dj (j, metaTermOf Dj)⌝ ∗ (⌜j = W64 0⌝ ∨ □ srvCIPair γ.cl j (metaTermOf Dj)) ∗
              (∀ (γo : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (P : BParams) (W Pk : BNames → IProp GF),
                Kp -∗ tagIno γo.db (md0.at i0).tagOf -∗
                  openOutM (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 cfg.UnsafeNoFsync' (fun _ => Qs) i0 md0 -∗
                bkRecParts cfg j Dj γo (md0.at i0).tagOf c2 s2 (bmJ j Dj) (QuJ j) (QcJ j) (QrJ j Dj) P W Pk))) ∗
        Rk ∗ threadTok ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          (∃ h : WalH GF, bootOkRK cfg γ id N dir σ Hs i L D M b (some i0) (Lk := Lk) (Ir := Ir)
              (hw := some h) ∗ ⌜h.toWalA = a⌝ ∗ PostH h) ∗
          Kp ∗ Qk ∗ memStorCells M ∗ Rk ∗ snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm) }} := by
  sorry

include wal_sem os_sem ioutil_sem walpb_sem raftpb_sem in
/-- **The restart branch, the `.snap.db` recovery** (`bootstrapCrashContractK.recover` over a lens and an open mode):
`wp_restartKeptG`'s with `specRestartRecoverAt`'s case premises (G14), the WAL snapshot's `.snap.db` held, the
recovery law at its pair `(σ.base.index', Ds)` and the path law at the recovered open (every renamed inode `is` and
open inode `i1`). Post: `bootOkRK` at `(j, Ls, Ds)` and the recovered open's tag, with `R'` and the path law's rest. -/
theorem bootstrap.wp_restartRecoverG (hC : bootRestartG.callees (GF := GF) (hG := hG))
    (nt : Bool) {X : Type u} (Ph : X → GoString → IProp GF) (Tk : X → w64 → IProp GF)
    {RPh : Type} [LE RPh] [Std.IsPreorder RPh] (Nk : Namespace) (Wt RowsT RowsP : RPh → IProp GF)
    (Sl : IProp GF) [Persistent Sl] (o0 o1 : RPh) (iw : Nat)
    (FwT : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF)
    (hBack : ∀ x, bootstrapBackend.specRestartAtM (GF := GF) (hG := hG) nt (bootFwL Wt Sl o0) FwT (Ph x) (Tk x))
    (hTT : nt = false → bootRestartG.tornTail.law (GF := GF) (hG := hG) Wt Sl o0 FwT)
    [ReceiptBoundLe GF (2 ^ 60)] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ps : List w64)
    (σ : StorContents) (Hs : WalHist) (i : w64) (D : backend.Data) (j : w64) (Ls : List EntryModel)
    (Ds : backend.Data) (M : GMap Loc MemStorNamesRec) (R' : IProp GF) (a : WalA GF) (cid : w64) (Rk : IProp GF)
    (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (PostW : Loc → IProp GF) (PostH : WalH GF → IProp GF)
    (hL : bootRestartG.lens (GF := GF) (hG := hG) Nk Wt RowsT RowsP Sl a id cid iw σ Hs o0 o1 PostW)
    (hPostW : ∀ w, PostW w ⊢ bootWalPostG cfg a id cid σ Hs PostH w)
    (Fx : IProp GF) (md0 : BModeF HasLC.hasLC GF) (i0 : Fs.Ino) (Qu0 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Qc0 Qs Kp Qk : IProp GF) (c2 : Qp) (s2 : Option Qp)
    (bmJ : w64 → Data → Fs.Ino → BModeF HasLC.hasLC GF) (QuJ QcJ : w64 → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (QrJ : w64 → Data → Fs.Ino → IProp GF)
    (hfr : fracRest c2 s2)
    -- crash mode: the opens' tags their inodes (the record's WAL and path rows at a crash open's tag)
    (hmd0 : (md0.at i0).tagOf = some i0) (hbmJ : ∀ j Dj is i, ((bmJ j Dj is).at i).tagOf = some i)
    (hExFx : {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
      {{ (b : Bool), RET #b; Fx ∗ ⌜b = false → D = ∅⌝ }})
    (Hvs : γ.vs = ps) (Hvsb : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hpsne : ps ≠ []) (Hpsnd : ps.Nodup) (Hps0 : W64 0 ∉ ps) (Hidps : id ∈ ps) (Hlog : srvBootLogOk ps γ.boot)
    (Hid : id = bootGo.id cfg U) (HidOk : bootGo.idRaftOk cfg U)
    (Hdir : ∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f))
    (Hmeta : metaIs D (i, metaTermOf D)) (Hbeq : γ.cl.bootLen = γ.boot.length)
    (Hpure : uint.nat i < σ.b ∧ uint.nat j = σ.b ∧
      walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧ γ.cl.bootLen ≤ σ.b ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧ N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot Ls).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModel (W64 0) γ.boot Ls).mem ∧
      clusterVerLogOk Ls ∧ (uint.nat j = 0 ∨ σ.hs.Term' ≠ W64 0) ∧ D ≠ ∅ ∧
      threadBound GF ≤ backend.rdPoolN ∧ a.dir = srvWalDirOf cfg.DataDir') :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot j Ls Ds ∧ imageStOk (kvModel γk A) (crevOf γk A)⌝ ∗
      mvcc.api.mvccImage Ds (kvModel γk A) (crevOf γk A) u) -∗
    (⌜j = W64 0⌝ ∨ srvCIPair γ.cl j (metaTermOf Ds)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth M ∗ memStorCells M ∗
        Wt o0 ∗ Sl ∗ walFilesH a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
        storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Ds R' ∗
        Fx ∗
        (Fx -∗ ∀ (P : BParams) (W Pk : BNames → IProp GF),
          newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qu0 (fun x => iprop(⌜x.2 = i0⌝ ∗ Qc0))
            P W Pk md0) ∗
        □ (∀ i : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg)) (md0.at i)) ∗
        □ (∀ (j : w64) (Dj : Data) (is i : Fs.Ino), bootIcLaw γ.cl (bootP (storage.openLimit cfg)) ((bmJ j Dj is).at i)) ∗
        □ (Qc0 -∗ |NC={⊤}=> Qs) ∗ Kp ∗
        -- the recovery law at the WAL snapshot's pair (`specRestartAtM`'s, its index premise discharged)
        □ (∀ (γo : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (P : BParams) (W Pk : BNames → IProp GF),
            Kp -∗ tagIno γo.db (md0.at i0).tagOf -∗
            openOutM (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 cfg.UnsafeNoFsync' (fun _ => Qs) i0 md0 -∗
            bkRecParts cfg j Ds γo (md0.at i0).tagOf c2 s2 (bmJ j Ds) (QuJ j) (QcJ j) (QrJ j Ds) P W Pk) ∗
        -- the path law at the recovered open
        (∀ (is i1 : Fs.Ino), bootPathLaw cfg (QcJ j) i1 (bmJ j Ds is) Qk) ∗
        srvRestartDirs cfg.DataDir' ∗
        (snapDirPre (config.snapDirOf cfg.DataDir') γd img Rm ∨
          snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm) ∗
        (∃ x : X, □ Ph x cfg.DataDir' ∗
          (∀ j' : w64, ⌜uint.Z i < uint.Z j' ∧ uint.Z σ.base.index' < uint.Z j'⌝ -∗ Tk x j' -∗ Rk -∗ £ 1 -∗
            |NC={⊤}=> ∃ (Dj : backend.Data) (Rj : IProp GF),
              storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j') Dj Rj ∗
              ⌜metaIs Dj (j', metaTermOf Dj)⌝ ∗ (⌜j' = W64 0⌝ ∨ □ srvCIPair γ.cl j' (metaTermOf Dj)) ∗
              (∀ (γo : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (P : BParams) (W Pk : BNames → IProp GF),
                Kp -∗ tagIno γo.db (md0.at i0).tagOf -∗
                  openOutM (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 cfg.UnsafeNoFsync' (fun _ => Qs) i0 md0 -∗
                bkRecParts cfg j' Dj γo (md0.at i0).tagOf c2 s2 (bmJ j' Dj) (QuJ j') (QcJ j') (QrJ j' Dj) P W Pk))) ∗
        Rk ∗ threadTok ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          (∃ (is i1 : Fs.Ino) (h : WalH GF), bootOkRK cfg γ id N dir σ Hs j Ls Ds M b (some i1)
              (Lk := Lk) (Ir := Ir) (hw := some h) ∗ ⌜h.toWalA = a⌝ ∗ PostH h) ∗
          R' ∗ Qk ∗ memStorCells M ∗ Rk ∗ snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm) }} := by
  sorry

end spec

end EtcdGrove
end Perennial
