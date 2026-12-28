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
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootClusterImage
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
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyThreadQ
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CISaved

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
-- (row 6b-2) the snapshot handle's capability (`bootstrapSnapshot`'s restart mode)
variable {C : IProp GF}
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- A network for `bootstrapCluster`'s round tripper (copy of `bootRestart.anyNet`, `bootstrapRestartBranch.lean`, a
proof module: any does, and `bootstrap` sends nothing). -/
def bootRestartG.anyNet : http.HttpNet GF where
  proto _ :=
    { req := (fun _ _ => (iprop(True) : IProp GF))
      req_pers := (fun _ _ => inferInstance)
      resp := (fun _ _ _ _ => (iprop(True) : IProp GF))
      resp_pers := (fun _ _ _ _ => inferInstance)
      rhdr := (fun _ _ => True)
      streamed := (fun _ => False)
      sreq := (fun _ _ _ _ => (iprop(True) : IProp GF))
      sreq_pers := (fun _ _ _ _ => inferInstance) }

/-- **The WAL's files form `bootstrapBackend` carries** (`specRestartAtM`'s `Fw`, lead's decision): code's witness at
the pre-open phase `o0`, the lent rows (`Sl`, persistent) and the WAL files' code-held part; the open's frame `Q` is
ignored (the WAL and the data are separate components), so the two frame conversions are identities. (WAL3, round 2)
Pinned at the lens's area, ids, read and history (`a0 id0 cid0 σ0 Hs0`): `specRestartAtM` quantifies them, and
`ValidSnapshotEntries`' result is about the files of that history only.
`ValidSnapshotEntries` reads the WAL through it (`wal.ValidSnapshotEntries.specFilesAt` at this form: the store's
instance, not this file's). -/
def bootFwL {Ph : Type} (Wt : Ph → IProp GF) (Sl : IProp GF) (o0 : Ph) (a0 : WalA GF) (id0 cid0 : w64)
    (σ0 : StorContents) (Hs0 : WalHist) :
    IProp GF → WalA GF → w64 → w64 → StorContents → WalHist → IProp GF :=
  fun _ a id cid σ Hs => iprop(⌜a = a0 ∧ id = id0 ∧ cid = cid0 ∧ σ = σ0 ∧ Hs = Hs0⌝ ∗ Wt o0 ∗ Sl ∗ walFilesH a)

/-- **The backend path's row of the restart's record** at the open's tag `t` (`bootOkRK`'s `Hpath`, word for word):
plain the whole claim, crash mode code's half (`srvRowShare`) in some directory. -/
def bootPathRow (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γd : VDB) (t : Option Fs.Ino) :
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
    |={⊤}=> bootPathRow cfg γB.db (md.at i).tagOf ∗ Qk)

instance bootPathLaw_persistent (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (Qc : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (i : Fs.Ino) (md : BModeF HasLC.hasLC GF) (Qk : IProp GF) :
    Persistent (bootPathLaw cfg Qc i md Qk) := by
  unfold bootPathLaw; infer_instance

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
-- (row 6b-2) the snapshot handle's capability (`bootstrapSnapshot`'s restart mode)
variable {C : IProp GF}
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
  hIDStrP : types.ID.String.spec (GF := GF) (hG := hG)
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
lent analogue, on the lent files `FwT` lends). A hypothesis of both cases (when `nt` is false); the store's instance is the WAL helper's. -/
def bootRestartG.tornTail.law {Ph : Type} (Wt : Ph → IProp GF) (Sl : IProp GF) (o0 : Ph) (a0 : WalA GF)
    (id0 cid0 : w64) (σ0 : StorContents) (Hs0 : WalHist)
    (FwT : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) : Prop :=
  ∀ [go.BasicIntoValInj] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bp : Loc)
    (bb : bootstrappedBackend) (so : Option SnapC) (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist)
    (qp : Qp),
  cfg.UnsafeNoFsync' = false → a.dir = cfg.DedicatedWALDir' → a.dir ≠ [] →
  WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
  snapPairOf (so.map SnapC.model) ≠ basePair σ →
  (FwT a id cid σ Hs ⊢ bootFwL Wt Sl o0 a0 id0 cid0 σ0 Hs0 iprop(True) a id cid σ Hs ∗
    (bootFwL Wt Sl o0 a0 id0 cid0 σ0 Hs0 iprop(True) a id cid σ Hs -∗ FwT a id cid σ Hs)) ∧
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      bp ↦ bb ∗ snapOptCC bb.snapshot' (DFrac.own 1) so ∗ FwT a id cid σ Hs ∗ walAreaHeld a qp }}
    (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bp))
  {{ (bw : Loc) (err : GoInterface), RET (PairV #bw #err); False }}


/-! ### Helpers: the plain branch's leaf lemmas at the open's tag and over the lens -/

/-- **`bootBackendRowsRX` with the raft-term mirror at `t`** (`bootBackendRowsRAt` with the path row `Hp`). -/
def bootBackendRowsRAtX (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (t : w64) (Hp : IProp GF)
    (Lk : TLink GF := TLink.triv) (rd : Bool := false) : IProp GF :=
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
    -- (I-CU; W68 lead 3) `bootBackendRowsR`'s RT0 observation, carried (persistent; usable only with `ciRaftTerm 0`)
    "#HbootRT0" ∷ bootMetaAtRT0 γA d.γB d.P d.be bk.be' ∗
    "%HγB" ∷ ⌜γA.ph.bopn = d.γB.opn ∧ γA.ph.bcls = d.γB.cls ∧ γA.ph.bn = d.γB ∧ γA.ph.bP = d.P ∧
      -- (I-R; D67 lead 10) the names' meta-read mode, `consInv_alloc`'s
      γA.rd = rd⌝ ∗
    "#HmetaSnap" ∷ □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b -∗ metaSlot γB P b -∗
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
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (t : w64) (Hp : IProp GF) (Lk : TLink GF) {rd : Bool} :
    bootBackendRowsRAtX (GF := GF) cfg bk γA cil d cl t Hp Lk rd ⊢
      bootBackendRowsRAtX cfg bk γA cil d cl t Hp Lk rd ∗
      ⌜bk.be' = interface.mkOk
          (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
        d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI⌝ := by
  iintro H
  iunfold bootBackendRowsRAtX at H
  iNamed H
  isplitl
  · iunfold bootBackendRowsRAtX
    iframe Hthr Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hcons Hbh HbootM HbootRT0 HmetaSnap HhkAt Hbfile
    ipureintro; exact ⟨Hci, HγB, Hbe⟩
  · ipureintro
    exact ⟨Hbe.1, Hbe.2.2.2.2.2.2.2.2.2.2.2.1, Hbe.2.2.2.2.2.2.2.2.2.2.2.2.1, Hbe.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- `bootBackendRowsRAtXQ`'s pure part (split-share twin of `bootBackendRowsRAtX_pure`). -/
theorem bootBackendRowsRAtXQ_pure (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (q : Qp) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (t : w64) (Hp : IProp GF) (Lk : TLink GF) {rd : Bool} :
    bootBackendRowsRAtXQ (GF := GF) cfg bk γA q cil d cl t Hp Lk rd ⊢
      bootBackendRowsRAtXQ cfg bk γA q cil d cl t Hp Lk rd ∗
      ⌜bk.be' = interface.mkOk
          (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
        d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI⌝ := by
  iintro H
  iunfold bootBackendRowsRAtXQ at H
  iNamed H
  isplitl
  · iunfold bootBackendRowsRAtXQ
    iframe Hthr Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hcons Hbh HbootM HbootRT0 HmetaSnap HhkAt Hbfile
    ipureintro; exact ⟨Hci, HγB, Hbe⟩
  · ipureintro
    exact ⟨Hbe.1, Hbe.2.2.2.2.2.2.2.2.2.2.2.1, Hbe.2.2.2.2.2.2.2.2.2.2.2.2.1, Hbe.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- `bootBackendRowsRAtX` is monotone in its path row. -/
theorem bootBackendRowsRAtX_mono (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (t : w64) (Hp Hp' : IProp GF) (Lk : TLink GF) {rd : Bool} :
    (Hp -∗ Hp') ∗ bootBackendRowsRAtX (GF := GF) cfg bk γA cil d cl t Hp Lk rd ⊢
      bootBackendRowsRAtX cfg bk γA cil d cl t Hp' Lk rd := by
  unfold bootBackendRowsRAtX
  iintro ⟨Hw, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, H17, H18, H19⟩
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H19
  iapply Hw
  iexact H18

/-- `bootBackendNew_metaSlot` at the open's tag. -/
theorem bootBackendNewM_metaSlot (cl : Cluster) (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data)
    (tg : Option Fs.Ino) (Ir : backend.BNames → IProp GF)
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True)) :
    bootBackendNewM (GF := GF) cl N γA d D tg Ir Q ⊢
      metaSlot d.γB d.P d.be ∗ (metaSlot d.γB d.P d.be -∗ bootBackendNewM cl N γA d D tg Ir Q) := by
  iintro Hn
  iunfold bootBackendNewM at Hn
  icases Hn with ⟨Hn, Hck⟩
  iunfold backend.newPostKM at Hn
  icases Hn with ⟨#HBS, HSC, HK, HV, HH, HRB, HRd, HDl, HFk, HSr, HCl, HOk⟩
  ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ $$ HBS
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
  iframe Hck
  iunfold backend.newPostKM
  iframe HBS HSC HV HH HRB HRd HDl HFk HSr HCl HOk
  iunfold bootLeft
  iframe Hwb HO



/-- **The area's share, its parts out and a persistent way back** (the parts `bootstrapWALFromSnapshot.wp_filesLentG`
returns). -/
theorem walAreaHeld_parts (a : WalA GF) (qp : Qp) :
    walAreaHeld (GF := GF) a qp ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop((Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
        WalFs.walAreaRes a.jr) ∗
      □ ((Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
        WalFs.walAreaRes a.jr) -∗ walAreaHeld a qp))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walAreaHeld
  iintro ⟨#Hao, Hpath, Hres, Hcp, %h⟩
  iframe Hcp Hpath Hres
  iintro !> ⟨Hcp, Hpath, Hres⟩
  iframe Hao Hcp Hpath Hres
  ipureintro; exact h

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
    (Ir : backend.BNames → IProp GF) {rd : Bool} :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        bkl ↦ bk ∗ ownSnapCC bk.snapshot' (DFrac.own 1) ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩ ∗
        Wt o0 ∗ Sl ∗ walFilesH a ∗ walAreaHeld a qp ∗
        bootBackendRowsRX cfg bk γA cil d cl Hp Lk rd ∗ bootBackendNewM cl N γA d Dn tg Ir }}
      (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bkl))
    {{ (bw w hp : Loc) (esl : GoSlice) (mp : Loc), RET (PairV #bw #(GoInterface.nil));
        bw ↦ bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp ∗ bkl ↦ bk ∗
        ownSnapCC bk.snapshot' (DFrac.own 1) ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩ ∗
        bootBackendRowsRAtX cfg bk γA cil d cl σ.hs.Term' Hp Lk rd ∗ bootBackendNewM cl N γA d Dn tg Ir ∗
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
      hC.hGTh hC.hSRT Nk Wt RowsT RowsP Sl a id cid iw σ Hs o0 o1 PostW True hL.hlent (walTornTrue_of Sl a iw) hL.hrow
      hL.ho hL.hdrop hL.hPd (fun w qp _ => hL.hstep w qp) cfg bkl (DFrac.own 1) bk (DFrac.own 1)
      (some ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩) qp (⊤ \ ↑applyN)
      (pureMeta γA.m0) iprop(metaSlot d.γB d.P d.be ∗ applyThread γA ⟨k, γA.m0.1, W64 0, false⟩)
      iprop(metaBL γA d.γB d.P d.be Loc.null (default : backend.DBNames) ((∅ : backend.Data), (⟨∅, W64 0⟩ : backend.RBuf)) ∗ applyThread γA ⟨k, γA.m0.1, W64 0, false⟩)
      cil γA.ci (srvCIP cl γA.reg γA.dn) (W64 0) hL.hNk hf hns hdir hdne hia hca hpf Hci)
    $$ [Hbk Hsnap Hfh Hw Harea Hslot Hat Hrt]
    as %bw %w %hp %esl %mp ⟨Hbw, Hbk, Hsnap, ⟨Hslot, Hat⟩, Hrt, Hpr, Hmp, Hhs, Hrest⟩
  · simp only [snapOptCC]
    iframe Hbk Hsnap Hfh Hw Harea Hslot Hat Hrt
    iframe Hzap Hmb Hopen HisCI Hmono HSl Hor
    -- the View bound's guard at `Pt = True`
    iintro !> -
    ipureintro; trivial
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
    iframe HisCI HbtEnd Hcons Hbh Happ Hown Hrt HmetaB HbootM HbootRT0 HmetaSnap HhkAt Hlate Hpath Hbfile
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
    (hm : d.P.has mvcc.membersBI) (hmr : d.P.has mvcc.membersRemovedBI)
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : backend.BNames → backend.Data → IProp GF := fun _ _ => iprop(True)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜lg ≠ null⌝ ∗ threadTok ∗
        bootNewPostIn d.γB d.P W Pk (bootLeft N) d.be D tg Pr Hk ∗ backend.rbNoClaim d.γB d.P membership.memberBkts }}
      (App (App (Val (@! buildConfStateFromV3store)) (Val #lg))
        (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #d.be : GoInterface)))
    {{ (cs : raftpb.ConfState), RET #cs; threadTok ∗ bootNewPoolM d.γB d.P W Pk (bootLeft N) d.be D tg (Pr d.γB) (Hk d.γB) ∗
        ∃ keys : List w64,
          ⌜(∀ k, k ∈ keys ↔ ((membership.membersOfBk (backend.rbData d.P D)).1 !! k).isSome) ∧ keys.Nodup ∧
            cs = { (zero_val raftpb.ConfState) with Voters' := cs.Voters', Learners' := cs.Learners' }⌝ ∗
          cs.Voters' ↦* (keys.filter (fun k => !(membership.learnerOfBk (backend.rbData d.P D) k))) ∗
          cs.Learners' ↦* (keys.filter (membership.learnerOfBk (backend.rbData d.P D))) }} := by
  iintro %Φ ⟨#Hpkg, %Hlg, Htok, Hn, #HnNC⟩ HΦ
  iunfold bootNewPostIn at Hn
  icases Hn with ⟨#HBS, HSC, HK, HV, HH, HRB, HRd, HDl, HFk, HSr, HCl, HOk⟩
  ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ (Pr d.γB) $$ HBS
  icases (backend.rbOwnIn_split_compl d.γB membership.memberBkts (backend.rbData d.P D)).1 $$ HRB
    with ⟨HRm, HRo⟩
  iapply wp_fupd
  imod bootRdToks_split hT ⊤ d.γB d.P d.be $$ HRd with ⟨#HPool, HrT, HrA, HrS⟩
  iunfold bootLeft at HK
  icases HK with ⟨Hwb, HO⟩
  icases (backend.bOpen_one_pool d.γB).1 $$ HO with ⟨HOh, HOp, HOs⟩
  icases backend.bkRPool_intro d.γB d.P d.be $$ [HPool HOp] with ⟨HkP, HO1, HO2⟩
  · iframe HOp; iexact HPool
  wp_apply (hBCS lg d (W d.γB) (Pk d.γB) (Pr d.γB) (backend.rbData d.P D) hdec hm hmr) $$ [Htok HkP HRm]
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
  iframe HBS HSC HV HH HRB HPool HrT HrA HrS HDl HFk HSr HCl HnNC HOk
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
    -- (F12 (A3), 2026-12-10) at the applied boot prefix (`k = min i bootLen`)
    (hsort : membership.idsSorted (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem (ps.take (min (uint.nat i) γ.boot.length)))
    (hdir : ∀ f ∈ ps.take (min (uint.nat i) γ.boot.length),
      ((restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem.lookup f).map apply.MemberM.peerURLs = some (dir f))
    {U : w64 → Option (List GoString)} (hU : ∀ k us, U k = some us → us = dir k)
    -- (k0, ledger 2026-12-12, (a′)) the restart's URL map the boot members' (`bootOkRK`'s `HclBe` at it)
    (hUb : U = membership.memUrls (memBoot γ.boot))
    (hid : bc.nodeID' = id) (hrm : bc.remotes' = slice.nil) (hcs : v3ConfStateIs D cs)
    (hD : bootBackendDataR γA D) (hi : γA.m0.1 = i) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF) {rd : Bool} (γo : Option backend.BNames := none)
    (hγo : ∀ γ' : backend.BNames, γo = some γ' → d.γB = γ' := by intro _ h; cases h) :
    (b ↦ bs : IProp GF) ∗ bs.storage' ↦ sto ∗ sto.backend' ↦ bk ∗ sto.wal' ↦ bw ∗ bs.cluster' ↦ bc ∗
      bs.raft' ↦ bv ∗
      transport.peerRtOk bs.prt' ∗
      wal.restartOkL cfg id cid bw.w' h σ Hs ∗ (∃ qp, walAreaHeld h.toWalA qp) ∗
      snap.isSnapshotter bs.ss' (config.snapDirOf cfg.DataDir') ∗
      bootRaftBuiltR cfg id σ cs bv ∗ memStorRegAuth M ∗
      -- (F12 (A7), 2026-12-10) at a restart URL map `U` of the directory's URLs (the boot members' in the window)
      bootClusterDoneR bc.cl' d.be cid (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem U
        (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).bk ∗
      bootBackendRowsRAtX cfg bk γA cil d γ.cl σ.hs.Term' (bootPathRow cfg d.γB.db (some i0)) Lk rd ∗
      bootNewPoolM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) (bootLeft N) d.be D (some i0) ∗
      -- (claim tie step 4) the apply thread's half of the backend's claim ghost (`bootOkRK`'s `Hck`)
      dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (claimOfP d.P D) ∗
      ⌜cfg.DataDir'.length < 2 ^ 60⌝ ⊢
    |={⊤}=> bootOkRK cfg γ id N dir σ Hs i L D M b (some i0) (Lk := Lk) (Ir := Ir) (hw := some h) (γo := γo)
      (rd := rd) := by
  subst hUb
  obtain ⟨hne, hnd, hnz, hin, hvs, hlog⟩ := hps
  obtain ⟨hm0, hrk0⟩ := hD
  iintro ⟨Hb, Hsto, Hbk, Hbw, Hbc, Hbv, #Hprt, Hwal, Harea, #Hss, Hr, Hrauth, Hcl, Hbe, Hnew, Hck, Hdirs⟩
  iunfold bootClusterDoneR at Hcl
  iNamed Hcl
  icases Hmem with ⟨Hmem, Hvt⟩
  ihave ⟨Hmem, #Hmembers⟩ := hRows bc.cl' cid _ _ dir hsort (restModelAt_memIdsOk _ _ _ _) hdir $$ [Hmem]
  · iframe Hmem; iframe #
  icombine Hmem Hvt as Hmem
  -- (lease 7(b)) the members' peer URLs the directory's
  ihave #Hrcd : srvClusterDir (GF := GF) bc.cl' dir $$ []
  · iunfold srvClusterDir
    iexists _
    iframe Hrcu
    ipureintro
    exact hU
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
  iunfold bootPathRow at Hpath
  iframe Hb Hsto Hbk Hbw Hbc Hbv Hss Hc Hlok Hreg Hrauth Hmlock Hpeers Hcl Hrc Hcid Hclg Hvcn
    Hrms Hmembers HclBe Hmem HisCI HbtEnd Hcons Hbh Hthr Happ Hown Hrt HmetaB HmetaSnap HhkAt
    Hck Hlate Hpath Hbfile Hdirs Hrcd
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
  · ipureintro; exact Hlty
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
  isplitl [Hnew]
  · isplitl [Hnew]; · iexact Hnew
    ipureintro; trivial
  isplitr
  · ipureintro; exact ⟨hm0, hi, hrk0⟩
  ipureintro; exact hγo

/-- **`bootRestartG.okRK` at split-share `applyThreadQ … q` and installed `(Pr, Hk)`**
(selected-owner restart port; trailing optional `Pr`, `Hk`, `q := (1 : Qp).half`). -/
theorem bootRestartG.okRKQ [inj : go.BasicIntoValInj]
    (hRows : bootClusterRowsR.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (N : Nat) (dir : w64 → List GoString) (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel)
    (D : backend.Data) (M : GMap Loc MemStorNamesRec) (b : Loc) (bs : bootstrappedServer)
    (sto : bootstrappedStorage) (bk : bootstrappedBackend) (bw : bootstrappedWAL) (bc : bootstrappedCluster)
    (bv : bootstrappedRaft) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cid : w64) (cs : ConfStateM)
    (ps : List w64) (h : WalH GF) (i0 : Fs.Ino)
    (hM : M.lookup bv.storage' = none)
    (hps : ps ≠ [] ∧ ps.Nodup ∧ W64 0 ∉ ps ∧ id ∈ ps ∧ γ.vs = ps ∧ srvBootLogOk ps γ.boot)
    (hsort : membership.idsSorted (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem (ps.take (min (uint.nat i) γ.boot.length)))
    (hdir : ∀ f ∈ ps.take (min (uint.nat i) γ.boot.length),
      ((restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem.lookup f).map apply.MemberM.peerURLs = some (dir f))
    {U : w64 → Option (List GoString)} (hU : ∀ k us, U k = some us → us = dir k)
    (hUb : U = membership.memUrls (memBoot γ.boot))
    (hid : bc.nodeID' = id) (hrm : bc.remotes' = slice.nil) (hcs : v3ConfStateIs D cs)
    (hD : bootBackendDataR γA D) (hi : γA.m0.1 = i) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF) {rd : Bool} (γo : Option backend.BNames := none)
    (hγo : ∀ γ' : backend.BNames, γo = some γ' → d.γB = γ' := by intro _ h; cases h)
    (Pr : ApplyNames → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True))
    (HkOk : ApplyNames → backend.BParams → (backend.Data → IProp GF) → Prop := fun _ _ _ => True)
    (hHkOk : HkOk γA d.P Hk := by trivial)
    (q : Qp := (1 : Qp).half) :
    (b ↦ bs : IProp GF) ∗ bs.storage' ↦ sto ∗ sto.backend' ↦ bk ∗ sto.wal' ↦ bw ∗ bs.cluster' ↦ bc ∗
      bs.raft' ↦ bv ∗
      transport.peerRtOk bs.prt' ∗
      wal.restartOkL cfg id cid bw.w' h σ Hs ∗ (∃ qp, walAreaHeld h.toWalA qp) ∗
      snap.isSnapshotter bs.ss' (config.snapDirOf cfg.DataDir') ∗
      bootRaftBuiltR cfg id σ cs bv ∗ memStorRegAuth M ∗
      bootClusterDoneR bc.cl' d.be cid (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem U
        (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).bk ∗
      bootBackendRowsRAtXQ cfg bk γA q cil d γ.cl σ.hs.Term' (bootPathRow cfg d.γB.db (some i0)) Lk rd ∗
      bootNewPoolM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) (bootLeft N) d.be D (some i0)
        (Pr γA) Hk ∗
      dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (claimOfP d.P D) ∗
      ⌜cfg.DataDir'.length < 2 ^ 60⌝ ⊢
    |={⊤}=> bootOkRK cfg γ id N dir σ Hs i L D M b (some i0) (Lk := Lk) (Ir := Ir) (hw := some h) (γo := γo)
      (rd := rd) (Pr := Pr) (Hk := Hk) (HkOk := HkOk) (qo := some q) := by
  subst hUb
  obtain ⟨hne, hnd, hnz, hin, hvs, hlog⟩ := hps
  obtain ⟨hm0, hrk0⟩ := hD
  iintro ⟨Hb, Hsto, Hbk, Hbw, Hbc, Hbv, #Hprt, Hwal, Harea, #Hss, Hr, Hrauth, Hcl, Hbe, Hnew, Hck, Hdirs⟩
  iunfold bootClusterDoneR at Hcl
  iNamed Hcl
  icases Hmem with ⟨Hmem, Hvt⟩
  ihave ⟨Hmem, #Hmembers⟩ := hRows bc.cl' cid _ _ dir hsort (restModelAt_memIdsOk _ _ _ _) hdir $$ [Hmem]
  · iframe Hmem; iframe #
  icombine Hmem Hvt as Hmem
  ihave #Hrcd : srvClusterDir (GF := GF) bc.cl' dir $$ []
  · iunfold srvClusterDir; iexists _; iframe Hrcu; ipureintro; exact hU
  iunfold bootRaftBuiltR at Hr
  iNamed Hr
  iunfold bootBackendRowsRAtXQ at Hbe
  iNamed Hbe
  imod (memStorReg_register M bv.storage' γs hM) $$ Hrauth with ⟨Hrauth, #Hreg⟩
  ihave #Hrms : bc.remotes' ↦*□ ([] : List Loc) $$ []
  · rw [hrm]; iapply ownSlice_nil
  imodintro
  iunfold bootOkRK
  iexists bs, sto, bk, bw, bc, bv, cv, lok, γs, [], ps, [], cid, cil, γA, d
  iunfold bootPathRow at Hpath
  iframe Hb Hsto Hbk Hbw Hbc Hbv Hss Hc Hlok Hreg Hrauth Hmlock Hpeers Hcl Hrc Hcid Hclg Hvcn
    Hrms Hmembers HclBe Hmem HisCI HbtEnd Hcons Hbh Hthr Happ Hown Hrt HmetaB HmetaSnap HhkAt
    Hck Hlate Hpath Hbfile Hdirs Hrcd
  obtain ⟨hcfg, hhb, hlg, hcid⟩ := Hraft
  isplitr; · iexact Hprt
  isplitl [Hwal Harea]
  · iexists h; iframe Hwal Harea; ipureintro; right; rfl
  isplitr; · ipureintro; exact ⟨hcfg, hhb, hlg, hcid, hne, hnd, hnz, by rw [hcid]; exact hin, hvs, hlog⟩
  isplitr; · ipureintro; exact Hlty
  isplitr; · ipureintro; exact hM
  isplitl [Hrest]; · iexists cs; iframe Hrest; ipureintro; exact hcs
  isplitr; · ipureintro; exact Hγsz
  isplitr; · ipureintro; exact hid
  isplitr; · iapply BigSepL.bigSepL_nil.2; itrivial
  isplitr; · ipureintro; rfl
  isplitr; · ipureintro; exact Hclnn
  isplitr; · ipureintro; exact Hci
  isplitr; · ipureintro; exact HγB
  isplitr; · ipureintro; exact Hbe
  isplitl [Hnew]
  · isplitl [Hnew]; · iexact Hnew
    ipureintro; exact hHkOk
  isplitr; · ipureintro; exact ⟨hm0, hi, hrk0⟩
  ipureintro; exact hγo

/-- **`bootRestartG.okRKQ` at saved-CI (`ciSaved gBoot γ.cl`), `bootSeal gBoot i`, and lock-data family `TM`**
(saved-CI selected-owner restart port: consumes `bootBackendRowsRAtXQS`, preserves `bootSeal gBoot i`,
and targets `bootOkRK ... (CIP := ciSaved gBoot γ.cl) (TM := TM)`). -/
theorem bootRestartG.okRKQS [inj : go.BasicIntoValInj]
    (hRows : bootClusterRowsR.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (N : Nat) (dir : w64 → List GoString) (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel)
    (D : backend.Data) (M : GMap Loc MemStorNamesRec) (b : Loc) (bs : bootstrappedServer)
    (sto : bootstrappedStorage) (bk : bootstrappedBackend) (bw : bootstrappedWAL) (bc : bootstrappedCluster)
    (bv : bootstrappedRaft) (gBoot : GName)
    (TM : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cid : w64) (cs : ConfStateM)
    (ps : List w64) (h : WalH GF) (i0 : Fs.Ino)
    (hM : M.lookup bv.storage' = none)
    (hps : ps ≠ [] ∧ ps.Nodup ∧ W64 0 ∉ ps ∧ id ∈ ps ∧ γ.vs = ps ∧ srvBootLogOk ps γ.boot)
    (hsort : membership.idsSorted (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem (ps.take (min (uint.nat i) γ.boot.length)))
    (hdir : ∀ f ∈ ps.take (min (uint.nat i) γ.boot.length),
      ((restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem.lookup f).map apply.MemberM.peerURLs = some (dir f))
    {U : w64 → Option (List GoString)} (hU : ∀ k us, U k = some us → us = dir k)
    (hUb : U = membership.memUrls (memBoot γ.boot))
    (hid : bc.nodeID' = id) (hrm : bc.remotes' = slice.nil) (hcs : v3ConfStateIs D cs)
    (hD : bootBackendDataR γA D) (hi : γA.m0.1 = i) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF) {rd : Bool} (γo : Option backend.BNames := none)
    (hγo : ∀ γ' : backend.BNames, γo = some γ' → d.γB = γ' := by intro _ h; cases h)
    (Pr : ApplyNames → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True))
    (HkOk : ApplyNames → backend.BParams → (backend.Data → IProp GF) → Prop := fun _ _ _ => True)
    (hHkOk : HkOk γA d.P Hk := by trivial)
    (q : Qp := (1 : Qp).half) :
    (b ↦ bs : IProp GF) ∗ bs.storage' ↦ sto ∗ sto.backend' ↦ bk ∗ sto.wal' ↦ bw ∗ bs.cluster' ↦ bc ∗
      bs.raft' ↦ bv ∗
      transport.peerRtOk bs.prt' ∗
      wal.restartOkL cfg id cid bw.w' h σ Hs ∗ (∃ qp, walAreaHeld h.toWalA qp) ∗
      snap.isSnapshotter bs.ss' (config.snapDirOf cfg.DataDir') ∗
      bootRaftBuiltR cfg id σ cs bv ∗ memStorRegAuth M ∗
      bootClusterDoneR bc.cl' d.be cid (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem U
        (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).bk ∗
      bootBackendRowsRAtXQS cfg bk gBoot TM γA q cil d γ.cl σ.hs.Term' (bootPathRow cfg d.γB.db (some i0)) Lk rd ∗
      bootNewPoolM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (TM γA.ph γB d.P (Ir γB) (fun _ => iprop(True)))) (bootLeft N) d.be D (some i0)
        (Pr γA) Hk ∗
      dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (claimOfP d.P D) ∗
      ⌜cfg.DataDir'.length < 2 ^ 60⌝ ⊢
    |={⊤}=> bootSeal gBoot i ∗
      bootOkRK cfg γ id N dir σ Hs i L D M b (some i0) (Lk := Lk) (Ir := Ir) (hw := some h) (γo := γo)
        (rd := rd) (Pr := Pr) (Hk := Hk) (HkOk := HkOk) (qo := some q)
        (CIP := ciSaved gBoot γ.cl) (TM := TM) := by
  subst hUb
  obtain ⟨hne, hnd, hnz, hin, hvs, hlog⟩ := hps
  obtain ⟨hm0, hrk0⟩ := hD
  iintro ⟨Hb, Hsto, Hbk, Hbw, Hbc, Hbv, #Hprt, Hwal, Harea, #Hss, Hr, Hrauth, Hcl, Hbe, Hnew, Hck, Hdirs⟩
  iunfold bootClusterDoneR at Hcl
  iNamed Hcl
  icases Hmem with ⟨Hmem, Hvt⟩
  ihave ⟨Hmem, #Hmembers⟩ := hRows bc.cl' cid _ _ dir hsort (restModelAt_memIdsOk _ _ _ _) hdir $$ [Hmem]
  · iframe Hmem; iframe #
  icombine Hmem Hvt as Hmem
  ihave #Hrcd : srvClusterDir (GF := GF) bc.cl' dir $$ []
  · iunfold srvClusterDir; iexists _; iframe Hrcu; ipureintro; exact hU
  iunfold bootRaftBuiltR at Hr
  iNamed Hr
  iunfold bootBackendRowsRAtXQS at Hbe
  iNamed Hbe
  imod (memStorReg_register M bv.storage' γs hM) $$ Hrauth with ⟨Hrauth, #Hreg⟩
  ihave #Hrms : bc.remotes' ↦*□ ([] : List Loc) $$ []
  · rw [hrm]; iapply ownSlice_nil
  imodintro
  isplitr
  · rw [← hi]; iexact Hseal
  iunfold bootOkRK
  iexists bs, sto, bk, bw, bc, bv, cv, lok, γs, [], ps, [], cid, cil, γA, d
  iunfold bootPathRow at Hpath
  iframe Hb Hsto Hbk Hbw Hbc Hbv Hss Hc Hlok Hreg Hrauth Hmlock Hpeers Hcl Hrc Hcid Hclg Hvcn
    Hrms Hmembers HclBe Hmem HisCI HbtEnd Hcons Hbh Hthr Happ Hown Hrt HmetaB HmetaSnap HhkAt
    Hck Hlate Hpath Hbfile Hdirs Hrcd
  obtain ⟨hcfg, hhb, hlg, hcid⟩ := Hraft
  isplitr; · iexact Hprt
  isplitl [Hwal Harea]
  · iexists h; iframe Hwal Harea; ipureintro; right; rfl
  isplitr; · ipureintro; exact ⟨hcfg, hhb, hlg, hcid, hne, hnd, hnz, by rw [hcid]; exact hin, hvs, hlog⟩
  isplitr; · ipureintro; exact Hlty
  isplitr; · ipureintro; exact hM
  isplitl [Hrest]; · iexists cs; iframe Hrest; ipureintro; exact hcs
  isplitr; · ipureintro; exact Hγsz
  isplitr; · ipureintro; exact hid
  isplitr; · iapply BigSepL.bigSepL_nil.2; itrivial
  isplitr; · ipureintro; rfl
  isplitr; · ipureintro; exact Hclnn
  isplitr; · ipureintro; exact Hci
  isplitr; · ipureintro; exact HγB
  isplitr; · ipureintro; exact Hbe
  isplitl [Hnew]
  · isplitl [Hnew]; · iexact Hnew
    ipureintro; exact hHkOk
  isplitr; · ipureintro; exact ⟨hm0, hi, hrk0⟩
  ipureintro; exact hγo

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
    [ReceiptBoundLe GF (2 ^ 60)] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ps : List w64)
    (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel) (D : backend.Data)
    (M : GMap Loc MemStorNamesRec) (a : WalA GF) (cid : w64) (Rk : IProp GF)
    (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (PostW : Loc → IProp GF) (PostH : WalH GF → IProp GF)
    (hL : bootRestartG.lens (GF := GF) (hG := hG) Nk Wt RowsT RowsP Sl a id cid iw σ Hs o0 o1 PostW)
    (hPostW : ∀ w, PostW w ⊢ bootWalPostG cfg a id cid σ Hs PostH w)
    (hBack : ∀ x, bootstrapBackend.specRestartAtM (GF := GF) (hG := hG) nt (bootFwL Wt Sl o0 a id cid σ Hs) FwT
      (Ph x) (Tk x) false)
    (hTT : nt = false → bootRestartG.tornTail.law (GF := GF) (hG := hG) Wt Sl o0 a id cid σ Hs FwT)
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
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem.lookup f).map
          apply.MemberM.peerURLs =
        ((memBoot (γ.boot.take (min (uint.nat i) γ.boot.length))).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem ∧
      (clusterVerLogOk L ∧
        -- (F12, 2026-12-10, #84 7579604207) the rest model's buckets at the log an image of its members
        membership.clusterImageOk (restModel (W64 0) γ.boot L).bk
          (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem) ∧ (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      threadBound GF ≤ backend.rdPoolN ∧ a.dir = srvWalDirOf cfg.DataDir')
    (Hsot : nt = false → storage.snapOpensOk) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot i L D ∧ imageStOk (kvModel γk A) (crevOf γk A) ∧ mvcc.svKeyOk D⌝ ∗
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
        -- (row 6b-2, 2026-12-19) with a capability `C`, as `bootstrapSnapshot`'s restart mode's
        (snapDirPre (config.snapDirOf cfg.DataDir') γd img Rm C ∨
          snapDirReopen (config.snapDirOf cfg.DataDir') γd img Rm C) ∗
        -- the torn law's input and the revival's take, returning the revival's bundle (`specRestartAtM`'s)
        (∃ x : X, □ Ph x cfg.DataDir' ∗
          (∀ j : w64, ⌜uint.Z i < uint.Z j ∧ uint.Z σ.base.index' < uint.Z j⌝ -∗ Tk x j -∗ Rk -∗ £ 1 -∗
            |NC={⊤}=> ∃ (Dj : backend.Data) (Rj : IProp GF) (c1R : Qp) (s1R : Option Qp) (js : Fs.Ino) (FR : Fs.Ino → IProp GF),
              ⌜fracRest c1R s1R⌝ ∗ storage.snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) c1R js FR Rj ∗
              ⌜metaIs Dj (j, metaTermOf Dj) ∧ mvcc.svKeyOk Dj⌝ ∗ (⌜j = W64 0⌝ ∨ □ srvCIPair γ.cl j (metaTermOf Dj)) ∗
              (∀ (γo : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (P : BParams) (W Pk : BNames → IProp GF),
                Kp -∗ openOutM (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 cfg.UnsafeNoFsync' (fun _ => Qs) i0 md0 -∗
                bkRecPartsQ cfg j Dj γo (md0.at i0).tagOf s1R js FR c2 s2 (bmJ j Dj) (QuJ j) (QcJ j) (QrJ j Dj) P W Pk))) ∗
        Rk ∗ threadTok ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          (∃ h : WalH GF, bootOkRK cfg γ id N dir σ Hs i L D M b (some i0) (Lk := Lk) (Ir := Ir)
              (hw := some h) ∗ ⌜h.toWalA = a⌝ ∗ PostH h) ∗
          Kp ∗ Qk ∗ memStorCells M ∗ Rk ∗ snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm ∗ snapDirAll γd ∗ C) }} := by
  obtain ⟨Hbi, Hic, Hrf, Hbc, Hb0, Hcok, Hfnc, Hwd, Hdb, Hwb, Hst, Hvot, Hcv, Hit, Hbnd, Hadir⟩ := Hpure
  obtain ⟨KB0, IC0, Out0, gic0, gout0, γt0, gq0, hlc0, hKB0, rfl⟩ : ∃ KB IC Out gic gout γt gq h hK,
      md0 = BModeF.crash KB IC Out gic gout γt gq h hK := by
    cases md0 with
    | plain => simp [BModeF.at, BMode.tagOf] at hmd0
    | crash KB IC Out gic gout γt gq h hK => exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  haveI : ThreadBoundLe GF (2 ^ 29) := ⟨by have := Hbnd; unfold backend.rdPoolN at this; omega⟩
  haveI inj : go.BasicIntoValInj := inferInstance
  iintro #Hpkg Himg #Hpair
  icases Himg with ⟨%γk, %A, %u, ⟨%Hk0, %HI, -, %HsvI⟩, -⟩
  wp_start as ⟨#Hzlg, Hfg, Hvoff, #Hro, Hrauth, HMc, Hw, #HSl, Hfh, ⟨%qp, Harea⟩, #Htp, HFx, HnewF, #HicL0,
    #HicLJ, #Hstop, HKp, #HpathL, Hdirs, Hsd, ⟨%x, #Hph, Htake⟩, HRk, Htok, HLB, HIr⟩
  ihave %Hlgnn := zapLoggerOk_ne_null cfg.Logger' $$ Hzlg
  icases walAreaHeld_facts a qp $$ Harea with ⟨Harea, %Hfacts⟩
  obtain ⟨Hia, Hca, Hpf⟩ := Hfacts
  have Hadir' : a.dir = cfg.DedicatedWALDir' := by rw [Hadir, Hwd]
  have Hlen : cfg.DataDir'.length < 2 ^ 60 := dataDir_len_of_walDir Hadir a.fits
  have Hwne : cfg.DedicatedWALDir' ≠ [] := by
    rw [Hwd]; unfold srvWalDirOf; simp
  have Hdne : a.dir ≠ [] := by rw [Hadir']; exact Hwne
  ihave #Hlent := hL.hlent $$ HSl
  wp_auto
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_join (iprop(True) : IProp GF) with [] as -
  · ihave #Hhpkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.dustin.go_humanize $$ []
    · iPkgInit
    ihave Hsi : (srvInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, ⟨%rs, #Hrs⟩, -⟩
    wp_apply hC.hUint as %f0 -
    wp_apply hC.hBytes as %hs -
    wp_apply hC.hStr as %f1 -
    wp_apply hC.hInt as %f2 -
    wp_apply hC.hStr as %f3 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hC.hWarn
    · iexact Hzlg
    wp_join_done
    itrivial
  · itrivial
  ihave #Hfpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  ihave #Hmpkg : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hwpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp $$ []
  · iPkgInit
  ihave #Hppkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  iunfold srvRestartDirs at Hdirs
  icases Hdirs with ⟨Hdd, Hmd⟩
  -- (2) `TouchDirAll(cfg.DataDir)`
  wp_apply (bootFs.restartDir_touch hC.hTouch cfg.DataDir' cfg.Logger') $$ [Hdd] as %terr Ht
  · iframe Hdd; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, Hdprobe, Hab1⟩)
  · obtain ⟨ti, rfl⟩ : ∃ ti, terr = GoInterface.ok ti := by
      cases terr with
      | nil => exact absurd rfl Hne
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    rw [show (go!"cannot access data directory: %w" : GoString) =
      go!"cannot access data directory: " ++ go!"%w" from rfl]
    wp_apply (hC.hWrap go!"cannot access data directory: " _ ti (DFrac.own 1) (by decide))
      $$ [$Hasl $Hte] as %e0 -
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact fun h => nomatch h
  subst Heq
  icases bootFs.restartDir_of_probe _ $$ [Hdprobe Hab1] with ⟨-, Hab1⟩
  · iframe Hdprobe Hab1
  wp_auto
  -- (3) `TouchDirAll(cfg.MemberDir())`
  wp_apply (hC.hMemberDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDD
  · iframe DataDirF
  wp_apply (bootFs.restartDir_touch hC.hTouch (path.joinModel [cfg.DataDir', go!"member"]) cfg.Logger') $$ [Hmd]
    as %terr Ht
  · iframe Hmd; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, Hmprobe, -⟩)
  · obtain ⟨ti, rfl⟩ : ∃ ti, terr = GoInterface.ok ti := by
      cases terr with
      | nil => exact absurd rfl Hne
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    rw [show (go!"cannot access member directory: %w" : GoString) =
      go!"cannot access member directory: " ++ go!"%w" from rfl]
    wp_apply (hC.hWrap go!"cannot access member directory: " _ ti (DFrac.own 1) (by decide))
      $$ [$Hasl $Hte] as %e0 -
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact fun h => nomatch h
  subst Heq
  wp_auto
  -- (4) `bootstrapSnapshot(cfg)`, its restart arm
  have hSnapT := hC.hSnap cfg (.restart γd img Rm C) Hlen trivial
  try simp only at hSnapT
  wp_apply hSnapT $$ [Hsd Hab1] as %ss ⟨#Hss, #Hsdo, HCs⟩
  · iframe Hsd Hab1; try iframe #
  -- (5) `rafthttp.NewRoundTripper(cfg.PeerTLSInfo, cfg.PeerDialTimeout())`
  wp_apply (hC.hPDT cfg_ptr cfg.ElectionTicks' cfg.TickMs') as %dt -
  · iframe #
  wp_apply (hC.hNRT _ _ Hcok.2.2.2.2.2.1) as %prt %perr Hprt
  icases Hprt with (%Hne | ⟨%Heq, #HprtOk⟩)
  · obtain ⟨pi, rfl⟩ : ∃ pi, perr = GoInterface.ok pi := by
      cases perr with
      | nil => exact absurd rfl Hne
      | ok pi => exact ⟨pi, rfl⟩
    wp_auto
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  subst Heq
  wp_auto
  -- (6) `wal.Exist(cfg.WALDir())` on the lent files: `true`
  wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD
  · iframe DedicatedWALDirF
  have hExT := wal.Exist.wp_filesLent hC.hEx Nk Wt RowsT RowsP a iw qp o0 Hia hL.hNk hL.hrowAt
  rw [Hadir'] at hExT
  wp_apply hExT $$ [Hw Hfh Harea] as %hb ⟨%Hhb, Hw, Hfh, Harea⟩
  · iframe Hw Hfh Harea; iframe #
  subst Hhb
  wp_auto
  -- (8) `wal.Unsaved(cfg.Logger, cfg.WALDir())` on the lent files: not `true`
  wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD2
  · iframe DedicatedWALDirF
  have hUnT := wal.Unsaved.wp_filesLent hC.hUn Nk Wt RowsT RowsP cfg.Logger' a iw qp o0 hL.hNk hL.hrowAt
  rw [Hadir'] at hUnT
  wp_apply hUnT $$ [Hw Hfh Harea] as %ub %uerr ⟨%Hub, Hw, Hfh, Harea⟩
  · iframe Hw Hfh Harea; iframe #
  subst Hub
  try wp_auto
  wp_join at next with [unsaved uerr]
  · cases uerr with
    | nil =>
      wp_auto
      wp_join_done
    | ok ue =>
      wp_auto
      wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD3
      · iframe DedicatedWALDirF
      wp_apply hC.hStr as %f1 -
      wp_apply hC.hErr as %f2 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      wp_auto
      wp_apply hC.hWarn
      · iexact Hzlg
      wp_join_done
  -- (12) `bootstrapBackend(cfg, true)` in the open mode, the WAL's files form `bootFwL`: the skip arm
  have Hm0 : metaIs D (i, metaTermOf D) ∧ mvcc.svKeyOk D := ⟨imageRestAt_metaIs HI, HsvI⟩
  have Hbase : uint.Z σ.base.index' ≤ uint.Z i := by
    have : σ.b = uint.nat σ.base.index' := rfl
    simp only [uint.nat] at this Hbi
    word
  ihave HFw : bootFwL Wt Sl o0 a id cid σ Hs (openFrameM (BModeF.crash KB0 IC0 Out0 gic0 gout0 γt0 gq0 hlc0 hKB0) Qc0) a id cid σ Hs $$ [Hw Hfh]
  · iunfold bootFwL; iframe Hw Hfh HSl; try (ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
  -- (d6 4a′) `specRestartAtM`'s laws at the trivial row `Q := True`
  ihave #HicL0q : iprop(□ ∀ k : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg)) ((BModeF.crash KB0 IC0 Out0 gic0 gout0 γt0 gq0 hlc0 hKB0).at k)
      (if uint.Z (i, metaTermOf D).1 < uint.Z σ.base.index' then (fun _ _ => iprop(True)) else (fun _ _ => iprop(True)))) $$ []
  · rw [ite_self]; iexact HicL0
  ihave #HicLJq : iprop(□ ∀ (j : w64) (Dj : Data) (is k : Fs.Ino), bootIcLaw γ.cl (bootP (storage.openLimit cfg))
      ((bmJ j Dj is).at k) (if j = σ.base.index' then (fun _ _ => iprop(True)) else (fun _ _ => iprop(True)))) $$ []
  · iintro !> %j %Dj %is %k
    have he : (if j = σ.base.index' then (fun _ _ => iprop(True)) else (fun _ _ => iprop(True)) :
        backend.BNames → w64 → IProp GF) = fun _ _ => iprop(True) := ite_self _
    rw [he]
    ihave HJ := HicLJ $$ %j %Dj %is %k
    iexact HJ
  ihave HQt : iprop(∀ γB : backend.BNames, (iprop(True) : IProp GF)) $$ []
  · iintro %_; itrivial
  wp_apply (hBack x cfg N γ.cl a id cid σ Hs qp D (i, metaTermOf D) D (σ.base.index', W64 0) iprop(True) Rk Lk Ir
      (fun _ _ => iprop(True))
      Fx (BModeF.crash KB0 IC0 Out0 gic0 gout0 γt0 gq0 hlc0 hKB0) i0 Qu0 Qc0 Qs Kp
      1 none (fun i => onFs (bbolt.fileHoldsMDurS i D)) c2 s2 bmJ QuJ QcJ QrJ
      Hlen Hcok Hwb Hdb (fun h => ⟨imageRestAt_ne_empty HI, Hwd, Hsot h⟩) rfl hfr bootQMono_true hExFx)
      $$ [Hfg Hvoff HFx HnewF HKp HFw Harea HRk Htake HLB HIr HQt] as %bkl %berr Hb
  · iframe Hfg Hvoff HFx HnewF HKp HFw Harea HLB HIr HQt; iframe #
    isplitr
    · ipureintro
      refine ⟨Hadir', Hdne, Hia, Hca, Hpf, fun h => absurd h (by simp only; word), Hm0, rfl,
        fun h => absurd h (by simp only; word)⟩
    isplitr
    · iintro !> %γo %P0 %W0 %Pk0 %P %W %Pk %_ %h
      iexfalso; ipureintro; simp only at h; word
    isplitr
    · icases Hpair with (%H0 | #Hp)
      · ileft; ipureintro; exact H0
      · iright; iexact Hp
    isplitr
    · iintro !> H; iunfold bootFwL at H; iunfold bootFwL; iexact H
    isplitr
    · iintro !> H; iunfold bootFwL at H; iunfold bootFwL; iexact H
    isplitr
    · iintro %h; iexfalso; ipureintro; simp only at h; word
    isplitr
    · imodintro; iintro %h; iexfalso; ipureintro; simp only at h; word
    first
      | (isplitr; (· iintro !>; iexact Hph); isplitl [HRk]; (· iexact HRk); iexact Htake)
      | (isplitl [HRk]; (· iexact HRk); iexact Htake)
  icases Hb with (%Hne | Hb | Hto)
  rotate_right
  · -- the files torn: the torn tail on the lent files (`hTT`)
    icases Hto with ⟨%Hto, Harea, Htorn, %bk, %s, Hbk, %Hs1, %co, Hsnap⟩
    obtain ⟨Heq, Hnt⟩ := Hto
    subst Heq
    have hne : snapPairOf (Option.map SnapC.model
        (some (⟨none, some ⟨co, some s.1, some s.2, []⟩, []⟩ : SnapC))) ≠ basePair σ := by
      intro h
      have h1 : s.1 = σ.base.index' := congrArg Prod.fst h
      rw [h1] at Hs1
      simp at Hs1
    obtain ⟨hTF, hTW⟩ := hTT Hnt cfg bkl bk (some ⟨none, some ⟨co, some s.1, some s.2, []⟩, []⟩) a id cid σ Hs qp
      Hcok.2.2.2.2.2.2.1 Hadir' Hdne Hia Hca Hpf hne
    icases hTF $$ Htorn with ⟨Hfw, Htorn⟩
    iunfold bootFwL at Hfw
    icases Hfw with ⟨-, Hw, -, Hfh⟩
    wp_auto
    -- (14) `fileutil.IsDirWriteable(cfg.WALDir())` on the lent files
    wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD4
    · iframe DedicatedWALDirF
    have hWDT := bootstrapWalDirWriteable.wp_filesLent hC.hIDW Nk Wt RowsT RowsP a iw qp o0 hL.hNk hL.hrowAt
    rw [Hadir'] at hWDT
    wp_apply hWDT $$ [Hw Hfh Harea] as %werr ⟨#Hwe, Hw, Hfh, Harea⟩
    · iframe Hw Hfh Harea; iframe #
    cases werr with
    | ok wi =>
      wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      wp_auto
      ihave #Hwe' := fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hwe
      rw [show (go!"cannot write to WAL directory: %w" : GoString) =
        go!"cannot write to WAL directory: " ++ go!"%w" from rfl]
      wp_apply (hC.hWrap go!"cannot write to WAL directory: " _ wi (DFrac.own 1) (by decide))
        $$ [Hasl] as %e0 -
      · iframe Hasl Hwe'
      iapply HΦ
      iframe Htok
      ileft; ipureintro; exact fun h => nomatch h
    | nil =>
    wp_auto
    -- (16) `bootstrapWALFromSnapshot(cfg, backend)`: no return on the torn files
    wp_apply hC.hInfo
    · iexact Hzlg
    ihave Htorn := Htorn $$ [Hw Hfh]
    · iunfold bootFwL; iframe Hw Hfh HSl; try (ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    wp_apply hTW $$ [Hbk Hsnap Htorn Harea] as %bw %e Hf
    · simp only [snapOptCC]
      iframe Hbk Hsnap Htorn Harea; iframe #
    iexfalso; iexact Hf
  · obtain ⟨bi, rfl⟩ : ∃ bi, berr = GoInterface.ok bi := by
      cases berr with
      | nil => exact absurd rfl Hne
      | ok bi => exact ⟨bi, rfl⟩
    wp_auto
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  icases Hb with ⟨%Heq, Harea, HFw, HRk, %bk, %γA, %cil, %d, %Dn, Hbk, %Hbk0, ⟨%co, Hsnap⟩, Hwbt, Hbr⟩
  subst Heq
  icases Hbr with (⟨%Hskip, HKp, Hrows, Hnew, -⟩ | ⟨%Hrec, -, -, -⟩)
  rotate_left
  · exfalso; (try simp only at Hrec); word
  obtain ⟨-, hDn, Hm0eq⟩ := Hskip
  subst Dn
  obtain ⟨HbeEx, HbD⟩ := Hbk0
  have HbeT : bk.beExist' = true := by
    cases h : bk.beExist'
    · exact absurd (HbeEx h) (imageRestAt_ne_empty HI)
    · rfl
  try simp only [BModeF.at, BMode.tagOf]
  -- the record's path row from the kept open's output (`bootPathLaw`), with the open's tag
  iunfold bootBackendRowsRX at Hrows
  iNamed Hrows
  iunfold bootPathLaw at HpathL
  ihave Hpp := HpathL $$ %d.γB %d.P %(fun _ => mvcc.api.mvccW d.gx)
    %(fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) [Hpath]
  · try simp only [BModeF.at, BMode.tagOf]
    iexact Hpath
  imod Hpp with ⟨Hpath, HQk⟩
  try simp only [BModeF.at, BMode.tagOf]
  ihave Hrows : bootBackendRowsRX cfg bk γA cil d γ.cl (bootPathRow cfg d.γB.db (some i0)) Lk
    $$ [Hthr Happ Hown Hrt HmetaB Hlate Hpath]
  · iunfold bootBackendRowsRX
    iframe Hthr Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hcons Hbh HbootM HbootRT0 HmetaSnap HhkAt Hbfile
    ipureintro; exact ⟨Hci, HγB, Hbe⟩
  iunfold bootFwL at HFw
  icases HFw with ⟨-, Hw, -, Hfh⟩
  wp_auto
  -- (14) `fileutil.IsDirWriteable(cfg.WALDir())` on the lent files
  wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD4
  · iframe DedicatedWALDirF
  have hWDT := bootstrapWalDirWriteable.wp_filesLent hC.hIDW Nk Wt RowsT RowsP a iw qp o0 hL.hNk hL.hrowAt
  rw [Hadir'] at hWDT
  wp_apply hWDT $$ [Hw Hfh Harea] as %werr ⟨#Hwe, Hw, Hfh, Harea⟩
  · iframe Hw Hfh Harea; iframe #
  cases werr with
  | ok wi =>
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    ihave #Hwe' := fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hwe
    rw [show (go!"cannot write to WAL directory: %w" : GoString) =
      go!"cannot write to WAL directory: " ++ go!"%w" from rfl]
    wp_apply (hC.hWrap go!"cannot write to WAL directory: " _ wi (DFrac.own 1) (by decide))
      $$ [$Hasl $Hwe'] as %e0 -
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact fun h => nomatch h
  | nil =>
  wp_auto
  -- (16) `bootstrapWALFromSnapshot(cfg, backend)` over the lens
  wp_apply hC.hInfo
  · iexact Hzlg
  have Hle : uint.nat γA.m0.1 ≤ uint.nat σ.hs.Commit' := by
    rw [Hm0eq]; exact Hic
  icases walAreaHeld_parts a qp $$ Harea with ⟨Hapart, #Hreb⟩
  ihave Harea := Hreb $$ Hapart
  wp_apply (bootRestartG.walFromSnap_wp hC Nk Wt RowsT RowsP Sl a id cid iw σ Hs o0 o1 PostW hL cfg bkl bk co qp
      γA cil d γ.cl N D (some i0) (bootPathRow cfg d.γB.db (some i0)) Hfnc Hcok.2.2.2.2.2.2.1 Hadir' Hdne Hle Lk Ir)
    $$ [Hbk Hsnap Hw Hfh Harea Hrows Hnew]
    as %bwl %w %hp %esl %mp ⟨Hbw, Hbk, Hsnap, Hrows, Hnew, Hapart, Hmp, Hhs, %σr, %esL, -, #Hesl, Hents,
      %Hσr, %Hrd, HPW⟩
  · iframe Hbk Hsnap Hw Hfh Harea Hrows Hnew; iframe #
  icases bootBackendRowsRAtX_pure cfg bk γA cil d γ.cl σ.hs.Term' _ Lk $$ Hrows with ⟨Hrows, %Hbe⟩
  obtain ⟨Hbe1, HbeM, HbeR, HbeC⟩ := Hbe
  icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
  try wp_auto
  -- (18) `bootstrapCluster(cfg, bwal, prt)`
  wp_apply hC.hInfo
  · iexact Hzlg
  have hClusT := hC.hClus cfg bwl U bootRestartG.anyNet prt (DFrac.own 1)
    (bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp) (DFrac.own 1) (snapshotMetadata.mk id cid)
    (fun h => absurd h Hbwnn) (fun _ => rfl)
  simp only [Hbwnn, ↓reduceIte] at hClusT
  wp_apply hClusT $$ [Hmprobe Hbw Hmp] as %c %cerr ⟨Hbw, Hmp, Hc⟩
  · iframe Hmprobe Hbw Hmp; try iframe #
    ipureintro; exact ⟨Hlen, Hwne⟩
  icases Hc with (%Hne | ⟨%Heq, -, %bc, Hc, %Hbc, Hcb⟩)
  · obtain ⟨ci, rfl⟩ : ∃ ci, cerr = GoInterface.ok ci := by
      cases cerr with
      | nil => exact absurd rfl Hne
      | ok ci => exact ⟨ci, rfl⟩
    wp_auto
    iunfold bootBackendNewM at Hnew
    icases Hnew with ⟨Hnew, -⟩
    iunfold backend.newPostKM at Hnew
    icases Hnew with ⟨#HBS, #HSC, Hleft, -⟩
    ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ $$ HBS
    iunfold bootLeft at Hleft
    icases Hleft with ⟨-, Hopen⟩
    ipersist Hbk
    wp_apply (hC.hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB))) (fun _ => iprop(True))
      d.be (some i0)) $$ [Hopen]
    · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe1
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  subst Heq
  obtain ⟨Hbcid, Hbcrm⟩ := Hbc
  wp_auto
  -- (19) `bootstrapStorage(cfg, backend, bwal, cluster)`
  wp_apply hC.hInfo
  · iexact Hzlg
  have hStorT := bootstrapStorage.spec_restart hC.hStor a cfg bkl bwl c bc (DFrac.own 1) (DFrac.own 1) cid Hbwnn
  wp_apply hStorT as %sl Hs
  · iframe #
  -- (20) `cluster.Finalize(cfg, s)`, its restart arm, at the open's tag
  -- (F12, 2026-12-10, #84 7579604207) the image's tracked membership buckets are the rest model's, which are an image
  -- of its members (the contract's premise, beside the cluster version's)
  -- (F12 (A1), 2026-12-10) at the applied boot prefix's members (`restModelAt`, `k = min i bootLen`)
  have Himgok : membership.clusterImageOk (schema.withMemBkts (backend.rbData d.P D))
      (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem :=
    image_clusterImageOk_mem d.P HI (schema.kb_RB d _ (by decide)) (schema.kb_RB d _ (by decide))
      (schema.kb_RB d _ (by decide)) (ms := (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem)
      (by rw [Hk0]; exact Hcv.2)
  -- (F12 (A7), 2026-12-10) `Finalize`'s B9 (F-1's E1′ form) at the boot members' URL map: the local member is a
  -- boot member whether or not among the applied prefix's (`restMemAt_finalizeOk`)
  have Hfo := restMemAt_finalizeOk ps γ.boot L id (min (uint.nat i) γ.boot.length) Hst Hlog Hpsnd Hidps
  iunfold bootBackendNewM at Hnew
  icases Hnew with ⟨Hnew, Hck⟩
  have hFinT := hC.hFin cfg U c sl bc (bootstrappedStorage.mk bkl bwl) bk
      (bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp) d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) N D (DFrac.own 1) (DFrac.own 1) (DFrac.own 1)
      (DFrac.own 1) id cid (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem (membership.memUrls (memBoot γ.boot)) (some i0)
      (fun h => nomatch h) (fun _ => ⟨HbeT, Himgok, Hfo.1, Hfo.2.1, Hfo.2.2, Hvot⟩)
      Hbe1 HbeM HbeR HbeC
  simp only [↓reduceIte] at hFinT
  wp_apply hFinT $$ [Hc Hs Hbk Hbw Hnew Hwbt Hcb] as %ferr ⟨Hc, Hs, Hbk, Hbw, Hnew, #HnNC, Hfin⟩
  · iframe Hc Hs Hbk Hbw Hnew Hwbt Hcb; try iframe #
  rw [imageRestAt_withMemBkts HI] at *
  icases Hfin with (%Hne | ⟨%Heq, Hdone⟩)
  · obtain ⟨fi, rfl⟩ : ∃ fi, ferr = GoInterface.ok fi := by
      cases ferr with
      | nil => exact absurd rfl Hne
      | ok fi => exact ⟨fi, rfl⟩
    wp_auto
    iunfold bootNewPostIn at Hnew
    icases Hnew with ⟨#HBS, #HSC, Hleft, -⟩
    ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ $$ HBS
    iunfold bootLeft at Hleft
    icases Hleft with ⟨-, Hopen⟩
    ipersist Hbk
    wp_apply (hC.hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB))) (fun _ => iprop(True))
      d.be (some i0)) $$ [Hopen]
    · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe1
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  subst Heq
  -- (2026-12-22) the version field's tie at the rest model's buckets, as the image's
  ihave Hdone := bootClusterDoneR_bk (bk' := (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).bk) (fun hv => by
    have h := image_clusterVerIn d.P HI (schema.kb_RB d _ (by decide)) (min (uint.nat i) γ.boot.length) hv
    rw [Hk0] at h; exact h) $$ Hdone
  try wp_auto
  -- (22-25) the snapshot's conf state from the backend's members
  icases snapCC_meta_open bk.snapshot' _ $$ Hsnap with ⟨%pm, %Hsnn, Hsmeta, Hsm, Hsclose⟩
  rw [show decide (bk.snapshot' = null) = false from decide_eq_false Hsnn]
  try wp_auto
  rw [Hbe1]
  wp_apply (bootRestartG.confState_wp hC.hBCS Hbnd cfg.Logger' d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) N D (some i0)
      (membersDecode_rbData_of_image d HI) HbeM HbeR)
    $$ [Htok Hnew] as %csv ⟨Htok, Hnew, %keys, ⟨%Hkeys, %Hknd, %Hcsv⟩, Hvs, Hls⟩
  · iframe Htok Hnew; try iframe #
    ipureintro; exact Hlgnn
  icases smCC_setCS pm _ $$ Hsm with ⟨%pc, %Hpmnn, Hpc, Hset⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hs with ⟨Hs, %Hslnn⟩
  iStructNamedSuffix Hbw "W"
  iStructNamedSuffix Hs "S"
  wp_auto
  ihave Hcs0 := csOwn_of_struct cs_ptr csv.Voters' csv.Learners' _ _ ⊤ $$ [cs Hvs Hls]
  · isplitl [cs]
    · rw [← Hcsv]; iexact cs
    iframe Hvs Hls
  imod Hcs0
  icases csOptCC_of_ownCSM cs_ptr _ $$ Hcs0 with ⟨%cc, Hcc, %Hccm⟩
  ihave Hsm := Hset $$ %cs_ptr %(some cc) Hpc Hcc
  wp_apply (hC.hGI pm (DFrac.own 1) (some (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []))) $$ [Hsm] as Hsm
  · iframe #; simp only [smOptCC]; iexact Hsm
  wp_apply hC.hUint64 as %f0 -
  wp_apply (hC.hGT pm (DFrac.own 1) (some (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []))) $$ [Hsm] as Hsm
  · iframe #; iexact Hsm
  wp_apply hC.hUint64 as %f1 -
  ihave Hsm : smPtsCC pm (DFrac.own 1) (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []) $$ [Hsm]
  · simp only [smOptCC]; iexact Hsm
  iunfold smPtsCC at Hsm
  icases Hsm with ⟨%pc', %pi, %pt, %-, Hpc, Hcc, Hpi, Hoi, Hpt, Hot, Hpb⟩
  wp_auto
  wp_apply (hC.hCSS pc' (DFrac.own 1) (some cc)) $$ [Hcc] as %str Hcc
  · iframe #; iexact Hcc
  wp_apply hC.hStr as %f2 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply hC.hInfo
  · iexact Hzlg
  ihave Hsm : smPtsCC pm (DFrac.own 1) ⟨some cc, some σ.base.index', some σ.base.term', []⟩
    $$ [Hpc Hcc Hpi Hoi Hpt Hot Hpb]
  · iunfold smPtsCC
    iexists pc', pi, pt
    isplitr
    · ipureintro; exact Hpmnn
    iframe
  ihave Hsnap := Hsclose $$ %(SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []) Hsmeta Hsm
  ihave Hsa := snapArg_of_cc bk.snapshot' cc σ Hccm.2 $$ Hsnap
  ihave Hbw : (bwl ↦ bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp : IProp GF)
    $$ [lgW haveWALW wW stW entsW meta'W snapshotW]
  · iapply typedPointsto_combine _ _ _ Hbwnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hs : (sl ↦ bootstrappedStorage.mk bkl bwl : IProp GF) $$ [backendS walS]
  · iapply typedPointsto_combine _ _ _ Hslnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  try wp_auto
  -- (26) `bootstrapRaft(cfg, cluster, s.wal)`
  wp_apply hC.hInfo
  · iexact Hzlg
  obtain ⟨dw, ⟨hfc, -, -⟩, hrd⟩ := Hrd
  ihave Hez := entsPtsZ_of_walEntsIn esl esL dw.H dw.cut (basePair σ) σr σ hfc.2.2.2.2.2.2.2.1 hrd Hσr.2 $$ [Hesl Hents]
  · iframe Hents; iexact Hesl
  have hRaftT := hC.hRaft cfg U c bwl bc (bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp)
    (DFrac.own 1) (DFrac.own 1) (DFrac.own 1) (snapshotMetadata.mk id cid) σ cc.model (DFrac.own 1)
    DFrac.discard (by intro h; cases h)
  simp only [↓reduceIte] at hRaftT
  iapply wp_fupd
  wp_apply hRaftT $$ [Hbw Hmp Hsa Hhs Hez] as %rl ⟨Hbw, %bv, Hr, Hraft, Hmp, -, -⟩
  · iframe Hbw Hmp Hsa Hhs Hez; try iframe #
    isplitr
    · ipureintro
      refine ⟨Hcok.2.2.2.2.1, fun h => Hps0 (h ▸ Hidps), ?_, ?_⟩
      · rw [Hid]; exact HidOk.1
      · rw [Hid]; exact HidOk.2
    ipureintro
    refine ⟨Hrf.1, by have := Hrf.2.1; omega, Hb0⟩
  have hpe : ps = bootGo.ps U cfg.InitialClusterToken' := Hvs.symm.trans Hvsb
  have hsort := restMemAt_idsSorted γ.boot L ps (min (uint.nat i) γ.boot.length) Hst Hlog Hpsnd (by
      rw [hpe]; exact bootGo.ps_lt U _ (by rw [← hpe]; exact Hpsnd))
  have hcs : v3ConfStateIs D cc.model := by
    rw [Hccm.1]
    exact v3ConfStateIs_of_keys D (backend.rbData d.P D) (membersDecode_rbData_of_image d HI)
      (rbData_members d D) keys Hkeys Hknd
  icases bootRaftBuiltR_fresh M _ _ _ _ _ $$ HMc Hraft with ⟨%hM, HMc, Hraft⟩
  -- the open WAL from the handle step's result, the area's share rebuilt at it
  ihave HPW := hPostW w $$ HPW
  iunfold bootWalPostG at HPW
  icases HPW with ⟨%h, %hha, HrOk, HPH⟩
  ihave Harea : walAreaHeld h.toWalA qp $$ [Hapart]
  · rw [hha]; iapply Hreb $$ Hapart
  ihave Hok := bootRestartG.okRK hC.hRows cfg γ id N dir σ Hs i L D M _ _ (bootstrappedStorage.mk bkl bwl) bk
    (bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp) bc bv γA cil d cid cc.model ps h i0
    hM ⟨Hpsne, Hpsnd, Hps0, Hidps, Hvs, Hlog⟩ hsort (restMemAt_dir γ.boot L ps _ dir Hst Hlog Hpsnd Hdir)
    (memBootUrls_dir ps γ.boot dir Hlog Hdir) rfl Hbcid Hbcrm
    hcs HbD (by rw [Hm0eq]) Lk Ir (rd := false) $$ [«$r0» Hs Hbk Hbw Hc Hr HrOk Harea Hraft Hrauth Hdone Hrows Hnew Hck]
  · iframe «$r0» Hs Hbk Hbw Hc Hr HrOk Hraft Hrauth Hdone Hrows Hnew Hck; iframe Hss
    isplitr
    · iexact HprtOk
    isplitl [Harea]
    · iexists qp; iexact Harea
    ipureintro; exact Hlen
  imod Hok
  imodintro
  iapply HΦ
  iframe Htok
  iright
  isplitr
  · ipureintro; rfl
  iframe HKp HQk HMc HRk Hsdo HCs
  iexists h
  iframe Hok HPH
  ipureintro; exact hha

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
    [ReceiptBoundLe GF (2 ^ 60)] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ps : List w64)
    (σ : StorContents) (Hs : WalHist) (i : w64) (D : backend.Data) (j : w64) (Ls : List EntryModel)
    (Ds : backend.Data) (M : GMap Loc MemStorNamesRec) (R' : IProp GF) (a : WalA GF) (cid : w64) (Rk : IProp GF)
    (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (PostW : Loc → IProp GF) (PostH : WalH GF → IProp GF)
    (hL : bootRestartG.lens (GF := GF) (hG := hG) Nk Wt RowsT RowsP Sl a id cid iw σ Hs o0 o1 PostW)
    (hPostW : ∀ w, PostW w ⊢ bootWalPostG cfg a id cid σ Hs PostH w)
    (hBack : ∀ x, bootstrapBackend.specRestartAtM (GF := GF) (hG := hG) nt (bootFwL Wt Sl o0 a id cid σ Hs) FwT
      (Ph x) (Tk x) false)
    (hTT : nt = false → bootRestartG.tornTail.law (GF := GF) (hG := hG) Wt Sl o0 a id cid σ Hs FwT)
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
    (Hmeta : metaIs D (i, metaTermOf D) ∧ mvcc.svKeyOk D) (Hbeq : γ.cl.bootLen = γ.boot.length)
    (Hpure : uint.nat i < σ.b ∧ uint.nat j = σ.b ∧
      walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧ γ.cl.bootLen ≤ σ.b ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧ storage.snapOpensOk ∧ N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot Ls).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModel (W64 0) γ.boot Ls).mem ∧
      (clusterVerLogOk Ls ∧
        -- (F12, 2026-12-10, #84 7579604207) the rest model's buckets at the log an image of its members
        membership.clusterImageOk (restModel (W64 0) γ.boot Ls).bk (restModel (W64 0) γ.boot Ls).mem) ∧ (uint.nat j = 0 ∨ σ.hs.Term' ≠ W64 0) ∧ D ≠ ∅ ∧
      threadBound GF ≤ backend.rdPoolN ∧ a.dir = srvWalDirOf cfg.DataDir') :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot j Ls Ds ∧ imageStOk (kvModel γk A) (crevOf γk A) ∧ mvcc.svKeyOk Ds⌝ ∗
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
            Kp -∗ openOutM (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 cfg.UnsafeNoFsync' (fun _ => Qs) i0 md0 -∗
            bkRecParts cfg j Ds γo (md0.at i0).tagOf c2 s2 (bmJ j Ds) (QuJ j) (QcJ j) (QrJ j Ds) P W Pk) ∗
        -- the path law at the recovered open
        (∀ (is i1 : Fs.Ino), bootPathLaw cfg (QcJ j) i1 (bmJ j Ds is) Qk) ∗
        srvRestartDirs cfg.DataDir' ∗
        -- (row 6b-2, 2026-12-19) with a capability `C`, as `bootstrapSnapshot`'s restart mode's
        (snapDirPre (config.snapDirOf cfg.DataDir') γd img Rm C ∨
          snapDirReopen (config.snapDirOf cfg.DataDir') γd img Rm C) ∗
        (∃ x : X, □ Ph x cfg.DataDir' ∗
          (∀ j' : w64, ⌜uint.Z i < uint.Z j' ∧ uint.Z σ.base.index' < uint.Z j'⌝ -∗ Tk x j' -∗ Rk -∗ £ 1 -∗
            |NC={⊤}=> ∃ (Dj : backend.Data) (Rj : IProp GF) (c1R : Qp) (s1R : Option Qp) (js : Fs.Ino) (FR : Fs.Ino → IProp GF),
              ⌜fracRest c1R s1R⌝ ∗ storage.snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') j') c1R js FR Rj ∗
              ⌜metaIs Dj (j', metaTermOf Dj) ∧ mvcc.svKeyOk Dj⌝ ∗ (⌜j' = W64 0⌝ ∨ □ srvCIPair γ.cl j' (metaTermOf Dj)) ∗
              (∀ (γo : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (P : BParams) (W Pk : BNames → IProp GF),
                Kp -∗ openOutM (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 cfg.UnsafeNoFsync' (fun _ => Qs) i0 md0 -∗
                bkRecPartsQ cfg j' Dj γo (md0.at i0).tagOf s1R js FR c2 s2 (bmJ j' Dj) (QuJ j') (QcJ j') (QrJ j' Dj) P W Pk))) ∗
        Rk ∗ threadTok ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          (∃ (is i1 : Fs.Ino) (h : WalH GF), bootOkRK cfg γ id N dir σ Hs j Ls Ds M b (some i1)
              (Lk := Lk) (Ir := Ir) (hw := some h) ∗ ⌜h.toWalA = a⌝ ∗ PostH h) ∗
          R' ∗ Qk ∗ memStorCells M ∗ Rk ∗ snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm ∗ snapDirAll γd ∗ C) }} := by
  obtain ⟨Hij, Hjb, Hrf, Hbc, Hbb, Hb0, Hcok, Hfnc, Hwd, Hdb, Hso, Hwb, Hst, Hvot, Hcv, Hit, HDne, Hbnd, Hadir⟩ :=
    Hpure
  have Hjbase : j = σ.base.index' := by
    have : σ.b = uint.nat σ.base.index' := rfl
    simp only [uint.nat] at this Hjb
    word
  subst Hjbase
  have Hlt : uint.Z i < uint.Z σ.base.index' := by
    have : σ.b = uint.nat σ.base.index' := rfl
    simp only [uint.nat] at this Hij
    word
  haveI : ThreadBoundLe GF (2 ^ 29) := ⟨by have := Hbnd; unfold backend.rdPoolN at this; omega⟩
  haveI inj : go.BasicIntoValInj := inferInstance
  iintro #Hpkg #HpairD Himg #Hpair
  icases Himg with ⟨%γk, %A, %u, ⟨%Hk0, %HI, -, %HsvI⟩, -⟩
  wp_start as ⟨#Hzlg, Hfg, Hvoff, #Hro, Hrauth, HMc, Hw, #HSl, Hfh, ⟨%qp, Harea⟩, #Htp, Hsh, HFx, HnewF, #HicL0,
    #HicLJ, #Hstop, HKp, #HrecL, #HpathL, Hdirs, Hsd, ⟨%x, #Hph, Htake⟩, HRk, Htok, HLB, HIr⟩
  ihave %Hlgnn := zapLoggerOk_ne_null cfg.Logger' $$ Hzlg
  icases walAreaHeld_facts a qp $$ Harea with ⟨Harea, %Hfacts⟩
  obtain ⟨Hia, Hca, Hpf⟩ := Hfacts
  have Hadir' : a.dir = cfg.DedicatedWALDir' := by rw [Hadir, Hwd]
  have Hlen : cfg.DataDir'.length < 2 ^ 60 := dataDir_len_of_walDir Hadir a.fits
  have Hwne : cfg.DedicatedWALDir' ≠ [] := by
    rw [Hwd]; unfold srvWalDirOf; simp
  have Hdne : a.dir ≠ [] := by rw [Hadir']; exact Hwne
  ihave #Hlent := hL.hlent $$ HSl
  wp_auto
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_join (iprop(True) : IProp GF) with [] as -
  · ihave #Hhpkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.dustin.go_humanize $$ []
    · iPkgInit
    ihave Hsi : (srvInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, ⟨%rs, #Hrs⟩, -⟩
    wp_apply hC.hUint as %f0 -
    wp_apply hC.hBytes as %hs -
    wp_apply hC.hStr as %f1 -
    wp_apply hC.hInt as %f2 -
    wp_apply hC.hStr as %f3 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hC.hWarn
    · iexact Hzlg
    wp_join_done
    itrivial
  · itrivial
  ihave #Hfpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  ihave #Hmpkg : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hwpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp $$ []
  · iPkgInit
  ihave #Hppkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  iunfold srvRestartDirs at Hdirs
  icases Hdirs with ⟨Hdd, Hmd⟩
  -- (2) `TouchDirAll(cfg.DataDir)`
  wp_apply (bootFs.restartDir_touch hC.hTouch cfg.DataDir' cfg.Logger') $$ [Hdd] as %terr Ht
  · iframe Hdd; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, Hdprobe, Hab1⟩)
  · obtain ⟨ti, rfl⟩ : ∃ ti, terr = GoInterface.ok ti := by
      cases terr with
      | nil => exact absurd rfl Hne
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    rw [show (go!"cannot access data directory: %w" : GoString) =
      go!"cannot access data directory: " ++ go!"%w" from rfl]
    wp_apply (hC.hWrap go!"cannot access data directory: " _ ti (DFrac.own 1) (by decide))
      $$ [$Hasl $Hte] as %e0 -
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact fun h => nomatch h
  subst Heq
  icases bootFs.restartDir_of_probe _ $$ [Hdprobe Hab1] with ⟨-, Hab1⟩
  · iframe Hdprobe Hab1
  wp_auto
  -- (3) `TouchDirAll(cfg.MemberDir())`
  wp_apply (hC.hMemberDir cfg_ptr DFrac.discard cfg.DataDir' Hlen) as #HDD
  · iframe DataDirF
  wp_apply (bootFs.restartDir_touch hC.hTouch (path.joinModel [cfg.DataDir', go!"member"]) cfg.Logger') $$ [Hmd]
    as %terr Ht
  · iframe Hmd; try iframe #
  icases Ht with (⟨%Hne, #Hte⟩ | ⟨%Heq, Hmprobe, -⟩)
  · obtain ⟨ti, rfl⟩ : ∃ ti, terr = GoInterface.ok ti := by
      cases terr with
      | nil => exact absurd rfl Hne
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    rw [show (go!"cannot access member directory: %w" : GoString) =
      go!"cannot access member directory: " ++ go!"%w" from rfl]
    wp_apply (hC.hWrap go!"cannot access member directory: " _ ti (DFrac.own 1) (by decide))
      $$ [$Hasl $Hte] as %e0 -
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact fun h => nomatch h
  subst Heq
  wp_auto
  -- (4) `bootstrapSnapshot(cfg)`, its restart arm
  have hSnapT := hC.hSnap cfg (.restart γd img Rm C) Hlen trivial
  try simp only at hSnapT
  wp_apply hSnapT $$ [Hsd Hab1] as %ss ⟨#Hss, #Hsdo, HCs⟩
  · iframe Hsd Hab1; try iframe #
  -- (5) `rafthttp.NewRoundTripper(cfg.PeerTLSInfo, cfg.PeerDialTimeout())`
  wp_apply (hC.hPDT cfg_ptr cfg.ElectionTicks' cfg.TickMs') as %dt -
  · iframe #
  wp_apply (hC.hNRT _ _ Hcok.2.2.2.2.2.1) as %prt %perr Hprt
  icases Hprt with (%Hne | ⟨%Heq, #HprtOk⟩)
  · obtain ⟨pi, rfl⟩ : ∃ pi, perr = GoInterface.ok pi := by
      cases perr with
      | nil => exact absurd rfl Hne
      | ok pi => exact ⟨pi, rfl⟩
    wp_auto
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  subst Heq
  wp_auto
  -- (6) `wal.Exist(cfg.WALDir())` on the lent files: `true`
  wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD
  · iframe DedicatedWALDirF
  have hExT := wal.Exist.wp_filesLent hC.hEx Nk Wt RowsT RowsP a iw qp o0 Hia hL.hNk hL.hrowAt
  rw [Hadir'] at hExT
  wp_apply hExT $$ [Hw Hfh Harea] as %hb ⟨%Hhb, Hw, Hfh, Harea⟩
  · iframe Hw Hfh Harea; iframe #
  subst Hhb
  wp_auto
  -- (8) `wal.Unsaved(cfg.Logger, cfg.WALDir())` on the lent files: not `true`
  wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD2
  · iframe DedicatedWALDirF
  have hUnT := wal.Unsaved.wp_filesLent hC.hUn Nk Wt RowsT RowsP cfg.Logger' a iw qp o0 hL.hNk hL.hrowAt
  rw [Hadir'] at hUnT
  wp_apply hUnT $$ [Hw Hfh Harea] as %ub %uerr ⟨%Hub, Hw, Hfh, Harea⟩
  · iframe Hw Hfh Harea; iframe #
  subst Hub
  try wp_auto
  wp_join at next with [unsaved uerr]
  · cases uerr with
    | nil =>
      wp_auto
      wp_join_done
    | ok ue =>
      wp_auto
      wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD3
      · iframe DedicatedWALDirF
      wp_apply hC.hStr as %f1 -
      wp_apply hC.hErr as %f2 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      wp_auto
      wp_apply hC.hWarn
      · iexact Hzlg
      wp_join_done
  -- (12) `bootstrapBackend(cfg, true)` in the open mode, the WAL's files form `bootFwL`: the skip arm
  have Hms : metaIs Ds (σ.base.index', metaTermOf Ds) ∧ mvcc.svKeyOk Ds := ⟨imageRestAt_metaIs HI, HsvI⟩
  ihave HFw : bootFwL Wt Sl o0 a id cid σ Hs (openFrameM md0 Qc0) a id cid σ Hs $$ [Hw Hfh]
  · iunfold bootFwL; iframe Hw Hfh HSl; try (ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
  -- (d6 4a′) `specRestartAtM`'s laws at the trivial row `Q := True`
  ihave #HicL0q : iprop(□ ∀ k : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg)) ((md0).at k)
      (if uint.Z (i, metaTermOf D).1 < uint.Z σ.base.index' then (fun _ _ => iprop(True)) else (fun _ _ => iprop(True)))) $$ []
  · rw [ite_self]; iexact HicL0
  ihave #HicLJq : iprop(□ ∀ (j : w64) (Dj : Data) (is k : Fs.Ino), bootIcLaw γ.cl (bootP (storage.openLimit cfg))
      ((bmJ j Dj is).at k) (if j = σ.base.index' then (fun _ _ => iprop(True)) else (fun _ _ => iprop(True)))) $$ []
  · iintro !> %j %Dj %is %k
    have he : (if j = σ.base.index' then (fun _ _ => iprop(True)) else (fun _ _ => iprop(True)) :
        backend.BNames → w64 → IProp GF) = fun _ _ => iprop(True) := ite_self _
    rw [he]
    ihave HJ := HicLJ $$ %j %Dj %is %k
    iexact HJ
  ihave HQt : iprop(∀ γB : backend.BNames, (iprop(True) : IProp GF)) $$ []
  · iintro %_; itrivial
  wp_apply (hBack x cfg N γ.cl a id cid σ Hs qp D (i, metaTermOf D) Ds (σ.base.index', metaTermOf Ds) R' Rk Lk Ir
      (fun _ _ => iprop(True))
      Fx md0 i0 Qu0 Qc0 Qs Kp 1 none (fun i => onFs (bbolt.fileHoldsMDurS i Ds)) c2 s2 bmJ QuJ QcJ QrJ
      Hlen Hcok Hwb Hdb (fun _ => ⟨HDne, Hwd, Hso⟩) rfl hfr bootQMono_true hExFx)
      $$ [Hfg Hvoff HFx HnewF HKp HFw Harea Hsh HRk Htake HLB HIr HQt] as %bkl %berr Hb
  · iframe Hfg Hvoff HFx HnewF HKp HFw Harea HLB HIr HQt; iframe #
    isplitr
    · ipureintro
      exact ⟨Hadir', Hdne, Hia, Hca, Hpf, fun _ => Hso, Hmeta, rfl, fun _ => Hms⟩
    isplitr
    · iintro !> %γo %P0 %W0 %Pk0 %P %W %Pk %js %_ Hkp Ho
      ihave Hb := HrecL $$ Hkp Ho
      ispecialize Hb $$ %js
      iexact Hb
    isplitr
    · icases HpairD with (%H0 | #Hp)
      · ileft; ipureintro; exact H0
      · iright; iexact Hp
    isplitr
    · iintro !> H; iunfold bootFwL at H; iunfold bootFwL; iexact H
    isplitr
    · iintro !> H; iunfold bootFwL at H; iunfold bootFwL; iexact H
    isplitl [Hsh]
    · iintro %_; iapply (snapHeldQ_one _ _ _).2; iexact Hsh
    isplitr
    · imodintro; iintro %_
      icases Hpair with (%H0 | #Hp)
      · ileft; ipureintro; exact H0
      · iright; iexact Hp
    first
      | (isplitr; (· iintro !>; iexact Hph); isplitl [HRk]; (· iexact HRk); iexact Htake)
      | (isplitl [HRk]; (· iexact HRk); iexact Htake)
  icases Hb with (%Hne | Hb | Hto)
  rotate_right
  · -- the files torn: the torn tail on the lent files (`hTT`)
    icases Hto with ⟨%Hto, Harea, Htorn, %bk, %s, Hbk, %Hs1, %co, Hsnap⟩
    obtain ⟨Heq, Hnt⟩ := Hto
    subst Heq
    have hne : snapPairOf (Option.map SnapC.model
        (some (⟨none, some ⟨co, some s.1, some s.2, []⟩, []⟩ : SnapC))) ≠ basePair σ := by
      intro h
      have h1 : s.1 = σ.base.index' := congrArg Prod.fst h
      rw [h1] at Hs1
      simp at Hs1
    obtain ⟨hTF, hTW⟩ := hTT Hnt cfg bkl bk (some ⟨none, some ⟨co, some s.1, some s.2, []⟩, []⟩) a id cid σ Hs qp
      Hcok.2.2.2.2.2.2.1 Hadir' Hdne Hia Hca Hpf hne
    icases hTF $$ Htorn with ⟨Hfw, Htorn⟩
    iunfold bootFwL at Hfw
    icases Hfw with ⟨-, Hw, -, Hfh⟩
    wp_auto
    -- (14) `fileutil.IsDirWriteable(cfg.WALDir())` on the lent files
    wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD4
    · iframe DedicatedWALDirF
    have hWDT := bootstrapWalDirWriteable.wp_filesLent hC.hIDW Nk Wt RowsT RowsP a iw qp o0 hL.hNk hL.hrowAt
    rw [Hadir'] at hWDT
    wp_apply hWDT $$ [Hw Hfh Harea] as %werr ⟨#Hwe, Hw, Hfh, Harea⟩
    · iframe Hw Hfh Harea; iframe #
    cases werr with
    | ok wi =>
      wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      wp_auto
      ihave #Hwe' := fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hwe
      rw [show (go!"cannot write to WAL directory: %w" : GoString) =
        go!"cannot write to WAL directory: " ++ go!"%w" from rfl]
      wp_apply (hC.hWrap go!"cannot write to WAL directory: " _ wi (DFrac.own 1) (by decide))
        $$ [Hasl] as %e0 -
      · iframe Hasl Hwe'
      iapply HΦ
      iframe Htok
      ileft; ipureintro; exact fun h => nomatch h
    | nil =>
    wp_auto
    -- (16) `bootstrapWALFromSnapshot(cfg, backend)`: no return on the torn files
    wp_apply hC.hInfo
    · iexact Hzlg
    ihave Htorn := Htorn $$ [Hw Hfh]
    · iunfold bootFwL; iframe Hw Hfh HSl; try (ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    wp_apply hTW $$ [Hbk Hsnap Htorn Harea] as %bw %e Hf
    · simp only [snapOptCC]
      iframe Hbk Hsnap Htorn Harea; iframe #
    iexfalso; iexact Hf
  · obtain ⟨bi, rfl⟩ : ∃ bi, berr = GoInterface.ok bi := by
      cases berr with
      | nil => exact absurd rfl Hne
      | ok bi => exact ⟨bi, rfl⟩
    wp_auto
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  icases Hb with ⟨%Heq, Harea, HFw, HRk, %bk, %γA, %cil, %d, %Dn, Hbk, %Hbk0, ⟨%co, Hsnap⟩, Hwbt, Hbr⟩
  subst Heq
  icases Hbr with (⟨%Hskip, -⟩ | ⟨%Hrec, HR', -, %is, %i1, Hrows, Hnew⟩)
  · exfalso; obtain ⟨h, -, -⟩ := Hskip; (try simp only at h); word
  obtain ⟨-, hDn, Hm0eq⟩ := Hrec
  have ht := hbmJ σ.base.index' Ds is i1
  subst Dn
  obtain ⟨HbeEx, HbD⟩ := Hbk0
  have HbeT : bk.beExist' = true := by
    cases h : bk.beExist'
    · exact absurd (HbeEx h) HDne
    · rfl
  ihave Hnew : bootBackendNewM γ.cl N γA d Ds (some i1) Ir $$ [Hnew]
  · rw [← ht]; iexact Hnew
  -- the record's path row from the kept open's output (`bootPathLaw`), with the open's tag
  iunfold bootBackendRowsRX at Hrows
  iNamed Hrows
  ihave HpathL1 := HpathL $$ %is %i1
  iunfold bootPathLaw at HpathL1
  ihave Hpp := HpathL1 $$ %d.γB %d.P %(fun _ => mvcc.api.mvccW d.gx)
    %(fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) [Hpath]
  · iexact Hpath
  imod Hpp with ⟨Hpath, HQk⟩
  ihave Hpath : bootPathRow cfg d.γB.db (some i1) $$ [Hpath]
  · rw [← ht]; iexact Hpath
  ihave Hrows : bootBackendRowsRX cfg bk γA cil d γ.cl (bootPathRow cfg d.γB.db (some i1)) Lk
    $$ [Hthr Happ Hown Hrt HmetaB Hlate Hpath]
  · iunfold bootBackendRowsRX
    iframe Hthr Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hcons Hbh HbootM HbootRT0 HmetaSnap HhkAt Hbfile
    ipureintro; exact ⟨Hci, HγB, Hbe⟩
  iunfold bootFwL at HFw
  icases HFw with ⟨-, Hw, -, Hfh⟩
  wp_auto
  -- (14) `fileutil.IsDirWriteable(cfg.WALDir())` on the lent files
  wp_apply (hC.hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as #HWD4
  · iframe DedicatedWALDirF
  have hWDT := bootstrapWalDirWriteable.wp_filesLent hC.hIDW Nk Wt RowsT RowsP a iw qp o0 hL.hNk hL.hrowAt
  rw [Hadir'] at hWDT
  wp_apply hWDT $$ [Hw Hfh Harea] as %werr ⟨#Hwe, Hw, Hfh, Harea⟩
  · iframe Hw Hfh Harea; iframe #
  cases werr with
  | ok wi =>
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_auto
    ihave #Hwe' := fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hwe
    rw [show (go!"cannot write to WAL directory: %w" : GoString) =
      go!"cannot write to WAL directory: " ++ go!"%w" from rfl]
    wp_apply (hC.hWrap go!"cannot write to WAL directory: " _ wi (DFrac.own 1) (by decide))
      $$ [$Hasl $Hwe'] as %e0 -
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact fun h => nomatch h
  | nil =>
  wp_auto
  -- (16) `bootstrapWALFromSnapshot(cfg, backend)` over the lens
  wp_apply hC.hInfo
  · iexact Hzlg
  have Hle : uint.nat γA.m0.1 ≤ uint.nat σ.hs.Commit' := by
    rw [Hm0eq]; exact Hrf.2.2.1
  icases walAreaHeld_parts a qp $$ Harea with ⟨Hapart, #Hreb⟩
  ihave Harea := Hreb $$ Hapart
  wp_apply (bootRestartG.walFromSnap_wp hC Nk Wt RowsT RowsP Sl a id cid iw σ Hs o0 o1 PostW hL cfg bkl bk co qp
      γA cil d γ.cl N Ds (some i1) (bootPathRow cfg d.γB.db (some i1)) Hfnc Hcok.2.2.2.2.2.2.1 Hadir' Hdne Hle Lk Ir)
    $$ [Hbk Hsnap Hw Hfh Harea Hrows Hnew]
    as %bwl %w %hp %esl %mp ⟨Hbw, Hbk, Hsnap, Hrows, Hnew, Hapart, Hmp, Hhs, %σr, %esL, -, #Hesl, Hents,
      %Hσr, %Hrd, HPW⟩
  · iframe Hbk Hsnap Hw Hfh Harea Hrows Hnew; iframe #
  icases bootBackendRowsRAtX_pure cfg bk γA cil d γ.cl σ.hs.Term' _ Lk $$ Hrows with ⟨Hrows, %Hbe⟩
  obtain ⟨Hbe1, HbeM, HbeR, HbeC⟩ := Hbe
  icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
  try wp_auto
  -- (18) `bootstrapCluster(cfg, bwal, prt)`
  wp_apply hC.hInfo
  · iexact Hzlg
  have hClusT := hC.hClus cfg bwl U bootRestartG.anyNet prt (DFrac.own 1)
    (bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp) (DFrac.own 1) (snapshotMetadata.mk id cid)
    (fun h => absurd h Hbwnn) (fun _ => rfl)
  simp only [Hbwnn, ↓reduceIte] at hClusT
  wp_apply hClusT $$ [Hmprobe Hbw Hmp] as %c %cerr ⟨Hbw, Hmp, Hc⟩
  · iframe Hmprobe Hbw Hmp; try iframe #
    ipureintro; exact ⟨Hlen, Hwne⟩
  icases Hc with (%Hne | ⟨%Heq, -, %bc, Hc, %Hbc, Hcb⟩)
  · obtain ⟨ci, rfl⟩ : ∃ ci, cerr = GoInterface.ok ci := by
      cases cerr with
      | nil => exact absurd rfl Hne
      | ok ci => exact ⟨ci, rfl⟩
    wp_auto
    iunfold bootBackendNewM at Hnew
    icases Hnew with ⟨Hnew, -⟩
    iunfold backend.newPostKM at Hnew
    icases Hnew with ⟨#HBS, #HSC, Hleft, -⟩
    ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ $$ HBS
    iunfold bootLeft at Hleft
    icases Hleft with ⟨-, Hopen⟩
    ipersist Hbk
    wp_apply (hC.hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB))) (fun _ => iprop(True))
      d.be (some i1)) $$ [Hopen]
    · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe1
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  subst Heq
  obtain ⟨Hbcid, Hbcrm⟩ := Hbc
  wp_auto
  -- (19) `bootstrapStorage(cfg, backend, bwal, cluster)`
  wp_apply hC.hInfo
  · iexact Hzlg
  have hStorT := bootstrapStorage.spec_restart hC.hStor a cfg bkl bwl c bc (DFrac.own 1) (DFrac.own 1) cid Hbwnn
  wp_apply hStorT as %sl Hs
  · iframe #
  -- (20) `cluster.Finalize(cfg, s)`, its restart arm, at the open's tag
  -- (F12, 2026-12-10, #84 7579604207) the image's tracked membership buckets are the rest model's, which are an image
  -- of its members (the contract's premise, beside the cluster version's)
  have Himgok : membership.clusterImageOk (schema.withMemBkts (backend.rbData d.P Ds))
      (restModel (W64 0) γ.boot Ls).mem := by
    have h := image_clusterImageOk d.P HI (schema.kb_RB d _ (by decide)) (schema.kb_RB d _ (by decide))
      (schema.kb_RB d _ (by decide)) (by rw [Hk0]; exact Hcv.2)
    rw [Hk0] at h; exact h
  iunfold bootBackendNewM at Hnew
  icases Hnew with ⟨Hnew, Hck⟩
  have hFinT := hC.hFin cfg U c sl bc (bootstrappedStorage.mk bkl bwl) bk
      (bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp) d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) N Ds (DFrac.own 1) (DFrac.own 1) (DFrac.own 1)
      (DFrac.own 1) id cid (restModel (W64 0) γ.boot Ls).mem (membership.memUrls (restModel (W64 0) γ.boot Ls).mem) (some i1) (fun h => nomatch h)
      (fun _ => ⟨HbeT, Himgok, membership.memUrlsOk_self _, membership.memUrls_ne_none _ _ (restModel_local_size ps γ.boot Ls id Hst Hlog Hidps).1,
        (restModel_local_size ps γ.boot Ls id Hst Hlog Hidps).2, Hvot⟩)
      Hbe1 HbeM HbeR HbeC
  simp only [↓reduceIte] at hFinT
  wp_apply hFinT $$ [Hc Hs Hbk Hbw Hnew Hwbt Hcb] as %ferr ⟨Hc, Hs, Hbk, Hbw, Hnew, #HnNC, Hfin⟩
  · iframe Hc Hs Hbk Hbw Hnew Hwbt Hcb; try iframe #
  rw [imageRestAt_withMemBkts HI] at *
  icases Hfin with (%Hne | ⟨%Heq, Hdone⟩)
  · obtain ⟨fi, rfl⟩ : ∃ fi, ferr = GoInterface.ok fi := by
      cases ferr with
      | nil => exact absurd rfl Hne
      | ok fi => exact ⟨fi, rfl⟩
    wp_auto
    iunfold bootNewPostIn at Hnew
    icases Hnew with ⟨#HBS, #HSC, Hleft, -⟩
    ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ $$ HBS
    iunfold bootLeft at Hleft
    icases Hleft with ⟨-, Hopen⟩
    ipersist Hbk
    wp_apply (hC.hClose bkl bk d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB))) (fun _ => iprop(True))
      d.be (some i1)) $$ [Hopen]
    · iframe Hopen; iframe Hbk HB HSC; ipureintro; exact Hbe1
    iapply HΦ; iframe Htok; ileft; ipureintro; exact Hne
  subst Heq
  -- (2026-12-22) the version field's tie at the rest model's buckets, as the image's
  ihave Hdone := bootClusterDoneR_bk (bk' := (restModelAt (W64 0) γ.boot (min (uint.nat σ.base.index') γ.boot.length) Ls).bk) (fun hv => by
    have h := image_clusterVerIn d.P HI (schema.kb_RB d _ (by decide)) (min (uint.nat σ.base.index') γ.boot.length) hv
    rw [Hk0] at h; exact h) $$ Hdone
  try wp_auto
  -- (22-25) the snapshot's conf state from the backend's members
  icases snapCC_meta_open bk.snapshot' _ $$ Hsnap with ⟨%pm, %Hsnn, Hsmeta, Hsm, Hsclose⟩
  rw [show decide (bk.snapshot' = null) = false from decide_eq_false Hsnn]
  try wp_auto
  rw [Hbe1]
  wp_apply (bootRestartG.confState_wp hC.hBCS Hbnd cfg.Logger' d (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) N Ds (some i1)
      (membersDecode_rbData_of_image d HI) HbeM HbeR)
    $$ [Htok Hnew] as %csv ⟨Htok, Hnew, %keys, ⟨%Hkeys, %Hknd, %Hcsv⟩, Hvs, Hls⟩
  · iframe Htok Hnew; try iframe #
    ipureintro; exact Hlgnn
  icases smCC_setCS pm _ $$ Hsm with ⟨%pc, %Hpmnn, Hpc, Hset⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hs with ⟨Hs, %Hslnn⟩
  iStructNamedSuffix Hbw "W"
  iStructNamedSuffix Hs "S"
  wp_auto
  ihave Hcs0 := csOwn_of_struct cs_ptr csv.Voters' csv.Learners' _ _ ⊤ $$ [cs Hvs Hls]
  · isplitl [cs]
    · rw [← Hcsv]; iexact cs
    iframe Hvs Hls
  imod Hcs0
  icases csOptCC_of_ownCSM cs_ptr _ $$ Hcs0 with ⟨%cc, Hcc, %Hccm⟩
  ihave Hsm := Hset $$ %cs_ptr %(some cc) Hpc Hcc
  wp_apply (hC.hGI pm (DFrac.own 1) (some (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []))) $$ [Hsm] as Hsm
  · iframe #; simp only [smOptCC]; iexact Hsm
  wp_apply hC.hUint64 as %f0 -
  wp_apply (hC.hGT pm (DFrac.own 1) (some (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []))) $$ [Hsm] as Hsm
  · iframe #; iexact Hsm
  wp_apply hC.hUint64 as %f1 -
  ihave Hsm : smPtsCC pm (DFrac.own 1) (SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []) $$ [Hsm]
  · simp only [smOptCC]; iexact Hsm
  iunfold smPtsCC at Hsm
  icases Hsm with ⟨%pc', %pi, %pt, %-, Hpc, Hcc, Hpi, Hoi, Hpt, Hot, Hpb⟩
  wp_auto
  wp_apply (hC.hCSS pc' (DFrac.own 1) (some cc)) $$ [Hcc] as %str Hcc
  · iframe #; iexact Hcc
  wp_apply hC.hStr as %f2 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply hC.hInfo
  · iexact Hzlg
  ihave Hsm : smPtsCC pm (DFrac.own 1) ⟨some cc, some σ.base.index', some σ.base.term', []⟩
    $$ [Hpc Hcc Hpi Hoi Hpt Hot Hpb]
  · iunfold smPtsCC
    iexists pc', pi, pt
    isplitr
    · ipureintro; exact Hpmnn
    iframe
  ihave Hsnap := Hsclose $$ %(SnapMetaC.mk (some cc) (some σ.base.index') (some σ.base.term') []) Hsmeta Hsm
  ihave Hsa := snapArg_of_cc bk.snapshot' cc σ Hccm.2 $$ Hsnap
  ihave Hbw : (bwl ↦ bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp : IProp GF)
    $$ [lgW haveWALW wW stW entsW meta'W snapshotW]
  · iapply typedPointsto_combine _ _ _ Hbwnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hs : (sl ↦ bootstrappedStorage.mk bkl bwl : IProp GF) $$ [backendS walS]
  · iapply typedPointsto_combine _ _ _ Hslnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  try wp_auto
  -- (26) `bootstrapRaft(cfg, cluster, s.wal)`
  wp_apply hC.hInfo
  · iexact Hzlg
  obtain ⟨dw, ⟨hfc, -, -⟩, hrd⟩ := Hrd
  ihave Hez := entsPtsZ_of_walEntsIn esl esL dw.H dw.cut (basePair σ) σr σ hfc.2.2.2.2.2.2.2.1 hrd Hσr.2 $$ [Hesl Hents]
  · iframe Hents; iexact Hesl
  have hRaftT := hC.hRaft cfg U c bwl bc (bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp)
    (DFrac.own 1) (DFrac.own 1) (DFrac.own 1) (snapshotMetadata.mk id cid) σ cc.model (DFrac.own 1)
    DFrac.discard (by intro h; cases h)
  simp only [↓reduceIte] at hRaftT
  iapply wp_fupd
  wp_apply hRaftT $$ [Hbw Hmp Hsa Hhs Hez] as %rl ⟨Hbw, %bv, Hr, Hraft, Hmp, -, -⟩
  · iframe Hbw Hmp Hsa Hhs Hez; try iframe #
    isplitr
    · ipureintro
      refine ⟨Hcok.2.2.2.2.1, fun h => Hps0 (h ▸ Hidps), ?_, ?_⟩
      · rw [Hid]; exact HidOk.1
      · rw [Hid]; exact HidOk.2
    ipureintro
    refine ⟨Hrf.1, by have := Hrf.2.1; omega, Hb0⟩
  have hpe : ps = bootGo.ps U cfg.InitialClusterToken' := Hvs.symm.trans Hvsb
  have hsort : membership.idsSorted (restModel (W64 0) γ.boot Ls).mem ps :=
    restMem_idsSorted γ.boot Ls ps Hst Hlog Hpsnd (by
      rw [hpe]; exact bootGo.ps_lt U _ (by rw [← hpe]; exact Hpsnd))
  have hcs : v3ConfStateIs Ds cc.model := by
    rw [Hccm.1]
    exact v3ConfStateIs_of_keys Ds (backend.rbData d.P Ds) (membersDecode_rbData_of_image d HI)
      (rbData_members d Ds) keys Hkeys Hknd
  icases bootRaftBuiltR_fresh M _ _ _ _ _ $$ HMc Hraft with ⟨%hM, HMc, Hraft⟩
  -- the open WAL from the handle step's result, the area's share rebuilt at it
  ihave HPW := hPostW w $$ HPW
  iunfold bootWalPostG at HPW
  icases HPW with ⟨%h, %hha, HrOk, HPH⟩
  ihave Harea : walAreaHeld h.toWalA qp $$ [Hapart]
  · rw [hha]; iapply Hreb $$ Hapart
  -- (F12 (A3), 2026-12-10) past the boot log (G12b), the applied prefix is the whole boot log
  have Hbfull : γ.boot.length ≤ uint.nat σ.base.index' := by
    have := Hbb; unfold StorContents.b at this; omega
  have Hmfull := restModelAt_min_full (W64 0) γ.boot (uint.nat σ.base.index') Ls Hbfull
  have Hpfull := take_min_full ps (uint.nat σ.base.index') γ.boot.length Hlog.1.symm Hbfull
  have hsort' : membership.idsSorted (restModelAt (W64 0) γ.boot (min (uint.nat σ.base.index') γ.boot.length) Ls).mem (ps.take (min (uint.nat σ.base.index') γ.boot.length)) := by
    rw [Hmfull, Hpfull]; exact hsort
  have hdir' : ∀ f ∈ ps.take (min (uint.nat σ.base.index') γ.boot.length),
      ((restModelAt (W64 0) γ.boot (min (uint.nat σ.base.index') γ.boot.length) Ls).mem.lookup f).map apply.MemberM.peerURLs = some (dir f) := by
    rw [Hmfull, Hpfull]; exact restMem_dir γ.boot Ls ps dir Hst Hdir
  ihave Hdone : bootClusterDoneR (GF := GF) bc.cl' d.be cid (restModelAt (W64 0) γ.boot (min (uint.nat σ.base.index') γ.boot.length) Ls).mem
      (membership.memUrls (restModelAt (W64 0) γ.boot (min (uint.nat σ.base.index') γ.boot.length) Ls).mem)
      (restModelAt (W64 0) γ.boot (min (uint.nat σ.base.index') γ.boot.length) Ls).bk $$ [Hdone]
  · rw [Hmfull]; iexact Hdone
  ihave Hok := bootRestartG.okRK hC.hRows cfg γ id N dir σ Hs σ.base.index' Ls Ds M _ _ (bootstrappedStorage.mk bkl bwl) bk
    (bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp) bc bv γA cil d cid cc.model ps h i1
    hM ⟨Hpsne, Hpsnd, Hps0, Hidps, Hvs, Hlog⟩ hsort' hdir'
    (memUrls_dir_of_sorted _ _ dir hsort' hdir') (by rw [Hmfull]; funext k; exact Hst k) Hbcid Hbcrm
    hcs HbD (by rw [Hm0eq]) Lk Ir (rd := false) $$ [«$r0» Hs Hbk Hbw Hc Hr HrOk Harea Hraft Hrauth Hdone Hrows Hnew Hck]
  · iframe «$r0» Hs Hbk Hbw Hc Hr HrOk Hraft Hrauth Hdone Hrows Hnew Hck; iframe Hss
    isplitr
    · iexact HprtOk
    isplitl [Harea]
    · iexists qp; iexact Harea
    ipureintro; exact Hlen
  imod Hok
  imodintro
  iapply HΦ
  iframe Htok
  iright
  isplitr
  · ipureintro; rfl
  iframe HR' HQk HMc HRk Hsdo HCs
  iexists is, i1, h
  iframe Hok HPH
  ipureintro; exact hha

end spec

end EtcdGrove
end Perennial
