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

end spec

end EtcdGrove
end Perennial
