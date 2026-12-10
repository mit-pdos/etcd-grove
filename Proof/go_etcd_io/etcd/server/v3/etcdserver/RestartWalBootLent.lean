/-
**The lent `openWALFromSnapshot`/`bootstrapWALFromSnapshot`** (B4-R R18, 2026-12-06; `notes/etcd-crash-b4r-r4.md`,
"R18"; ledger 2026-12-06 "new lent forms `openWALFromSnapshot.wp_filesLent`, …"). Defs tier (the callee specs and
`bootstrap.walHandleStepK.law` hypotheses); not linked yet.

So far: the handle step on the lent rows (`walHandleStepLent`, `.files true → .handle`): open `srvFilesLent` at
`⟨.files true, b⟩`, the lens `srvWalRow_filesHandle`, the law, `srvHdl_shoot`, close at `⟨.handle, b⟩` (the persistent
rows read no WAL phase). The two lent forms (R18's statements, R19): `openWALFromSnapshot.wp_filesLent` (the plain
loop with the files lent at `⟨.files false, b⟩`, the lent `Open`/`ReadAll`/`Repair`/`RecordSnapshotDrop`, then the
handle step at the next program step, `wp_notCrashed_acc`; the bounds at `|walRestartHist B.Hs|` by
`walRestartHist_length_some`/`walRestartHist_none`) and `bootstrapWALFromSnapshot.wp_filesLent` (the plain proof over
it; its `openWALFromSnapshot` callee hypotheses and the law in place of `hOpen`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CatchUpGraceful
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CrashCoreLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalOpenLent
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalDropLent
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.openWALFromSnapshot
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__WALDir
public import Spec.go_uber_org.zap.Logger__Fatal
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Error
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndexCC
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetTermCC
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__Close
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CloseFailedRepair
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.unmarshalWALMetadata
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapWALFromSnapshot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.OpenWalRead
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.Srv
public import Proof.go_etcd_io.raft.v3.PbContent
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__GetCommit
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__GetTerm
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String_ptr
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Uint64

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- The WAL phase moves from the dropped files to the handle, the backend phase kept. -/
theorem rowPh_filesTrue_handle (b : BkPh) : (⟨.files true, b⟩ : RowPh) ≤ ⟨.handle, b⟩ :=
  ⟨by show (WalPh.files true).rank ≤ WalPh.handle.rank; simp [WalPh.rank], Std.IsPreorder.le_refl b⟩

/-- The restart's rows' persistent part does not read the WAL phase. -/
theorem srvRowsP_handle (dd : GoString) (B : SrvRowsB GF) (KP : IProp GF)
    (KB : GName → backend.Data → backend.Data → IProp GF) (b : BkPh) :
    iprop(▷ □ srvRowsP dd B KP KB ⟨.files true, b⟩) ⊢ iprop(▷ □ srvRowsP dd B KP KB ⟨.handle, b⟩) := by
  show iprop(▷ □ (srvWalRowP dd B ∗ srvBkRowP B KP KB b)) ⊢ iprop(▷ □ (srvWalRowP dd B ∗ srvBkRowP B KP KB b))
  iintro H
  iexact H

/-- **The handle step on the lent rows** (`.files true → .handle`, R13's (H2) applied): code holding the witness at
`⟨.files true, b⟩`, the generation's `notCrashed` and the open WAL `RecordSnapshotDrop` left (its handle parts, the synced
and length bounds at the dropped history's length, the area's pieces) takes the rows, reads the kept files and the
pending handle name (`srvWalRow_filesHandle`), makes the handle (`bootstrap.walHandleStepK.law`), shoots the name
(`srvHdl_shoot`) and puts the rows back at `⟨.handle, b⟩`: the witness there, the shot handle `h` with the tie, and
`wal.restartOkL` at it; the area's pieces back, the half call permission with them (#50 7460914758). -/
theorem walHandleStepLent (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG))
    [inj : go.BasicIntoValInj] (Nk : Namespace) (Wt : RowPh → IProp GF) (id : w64) (B : SrvRowsB GF)
    (KT KP : IProp GF) (KB : GName → backend.Data → backend.Data → IProp GF) (dd : GoString) (b : BkPh)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (w : Loc) (qp : Qp) (E : CoPset)
    (hE : (↑Nk : CoPset) ⊆ E) (hdir : B.a.dir = cfg.DedicatedWALDir') (hrf : walReadFacts B.σ) :
    srvFilesLent Nk Wt (srvRowsT id B KT KB) (srvRowsP dd B KP KB) ∗ Wt ⟨.files true, b⟩ ∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      (letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
       iprop(WalFs.walOpenWFI walSrvP walSrvMr w B.a.dir B.iw ∗ WalFs.walPurgeW w B.a.dir ∗
         WalFs.walSyncedLb B.a.dir B.iw (walRestartHist B.Hs).length ∗
         WalFs.walLenLb w B.a.dir B.iw (walRestartHist B.Hs).length ∗
         WalFs.walAreaOk walCodec walSrvMr B.a.R B.a.jr B.a.r ∗ Fs.osCallPerm (Fs.callKey B.a.R B.a.r) (1 : Qp).half ∗
         Fs.osPathS B.a.R B.a.r (DFrac.own qp) B.a.jr ∗ WalFs.walAreaRes B.a.jr)) ⊢
    |={E}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Wt ⟨.handle, b⟩ ∗
      (∃ h : WalH GF, srvHdlShot B.γhw h ∗ ⌜h.toWalA = B.a ∧ h.γ.inc = B.iw ∧ h.md = walMetaEnc id B.cid⌝ ∗
        wal.restartOkL cfg id B.cid w h B.σ B.Hs) ∗
      (letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
       iprop(Fs.osCallPerm (Fs.callKey B.a.R B.a.r) (1 : Qp).half ∗ Fs.osPathS B.a.R B.a.r (DFrac.own qp) B.a.jr ∗
         WalFs.walAreaRes B.a.jr)) := by
  letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
  iintro ⟨#Hlent, Hw, Hnc, Hwfi, Hpw, #Hsy, Hlen, #Hao, Hcp, Hpath, Hres⟩
  iunfold srvFilesLent at Hlent
  imod Hlent $$ %E %(⟨.files true, b⟩ : RowPh) %hE Hw Hnc with ⟨Hnc, HT, HP, Hcl⟩
  iunfold srvRowsT at HT
  icases HT with ⟨HWr, HB⟩
  ihave ⟨Hk, Hpend, Hback⟩ := srvWalRow_filesHandle id B $$ HWr
  imod hStep cfg B.a id B.cid B.iw w B.σ B.Hs qp (E \ ↑Nk) hdir hrf $$ [Hk Hwfi Hpw Hlen Hcp Hpath Hres]
    with ⟨%h, Hh, %hh, Hok, Hcp, Hpath, Hres⟩
  · iframe Hk Hwfi Hpw Hlen Hcp Hpath Hres Hsy Hao
  imod srvHdl_shoot B.γhw h $$ Hpend with #Hsh
  ihave HWr := Hback $$ %h Hsh Hh Hsy %hh
  ihave HP := srvRowsP_handle dd B KP KB b $$ HP
  imod Hcl $$ %(⟨.handle, b⟩ : RowPh) %(rowPh_filesTrue_handle b) [HWr HB] HP with Hw
  · iunfold srvRowsT
    isplitl [HWr]
    · iexact HWr
    · iexact HB
  imodintro
  iframe Hnc Hw Hcp Hpath Hres
  iexists h
  iframe Hsh Hok
  ipureintro; exact hh

/-- **The restart's history's length** after the pending drop: one more record when a drop is pending. -/
theorem walRestartHist_length_some {Hs : WalHist} {x : HardStateM} (h : walPendDrop Hs = some x) :
    (walRestartHist Hs).length = Hs.length + 1 := by
  unfold walPendDrop at h; unfold walRestartHist; split <;> simp_all

/-- **No drop pending: the restart's history is the files' own.** -/
theorem walRestartHist_none {Hs : WalHist} (h : walPendDrop Hs = none) : walRestartHist Hs = Hs := by
  unfold walPendDrop at h; unfold walRestartHist; split <;> simp_all

/-- The kept files' lens at `⟨.files false, b⟩`, its fact at the files' history (`srvRowsT_unl`, `dr := false`). -/
theorem srvRowsT_unl0 (id : w64) (B : SrvRowsB GF) (KT : IProp GF)
    (KB : GName → backend.Data → backend.Data → IProp GF) (b : BkPh) :
    walRowUnl (srvRowsT id B KT KB) B.a B.iw
      (fun d => walFilesFactsC id B.cid B.σ B.Hs d ∧ d.cut = 0 ∧ d.pur = 0) ⟨.files false, b⟩ :=
  srvRowsT_unl id B KT KB false b

/-- The WAL phase moves from the kept files to the dropped ones, the backend phase kept. -/
theorem rowPh_filesFalse_true (b : BkPh) : (⟨.files false, b⟩ : RowPh) ≤ ⟨.files true, b⟩ :=
  ⟨by show (WalPh.files false).rank ≤ (WalPh.files true).rank; simp [WalPh.rank], Std.IsPreorder.le_refl b⟩

end spec

section lent
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable [walpb_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [raftpb_sem : go_etcd_io.raft.v3.raftpb.Assumptions]
include walpb_sem raftpb_sem

/-- **`openWALFromSnapshot(cfg, snapshot)` on the lent rows** (R18): `openWALFromSnapshot.spec` at the rows' area,
cluster, read and history (`B.a`, `B.cid`, `B.σ`, `B.Hs`), with `walReadFacts B.σ`; the files (`walFilesSnapT`) as
the code-held part (`walFilesH`), the newest-or-torn fact (persistent), the witness at `⟨.files false, b⟩` and the lent
rows. Its WAL calls are the lent forms (`Open`, `ReadAll`, `Repair` at the rows' kept files; `RecordSnapshotDrop` to
`⟨.files true, b⟩`), then the handle step (`walHandleStepLent`, the law `hStep`). If it returns: the plain post with
`walReopened` replaced by the read's fact (`walReadAllOk` at a state of the kept files), the witness at
`⟨.handle, b⟩`, and the shot handle `h` with its tie and `wal.restartOkL`. -/
theorem openWALFromSnapshot.wp_filesLent
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hGT : raftpb.SnapshotMetadata.GetTerm.specCC (GF := GF) (hG := hG))
    (hOpen : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj], go_etcd_io.etcd.server.v3.storage.wal.Open.spec (GF := GF) walSrvMr)
    (hReadAll : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.ReadAll.spec (GF := GF) walSrvP walSrvMr)
    (hClose : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj] (Sio : Fs.IoSet) [Fs.FsStepSat (Fs.NoIoErr Sio)],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.Close.spec (GF := GF) (Sio := Sio) walSrvP walSrvMr)
    (hRepair : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj], wal.Repair.spec (GF := GF) walSrvMr)
    (hRepairH : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj], wal.Repair.specHeld (GF := GF))
    (hDrop : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.RecordSnapshotDrop.spec (GF := GF) walSrvP walSrvMr)
    (hUnm : unmarshalWALMetadata.spec (GF := GF) (hG := hG))
    (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG))
    [inj : go.BasicIntoValInj] (Nk : Namespace) (Wt : RowPh → IProp GF) (id : w64) (B : SrvRowsB GF)
    (KT KP : IProp GF) (KB : GName → backend.Data → backend.Data → IProp GF) (dd : GoString) (b : BkPh)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (sp : Loc) (dq : DFrac) (so : Option SnapC) (qp : Qp)
    (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask)
    (hnf : cfg.UnsafeNoFsync' = false) (hdir : B.a.dir = cfg.DedicatedWALDir') (hdne : B.a.dir ≠ [])
    (hia : WalFs.InArea B.a.r B.a.dir go!"wal") (hca : cleanAbsPath B.a.r) (hpf : Fs.PathFits B.a.dir)
    (hrf : walReadFacts B.σ) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        snapOptCC sp dq so ∗ walFilesH B.a ∗
        (letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
         iprop(□ (⌜∀ d : WalDur, (walFilesFactsC id B.cid B.σ B.Hs d ∧ d.cut = 0 ∧ d.pur = 0) →
            some (snapPairOf (so.map SnapC.model)) = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨
          WalFs.walTornI B.a.dir B.iw))) ∗
        Wt ⟨.files false, b⟩ ∗ srvFilesLent Nk Wt (srvRowsT id B KT KB) (srvRowsP dd B KP KB) ∗ walAreaHeld B.a qp }}
      (App (App (Val (@! openWALFromSnapshot)) (Val #cfg)) (Val #sp))
    {{ (w hp : Loc) (esl : GoSlice) (sp' mp : Loc),
        RET (PairV (PairV (PairV (PairV #w #hp) #esl) #sp') #mp);
        ⌜sp' = sp⌝ ∗ snapOptCC sp dq so ∗
        (letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
         iprop(Fs.osCallPerm (Fs.callKey B.a.R B.a.r) (1 : Qp).half ∗ Fs.osPathS B.a.R B.a.r (DFrac.own qp) B.a.jr ∗
         WalFs.walAreaRes B.a.jr)) ∗
        mp ↦ snapshotMetadata.mk id B.cid ∗
        ∃ (σr : StorContents) (esL : List Loc), walSrvP.hsIn hp σr.hs ∗ esl ↦*□ esL ∗
          WalFs.walEntsIn walSrvP esL σr.ents ∗
          ⌜∃ d : WalDur, (walFilesFactsC id B.cid B.σ B.Hs d ∧ d.cut = 0 ∧ d.pur = 0) ∧
            WalEnc.walReadAllOk (d.H.map WalOpG.toM) d.cut (snapPairOf (so.map SnapC.model)) σr⌝ ∗
          Wt ⟨.handle, b⟩ ∗
          ∃ h : WalH GF, srvHdlShot B.γhw h ∗ ⌜h.toWalA = B.a ∧ h.γ.inc = B.iw ∧ h.md = walMetaEnc id B.cid⌝ ∗
            wal.restartOkL cfg id B.cid w h B.σ B.Hs }} := by
  letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
  haveI := B.a.sat
  have hrow := srvRowsT_unl0 id B KT KB b
  wp_start as ⟨#Hzap, Hsnap, Hfh, #Hor, Hw, #Hlent, Harea⟩
  iunfold walFilesH at Hfh
  icases Hfh with ⟨Htok, Hcp1⟩
  iunfold walAreaHeld at Harea
  icases Harea with ⟨#Harea, Hpath, Hres, Hcp2, %har⟩
  icases Fs.osPathS_callKey B.a.R B.a.r _ B.a.jr $$ Hpath with ⟨Hpath, %hkc⟩
  have hkw : Fs.callKey B.a.R B.a.dir = Fs.callKey B.a.R B.a.r := by
    obtain ⟨-, hd⟩ := hia
    have := hkc go!"wal"
    unfold Fs.child at this
    rw [hd]; simpa [slashB, List.append_assoc] using this
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw $$ Hcp1
  ihave Hcp := WalFs.osCallPerm_halfJoin _ 1 $$ Hcp1 Hcp2
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hwpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  wp_auto
  ihave ⟨walsnap, %Hwsn⟩ := typedPointsto_not_null_dup _ _ _ $$ walsnap
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  -- `walsnap`: the snapshot argument's index and term, or nothing
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(|={⊤}=> ⌜v = executeVal⌝ ∗ snapshot_ptr ↦ sp ∗ snapOptCC sp dq so ∗
      walSnapIdTerm (GF := GF) walsnap_ptr (snapPairOf (so.map SnapC.model))))) $$ [snapshot Hsnap walsnap]
  · rcases so with _ | sn
    · -- `snapshot == nil`: `walsnap` stays zero
      iunfold snapOptCC at Hsnap
      icases Hsnap with %Hspn
      subst Hspn
      wp_auto
      iStructNamed walsnap
      imod walSnapIdTerm_litF walsnap_ptr _ _ _ _ _ _ none none Hwsn rfl rfl $$ state Index Term ConfState
        unknownFields sizeCache [] [] with #Hws
      · iunfold recCell; ipureintro; rfl
      · iunfold recCell; ipureintro; rfl
      imodintro
      isplitr
      · ipureintro; trivial
      iframe snapshot
      isplitl []
      · iunfold snapOptCC; ipureintro; rfl
      rw [show snapPairOf ((none : Option SnapC).map SnapC.model) =
        ((none : Option w64).getD (W64 0), (none : Option w64).getD (W64 0)) from rfl]
      iexact Hws
    -- `snapshot != nil`: its metadata's index and term
    iunfold snapOptCC at Hsnap
    iunfold ownSnapCC at Hsnap
    icases Hsnap with ⟨%ds, %pm, %Hnn, HD, Hd, HM, Hm, #Hpb⟩
    rw [decide_eq_false Hnn]
    wp_auto
    iStructNamed walsnap
    wp_apply hGI pm dq sn.metadata $$ [Hm] as Hm
    · iframe
    wp_apply hGT pm dq sn.metadata $$ [Hm] as Hm
    · iframe
    (try wp_auto)
    ipersist «$r0»
    ipersist «$r1»
    imod walSnapIdTerm_litF walsnap_ptr _ _ _ _ _ _ (some ((sn.metadata.map SnapMetaC.model).getD metaZero).Index')
      (some ((sn.metadata.map SnapMetaC.model).getD metaZero).Term') Hwsn rfl rfl
      $$ state Index Term ConfState unknownFields sizeCache [] [] with #Hws
    · iunfold recCell; iexact «$r0»
    · iunfold recCell; iexact «$r1»
    imodintro
    isplitr
    · ipureintro; trivial
    iframe snapshot
    isplitr [Hws]
    · iunfold snapOptCC; iunfold ownSnapCC
      iexists ds, pm
      iframe; iframe #
      ipureintro; exact Hnn
    rw [show snapPairOf ((some sn).map SnapC.model) =
      ((some ((sn.metadata.map SnapMetaC.model).getD metaZero).Index').getD (W64 0),
        (some ((sn.metadata.map SnapMetaC.model).getD metaZero).Term').getD (W64 0)) from rfl]
    iexact Hws
  iintro %v Hv
  imod Hv with ⟨%hv, snapshot, Hsnap, #Hws⟩
  subst hv
  wp_auto
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #Hiacc := _root_.Perennial.io.isInit_access $$ Hio
  icases Hiacc with ⟨-, -, -, -, -, #HU, -⟩
  iunfold _root_.Perennial.errors.newVar at HU
  icases HU with ⟨%xU, #GU, -, -⟩
  ihave %hroots := WalFs.walAreaOk_roots _ _ _ _ _ $$ Harea
  ihave #Hosi : Fs.osInv (L := hG.goose_localGS) $$ []
  · iunfold WalFs.walAreaOk at Harea
    icases Harea with ⟨-, #H, -⟩
    iexact H
  have hwd : cfg.DedicatedWALDir' ≠ [] := hdir ▸ hdne
  -- the loop: `Open`, `ReadAll`, and on a failed read `Close`, `Repair` once; the files lent at `⟨.files false, b⟩`
  ihave Hinv : (∃ (rp : Bool), "repaired" ∷ repaired_ptr ↦ rp ∗ "Hw" ∷ Wt ⟨.files false, b⟩ ∗
      "Htok" ∷ WalFs.walUnlockedTok ∗ "Hcp" ∷ Fs.osCallPerm (Fs.callKey B.a.R B.a.r) 1 : IProp GF)
    $$ [repaired Hw Htok Hcp]
  · iexists false
    iframe
  wp_for Hinv
  wp_apply hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' hwd $$ [] as -
  · iframe #
  rw [← hdir]
  wp_apply (wal.Open.wp_filesLent hOpen Nk Wt (srvRowsT id B KT KB) (srvRowsP dd B KP KB) cfg.Logger' B.a B.iw
      (fun d => walFilesFactsC id B.cid B.σ B.Hs d ∧ d.cut = 0 ∧ d.pur = 0) go!"wal" walsnap_ptr
      (snapPairOf (so.map SnapC.model)) qp ⟨.files false, b⟩ hia hnm hca hpf hNk hrow)
    $$ [Hpath Hres Hcp Htok Hw] as %w %err ⟨Hpath, Hres, Hw, %x, %hx, Ho⟩
  · iframe; iframe #
  icases Ho with (⟨%hne, Htok, Hcp⟩ | ⟨%heq, -, Hop, Hcp⟩)
  · -- `Open` failed: `Fatal`
    obtain ⟨ti, rfl⟩ : ∃ ti, err = GoInterface.ok ti := by
      cases err with
      | nil => exact absurd rfl hne
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    wp_apply hErr as %f0 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hFatal as %r Hf
    · iframe #
    iexfalso; iexact Hf
  subst heq
  rw [hnf]
  wp_auto
  -- `ReadAll`
  wp_apply (wal.WAL.ReadAll.wp_filesLent hReadAll Nk Wt (srvRowsT id B KT KB) (srvRowsP dd B KP KB) B.a B.iw
      (fun d => walFilesFactsC id B.cid B.σ B.Hs d ∧ d.cut = 0 ∧ d.pur = 0) go!"wal" w
      (snapPairOf (so.map SnapC.model)) qp (Qp.half 1) ⟨.files false, b⟩ hia hca hNk hrow
      (fun d hd => walFilesFactsC_commitMono hd.1))
    $$ [Hpath Hcp Hop Hw] as %mdp %hp %sl %err2 ⟨Hpath, Hcp, Hw, %d2, %hd2, Hr⟩
  · iframe; iframe #
  icases Hr with (⟨%hne2, Hfail, #Hterm⟩ | ⟨%heq2, %σr, %esL, %hrd, Hhs, #Hsl, Hents, #Hmd, Hwfd, -, Hsy,
    Hlen, Hpurge⟩)
  · -- `ReadAll` failed: `Close`, then `Repair` once
    obtain ⟨ti, rfl⟩ : ∃ ti, err2 = GoInterface.ok ti := by
      cases err2 with
      | nil => exact absurd rfl hne2
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    have hC := hClose B.a.Sio B.a.R B.a.jr B.a.r w B.a.dir .failed (fun _ => iprop(True))
    simp only at hC
    wp_apply hC $$ [Hfail] as %cerr Hc
    · iframe; iframe #
    (try wp_auto)
    cases rp
    rotate_left
    · -- repaired already: `Fatal`
      wp_auto
      wp_apply hErr as %f0 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      wp_auto
      wp_apply hFatal as %r Hf
      · iframe #
      iexfalso; iexact Hf
    -- `errors.Is(err, io.ErrUnexpectedEOF)`
    wp_auto
    iunfold errIsTerm at Hterm
    ihave #Hq := Hterm $$ %(interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xU)
      %(fun tii h => by cases h; exact ⟨_, _, rfl, rfl⟩)
    wp_apply Hq as %bis -
    cases bis
    · -- not a torn tail: `Fatal`
      wp_auto
      wp_apply hErr as %f0 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      wp_auto
      wp_apply hFatal as %r Hf
      · iframe #
      iexfalso; iexact Hf
    wp_auto
    -- `Repair(cfg.Logger, cfg.WALDir())`
    wp_apply hWALDir cfg_ptr DFrac.discard B.a.dir hdne $$ [] as -
    · iframe #
    icases Hc with (⟨Htok, Hc2⟩ | ⟨%hcne, Hleft⟩)
    rotate_left
    · -- `Close` failed with the last segment's lock held: `Repair` fails
      wp_apply (wal.Repair.wp_afterCloseFailed hRepairH cfg.Logger' B.a.dir hpf) $$ Hwpkg Hzap Hosi Hleft [Hcp]
        as %brep %hbf Hleft Hcp
      · rw [hroots, hkw]; iexact Hcp
      subst hbf
      wp_auto
      wp_apply hErr as %f0 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      wp_auto
      wp_apply hFatal as %r Hf
      · iframe #
      iexfalso; iexact Hf
    ihave Hc2 := Fs.osCallPerm_congr _ hkw $$ Hc2
    ihave Hcp := WalFs.osCallPerm_halfJoin _ 1 $$ Hc2 Hcp
    wp_apply (wal.Repair.wp_filesLent hRepair Nk Wt (srvRowsT id B KT KB) (srvRowsP dd B KP KB) cfg.Logger' B.a
        B.iw (fun d => walFilesFactsC id B.cid B.σ B.Hs d ∧ d.cut = 0 ∧ d.pur = 0) go!"wal" qp ⟨.files false, b⟩
        hia hnm hca hpf hNk hrow)
      $$ [Hpath Hres Hcp Htok Hw] as %brep ⟨Hpath, Hres, Hcp, Htok, Hw, %-⟩
    · iframe; iframe #
    cases brep
    · -- not repaired: `Fatal`
      wp_auto
      wp_apply hErr as %f0 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      wp_auto
      wp_apply hFatal as %r Hf
      · iframe #
      iexfalso; iexact Hf
    icases Htok with (Htok | %hbf)
    rotate_left
    · cases hbf
    -- repaired: `Info`, `repaired = true`, again
    wp_auto
    wp_apply hErr as %f0 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hInfo
    · iframe #
    iapply wp_for_post_continue
    wp_auto
    iframe
    iexists true
    iframe
  -- `ReadAll` succeeded: `RecordSnapshotDrop` (to `⟨.files true, b⟩`), then the handle step, then the metadata
  subst heq2
  wp_auto
  have hpd : walPendDrop (d2.H.map WalOpG.toM) = walPendDrop B.Hs := by
    rw [← walPendDrop_srvHist, hd2.1.1]
  obtain ⟨pd, hpd'⟩ : ∃ pd, walPendDrop (d2.H.map WalOpG.toM) = pd := ⟨_, rfl⟩
  rw [hpd'] at hpd ⊢
  wp_apply (wal.WAL.RecordSnapshotDrop.wp_filesLent hDrop Nk Wt (srvRowsT id B KT KB) (srvRowsP dd B KP KB) B.a
      B.iw B.Hs w pd ⟨.files false, b⟩ ⟨.files true, b⟩ hpd (rowPh_filesFalse_true b) hNk
      (srvRowsT_drop id B KT KB b) (srvRowsP_drop dd B KP KB b)) $$ [Hwfd Hw] as %err3 ⟨Hw, Hdr⟩
  · iframe; iframe #
  icases Hdr with (⟨%he3, Hwfi, %d3, %hd3, Hlb⟩ | %hne3)
  rotate_left
  · -- the drop record failed: `Fatal`
    obtain ⟨ti, rfl⟩ : ∃ ti, err3 = GoInterface.ok ti := by
      cases err3 with
      | nil => exact absurd rfl hne3
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    wp_apply hErr as %f0 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hFatal as %r Hf
    · iframe #
    iexfalso; iexact Hf
  subst he3
  wp_auto
  -- the synced and length bounds at the dropped history's length
  ihave ⟨#Hsy, Hlen⟩ : (WalFs.walSyncedLb B.a.dir B.iw (walRestartHist B.Hs).length ∗
      WalFs.walLenLb w B.a.dir B.iw (walRestartHist B.Hs).length : IProp GF) $$ [Hsy Hlen Hlb]
  · cases pd with
    | none =>
      rw [walRestartHist_none hpd.symm, ← hd2.1.1, walSrvHist_length]
      iframe Hsy Hlen
    | some x =>
      rw [walRestartHist_length_some hpd.symm, ← hd3, walSrvHist_length]
      iexact Hlb
  -- the handle step (`.files true → .handle`), at the next program step
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod walHandleStepLent hStep Nk Wt id B KT KP KB dd b cfg w qp ⊤ CoPset.subseteq_top hdir hrf
    $$ [Hw Hnc Hwfi Hpurge Hlen Hcp Hpath Hres] with ⟨Hnc, Hw, Hh, Hcp, Hpath, Hres⟩
  · iframe Hlent Hw Hnc Hwfi Hpurge Hsy Hlen Harea Hcp Hpath Hres
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  -- `unmarshalWALMetadata(wmetadata)`: the files' metadata is `walMetaEnc id B.cid`
  have hmd : d2.metadata = walMetaEnc id B.cid := hd2.1.2.2.2.2.2.1
  rw [hmd]
  wp_apply (hUnm mdp DFrac.discard id B.cid) $$ [Hmd] as -
  · iframe; iframe #
  try wp_auto
  wp_for_post
  try wp_auto
  iapply HΦ
  iframe
  isplitr
  · ipureintro; rfl
  isplitl [Hhs]
  · rw [show (walSrvP (GF := GF)).hsIn = walHsIn from rfl]
    iexact Hhs
  isplitr
  · iexact Hsl
  iframe
  ipureintro
  exact ⟨d2, hd2, hrd⟩

/-- A hard state that may be `nil` is persistent (`hsRO`'s parts are; as `bootstrapWALFromSnapshot.lean`'s). -/
private instance hsOpt_persistentL (p : Loc) (hs : HardStateM) : Persistent (hsOpt (GF := GF) p hs) := by
  unfold hsOpt hsRO; infer_instance

/-- **The WAL instance's hard states are raft's optional hard states** (a copy of `bootstrapWALFromSnapshot.lean`'s
private lemma). -/
private theorem walHsIn_hsOptL (p : Loc) (h : HardStateM) : walHsIn (GF := GF) p h ⊢ hsOpt p h := by
  unfold walHsIn hsOpt hsRO hsRoC hsCells
  iintro (%H | ⟨%c, ⟨⟨%pt, %pv, %pc, %Hnn, #HT, #cT, #HV, #cV, #HC, #cC⟩, #Hpb⟩, %Hm⟩)
  · ileft; ipureintro; exact H
  · iright
    obtain ⟨hm, -⟩ := Hm
    subst hm
    ihave #cT' := optCell_cellRO pt c.term $$ cT
    ihave #cV' := optCell_cellRO pv c.vote $$ cV
    ihave #cC' := optCell_cellRO pc c.commit $$ cC
    iexists pt, pv, pc, c.uf
    simp only [WalHsC.model]
    rw [show (W64 0) = zero_val w64 from rfl]
    iframe HT cT' HV cV' HC cC' Hpb
    ipureintro; exact Hnn

/-- `p.GetCommit()` of a hard state that may be `nil` (`hsOpt`): its commit (a copy, as above). -/
private theorem getCommit_hsOptL (hGC : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (p : Loc) (hs : HardStateM) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ hsOpt p hs }}
      (App (Val (p @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"GetCommit")) (Val #()))
    {{ RET #hs.Commit'; True }} := by
  iintro %Φ ⟨#Hpkg, Hst⟩ HΦ
  iunfold hsOpt at Hst
  icases Hst with (⟨%hnull, %hz⟩ | Hro)
  · subst hnull hz
    iapply hGC.2 $$ Hpkg HΦ
  · iapply (hGC.1 p hs) $$ [Hro] HΦ
    iframe Hpkg Hro

/-- `p.GetTerm()` of a hard state that may be `nil` (`hsOpt`): its term (a copy, as above). -/
private theorem getTerm_hsOptL (hGT : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (p : Loc) (hs : HardStateM) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ hsOpt p hs }}
      (App (Val (p @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"GetTerm")) (Val #()))
    {{ RET #hs.Term'; True }} := by
  iintro %Φ ⟨#Hpkg, Hst⟩ HΦ
  iunfold hsOpt at Hst
  icases Hst with (⟨%hnull, %hz⟩ | Hro)
  · subst hnull hz
    iapply hGT.2 $$ Hpkg HΦ
  · iapply (hGT.1 p hs) $$ [Hro] HΦ
    iframe Hpkg Hro

open go_etcd_io.etcd.server.v3.etcdserver.cindex in
/-- **`bootstrapWALFromSnapshot(cfg, be)` on the lent rows** (R18): `bootstrapWALFromSnapshot.spec` at the rows'
area, cluster, read and history, with `walReadFacts B.σ`, the files as `openWALFromSnapshot.wp_filesLent`'s pre takes
them; its `openWALFromSnapshot` call is that lent form (so this form takes its callee hypotheses and the law `hStep`
in place of `hOpen`). Post: the plain post with `walReopened … ∗ ⌜σr facts⌝` replaced by the σr facts, the read's
fact, the witness at `⟨.handle, b⟩` and the shot handle with its tie and `wal.restartOkL`. -/
theorem bootstrapWALFromSnapshot.wp_filesLent
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hGT : raftpb.SnapshotMetadata.GetTerm.specCC (GF := GF) (hG := hG))
    (hOpen : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj], go_etcd_io.etcd.server.v3.storage.wal.Open.spec (GF := GF) walSrvMr)
    (hReadAll : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.ReadAll.spec (GF := GF) walSrvP walSrvMr)
    (hClose : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj] (Sio : Fs.IoSet) [Fs.FsStepSat (Fs.NoIoErr Sio)],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.Close.spec (GF := GF) (Sio := Sio) walSrvP walSrvMr)
    (hRepair : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj], wal.Repair.spec (GF := GF) walSrvMr)
    (hRepairH : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj], wal.Repair.specHeld (GF := GF))
    (hDrop : ∀ [S : ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [W : WalFs.WalGS GF]
      [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.RecordSnapshotDrop.spec (GF := GF) walSrvP walSrvMr)
    (hUnm : unmarshalWALMetadata.spec (GF := GF) (hG := hG))
    (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG))
    (hCU : bootstrappedWAL.catchUpWithBackend.spec (GF := GF) (hG := hG))
    (hIDStrP : types.ID.String_ptr.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hGCh : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (hGTh : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (hSRT : consistentIndex.SetRaftTerm.spec (GF := GF) (hG := hG))
    [inj : go.BasicIntoValInj] (Nk : Namespace) (Wt : RowPh → IProp GF) (id : w64) (B : SrvRowsB GF)
    (KT KP : IProp GF) (KB : GName → backend.Data → backend.Data → IProp GF) (dd : GoString) (b : BkPh)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bp : Loc) (bdq : DFrac)
    (bb : bootstrappedBackend) (sdq : DFrac) (so : Option SnapC) (qp : Qp) (E : CoPset) (View : MetaCI → IProp GF)
    (RT BL : IProp GF) (ci : Loc) (γ : CINames) (P : w64 → w64 → w64 → IProp GF) (rt : w64) (R : IProp GF)
    (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask)
    (hF : cfg.ForceNewCluster' = false) (hU : cfg.UnsafeNoFsync' = false) (hD : B.a.dir = cfg.DedicatedWALDir')
    (hN : B.a.dir ≠ []) (hA : WalFs.InArea B.a.r B.a.dir go!"wal") (hC : cleanAbsPath B.a.r)
    (hP : Fs.PathFits B.a.dir)
    (hci : bb.ci' = interface.mkOk (go.GoType.PointerType consistentIndex.ty) #ci)
    (hrf : walReadFacts B.σ) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        bp ↦{bdq} bb ∗ snapOptCC bb.snapshot' sdq so ∗ walFilesH B.a ∗
        (letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
         iprop(□ (⌜∀ d : WalDur, (walFilesFactsC id B.cid B.σ B.Hs d ∧ d.cut = 0 ∧ d.pur = 0) →
            some (snapPairOf (so.map SnapC.model)) = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨
          WalFs.walTornI B.a.dir B.iw))) ∗
        Wt ⟨.files false, b⟩ ∗ srvFilesLent Nk Wt (srvRowsT id B KT KB) (srvRowsP dd B KP KB) ∗
        walAreaHeld B.a qp ∗ isMetaBackend bb.be' E View RT BL ∗ RT ∗
        □ (|={⊤,E}=> ∃ m : MetaCI, View m ∗ ⌜uint.nat m.1 ≤ uint.nat B.σ.hs.Commit'⌝ ∗ (View m ={E,⊤}=∗ True)) ∗
        isCI ci γ P ∗ ciRaftTerm γ rt ∗
        (∀ k : w64, ∀ t : w64, RT -∗ (⌜k = W64 0⌝ ∨ □ P k t rt) -∗
          |={⊤}=> ((⌜k = W64 0⌝ ∨ □ P k t (rtMax rt B.σ.hs.Term')) ∗ RT ∗ R)) }}
      (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bp))
    {{ (bw w hp : Loc) (esl : GoSlice) (mp : Loc), RET (PairV #bw #(GoInterface.nil));
        bw ↦ bootstrappedWAL.mk cfg.Logger' true w hp esl bb.snapshot' mp ∗ bp ↦{bdq} bb ∗
        snapOptCC bb.snapshot' sdq so ∗ RT ∗ ciRaftTerm γ (rtMax rt B.σ.hs.Term') ∗ R ∗
        (letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
         iprop(Fs.osCallPerm (Fs.callKey B.a.R B.a.r) (1 : Qp).half ∗ Fs.osPathS B.a.R B.a.r (DFrac.own qp) B.a.jr ∗
         WalFs.walAreaRes B.a.jr)) ∗
        mp ↦ snapshotMetadata.mk id B.cid ∗ hsOpt hp B.σ.hs ∗
        ∃ (σr : StorContents) (esL : List Loc), walSrvP.hsIn hp σr.hs ∗ esl ↦*□ esL ∗
          WalFs.walEntsIn walSrvP esL σr.ents ∗
          ⌜σr.hs = B.σ.hs ∧ σr.ents.map walEntUnwrap = B.σ.ents⌝ ∗
          ⌜∃ d : WalDur, (walFilesFactsC id B.cid B.σ B.Hs d ∧ d.cut = 0 ∧ d.pur = 0) ∧
            WalEnc.walReadAllOk (d.H.map WalOpG.toM) d.cut (snapPairOf (so.map SnapC.model)) σr⌝ ∗
          Wt ⟨.handle, b⟩ ∗
          ∃ h : WalH GF, srvHdlShot B.γhw h ∗ ⌜h.toWalA = B.a ∧ h.γ.inc = B.iw ∧ h.md = walMetaEnc id B.cid⌝ ∗
            wal.restartOkL cfg id B.cid w h B.σ B.Hs }} := by
  wp_start as ⟨#Hlg, Hbp, Hsnap, Hfh, #Hor, Hw, #Hlent, Hheld, #Hbe, HRT, #Hacc, #HisCI, Hrt, HPm⟩
  ihave #Hrpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Htpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  wp_auto
  icases typedPointsto_not_null_dup _ _ _ $$ Hbp with ⟨Hbp, %Hbpnn⟩
  iStructNamedPrefix Hbp "B"
  (try wp_auto)
  wp_apply (openWALFromSnapshot.wp_filesLent hWALDir hFatal hInfo hErr hGI hGT hOpen hReadAll hClose hRepair
      hRepairH hDrop hUnm hStep Nk Wt id B KT KP KB dd b cfg bb.snapshot' sdq so qp hNk hU hD hN hA hC hP hrf)
    $$ [Hsnap Hfh Hw Hheld]
    as %w %hp %esl %sp' %mp ⟨%Hsp, Hsnap, Harea, Hmp, %σr, %esL, #Hhs, #Hesl, Hents, %hrd0, Hw, Hh⟩
  · iframe Hlg Hsnap Hfh Hw Hheld Hor Hlent
  subst Hsp
  have hrd : σr.hs = B.σ.hs ∧ σr.ents.map walEntUnwrap = B.σ.ents := by
    obtain ⟨d, hd, hra⟩ := hrd0
    exact walReopenRead_eq hd.1 hra
  ihave #Hst : hsOpt hp B.σ.hs $$ []
  · rw [← hrd.1]
    iapply walHsIn_hsOptL
    iexact Hhs
  (try wp_auto)
  -- `bwal.catchUpWithBackend(cfg, be.be)`: the backend is not ahead of the read
  wp_apply (bootstrappedWAL.catchUpWithBackend.spec_le hCU B.a inj cfg «$r0_ptr» (bootstrappedWAL.mk cfg.Logger' true w hp esl bb.snapshot' mp) B.σ.hs
      bb.be' E View RT BL) $$ [«$r0» HRT] as ⟨Hbw, -, HRT⟩
  · simp only
    iframe «$r0» HRT Hst Hbe Hacc
  (try wp_auto)
  -- not forcing a new cluster: the log line
  rw [hF]
  (try wp_auto)
  icases typedPointsto_not_null_dup _ _ _ $$ Hmp with ⟨Hmp, %Hmpnn⟩
  iStructNamedPrefix Hmp "M"
  icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
  iStructNamedPrefix Hbw "W"
  (try wp_auto)
  wp_apply (hIDStrP _ (DFrac.own 1) B.cid) $$ [MclusterID] as %s1 ⟨MclusterID, -⟩
  · iframe MclusterID
  wp_apply hStr as %f1 -
  try (· iframe #)
  try wp_auto
  wp_apply (hIDStrP _ (DFrac.own 1) id) $$ [MnodeID] as %s2 ⟨MnodeID, -⟩
  · iframe MnodeID
  wp_apply hStr as %f2 -
  try (· iframe #)
  try wp_auto
  wp_apply (getCommit_hsOptL hGCh hp B.σ.hs) $$ []
  · iexact Hst
  try wp_auto
  wp_apply hU64 as %f3 -
  try (· iframe #)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  try wp_auto
  wp_apply hInfo
  try (· iframe #)
  try wp_auto
  -- `be.ci.SetRaftTerm(bwal.st.GetTerm())`
  wp_apply (getTerm_hsOptL hGTh hp B.σ.hs) $$ []
  · iexact Hst
  try wp_auto
  rw [hci]
  try wp_auto
  wp_apply (hSRT ci γ P rt B.σ.hs.Term' iprop(RT ∗ R)) $$ [Hrt HPm HRT] as ⟨Hrt, HRT, HR⟩
  · iframe HisCI Hrt
    iintro %k %t HP
    imod HPm $$ %k %t HRT HP with ⟨HP', HRT, HR⟩
    imodintro
    iframe HP' HRT HR
  try wp_auto
  -- the records back
  ihave Hbw : («$r0_ptr» ↦ bootstrappedWAL.mk cfg.Logger' true w hp esl bb.snapshot' mp : IProp GF)
      $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
  · iapply typedPointsto_combine _ _ _ Hbwnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hmp : (mp ↦ snapshotMetadata.mk id B.cid : IProp GF) $$ [MnodeID MclusterID]
  · iapply typedPointsto_combine _ _ _ Hmpnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hbp : (bp ↦{bdq} bb : IProp GF) $$ [BbeHooks Bbe Bci BbeExist Bsnapshot]
  · iapply typedPointsto_combine _ _ _ Hbpnn
    simp only [TypedPointsto.typedPointstoDef, hci]
    iframe
  iapply HΦ
  iframe Hbw Hbp Hsnap HRT Hrt HR Harea Hmp Hst
  iexists σr, esL
  iframe Hesl Hents Hw Hh
  simp only [walSrvP]
  iframe Hhs
  isplitr
  · ipureintro; exact hrd
  ipureintro; exact hrd0

end lent

end EtcdGrove
end Perennial
