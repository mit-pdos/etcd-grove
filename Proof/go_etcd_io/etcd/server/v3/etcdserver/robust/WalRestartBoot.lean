/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4's WAL restart; branch `robust-m4-wal/2026-12-09`, not for landing).** B4-R's composite
`openWALFromSnapshot.wp_filesLent` (`RestartWalBootLent.lean`) generalized: the proof copied, the concrete restart rows
(`srvRowsT`/`srvRowsP` at `RowPh`, `SrvRowsB`) replaced by any lens (`Ph`, `Wt`, `RowsT`, `RowsP`, phases `o0 ≤ o1`) with
the three lens facts as hypotheses (`hrow`, `hdrop`, `hPd`), the lent rows by a persistent `Sl` giving them (`hlent`),
and the handle step by a hypothesis `hstep` with its result `Post w`. `openWALFromSnapshot.wp_storeR`
(`WalRestartBootOps.lean`) instantiates it at the restart's store. Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CatchUpGraceful
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalBootLent

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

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
cluster, read and history (`a`, `cid`, `σ`, `Hs`), with `walReadFacts σ`; the files (`walFilesSnapT`) as
the code-held part (`walFilesH`), the newest-or-torn fact (persistent), the witness at `o0` and the lent
rows. Its WAL calls are the lent forms (`Open`, `ReadAll`, `Repair` at the rows' kept files; `RecordSnapshotDrop` to
`⟨.files true, b⟩`), then the handle step (here the hypothesis `hstep`). If it returns: the plain post with
`walReopened` replaced by the read's fact (`walReadAllOk` at a state of the kept files), the witness at
`⟨.handle, b⟩`, and the shot handle `h` with its tie and `wal.restartOkL`. -/
theorem openWALFromSnapshot.wp_filesLentG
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
    [inj : go.BasicIntoValInj] {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace)
    (Wt RowsT RowsP : Ph → IProp GF) (Sl : IProp GF) [Persistent Sl] (a : WalA GF) (id cid : w64) (iw : Nat)
    (σ : StorContents) (Hs : WalHist) (o0 o1 : Ph) (Post : Loc → IProp GF) (Pt : Prop)
    (hlent : Sl ⊢ srvFilesLent Nk Wt RowsT RowsP)
    (htor : Sl ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(□ (⌜Pt⌝ ∨ WalFs.walTornI a.dir iw))))
    (hrow : walRowUnl RowsT a iw (fun d => walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) o0)
    (ho : o0 ≤ o1) (hdrop : walRowDrop RowsT a iw Hs o0 o1) (hPd : iprop(▷ □ RowsP o0) ⊢ iprop(▷ □ RowsP o1))
    (hstep : ∀ (w : Loc) (qp : Qp), Pt → (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      Sl ∗ Wt o1 ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      WalFs.walOpenWFI walSrvP walSrvMr w a.dir iw ∗ WalFs.walPurgeW w a.dir ∗
      WalFs.walSyncedLb a.dir iw (walRestartHist Hs).length ∗ WalFs.walLenLb w a.dir iw (walRestartHist Hs).length ∗
      WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗
      Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr ⊢
      |={⊤}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Post w ∗
        (Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
          WalFs.walAreaRes a.jr)))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (sp : Loc) (dq : DFrac) (so : Option SnapC) (qp : Qp)
    (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask)
    (hnf : cfg.UnsafeNoFsync' = false) (hdir : a.dir = cfg.DedicatedWALDir') (hdne : a.dir ≠ [])
    (hia : WalFs.InArea a.r a.dir go!"wal") (hca : cleanAbsPath a.r) (hpf : Fs.PathFits a.dir)
    :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        snapOptCC sp dq so ∗ walFilesH a ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(□ (⌜∀ d : WalDur, (walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) →
            some (snapPairOf (so.map SnapC.model)) = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨
          WalFs.walTornI a.dir iw))) ∗
        Wt o0 ∗ Sl ∗ walAreaHeld a qp }}
      (App (App (Val (@! openWALFromSnapshot)) (Val #cfg)) (Val #sp))
    {{ (w hp : Loc) (esl : GoSlice) (sp' mp : Loc),
        RET (PairV (PairV (PairV (PairV #w #hp) #esl) #sp') #mp);
        ⌜sp' = sp⌝ ∗ snapOptCC sp dq so ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
         WalFs.walAreaRes a.jr)) ∗
        mp ↦ snapshotMetadata.mk id cid ∗
        ∃ (σr : StorContents) (esL : List Loc), walSrvP.hsIn hp σr.hs ∗ esl ↦*□ esL ∗
          WalFs.walEntsIn walSrvP esL σr.ents ∗
          ⌜∃ d : WalDur, (walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) ∧
            WalEnc.walReadAllOk (d.H.map WalOpG.toM) d.cut (snapPairOf (so.map SnapC.model)) σr⌝ ∗
          Post w }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  haveI := a.sat
  wp_start as ⟨#Hzap, Hsnap, Hfh, #Hor, Hw, #HSl, Harea⟩
  ihave #Hlent := hlent $$ HSl
  ihave #Htor := htor $$ HSl
  iunfold walFilesH at Hfh
  icases Hfh with ⟨Htok, Hcp1⟩
  iunfold walAreaHeld at Harea
  icases Harea with ⟨#Harea, Hpath, Hres, Hcp2, %har⟩
  icases Fs.osPathS_callKey a.R a.r _ a.jr $$ Hpath with ⟨Hpath, %hkc⟩
  have hkw : Fs.callKey a.R a.dir = Fs.callKey a.R a.r := by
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
  -- the loop: `Open`, `ReadAll`, and on a failed read `Close`, `Repair` once; the files lent at `o0`
  ihave Hinv : (∃ (rp : Bool), "repaired" ∷ repaired_ptr ↦ rp ∗ "Hw" ∷ Wt o0 ∗
      "Htok" ∷ WalFs.walUnlockedTok ∗ "Hcp" ∷ Fs.osCallPerm (Fs.callKey a.R a.r) 1 : IProp GF)
    $$ [repaired Hw Htok Hcp]
  · iexists false
    iframe
  wp_for Hinv
  wp_apply hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' hwd $$ [] as -
  · iframe #
  rw [← hdir]
  wp_apply (wal.Open.wp_filesLent hOpen Nk Wt RowsT RowsP cfg.Logger' a iw
      (fun d => walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) go!"wal" walsnap_ptr
      (snapPairOf (so.map SnapC.model)) qp o0 hia hnm hca hpf hNk hrow)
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
  wp_apply (wal.WAL.ReadAll.wp_filesLentT hReadAll Nk Wt RowsT RowsP a iw
      (fun d => walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) go!"wal" w
      (snapPairOf (so.map SnapC.model)) qp (Qp.half 1) o0 Pt hia hca hNk hrow
      (fun d hd => walFilesFactsC_commitMono hd.1))
    $$ [Hpath Hcp Hop Hw] as %mdp %hp %sl %err2 ⟨Hpath, Hcp, Hw, %d2, %hd2, Hr⟩
  · iframe; iframe #
  icases Hr with (⟨%hne2, Hfail, #Hterm⟩ | ⟨%heq2, %hPt, %σr, %esL, %hrd, Hhs, #Hsl, Hents, #Hmd, Hwfd, -, Hsy,
    Hlen, Hpurge⟩)
  · -- `ReadAll` failed: `Close`, then `Repair` once
    obtain ⟨ti, rfl⟩ : ∃ ti, err2 = GoInterface.ok ti := by
      cases err2 with
      | nil => exact absurd rfl hne2
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    have hC := hClose a.Sio a.R a.jr a.r w a.dir .failed (fun _ => iprop(True))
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
    wp_apply hWALDir cfg_ptr DFrac.discard a.dir hdne $$ [] as -
    · iframe #
    icases Hc with (⟨Htok, Hc2⟩ | ⟨%hcne, Hleft⟩)
    rotate_left
    · -- `Close` failed with the last segment's lock held: `Repair` fails
      wp_apply (wal.Repair.wp_afterCloseFailed hRepairH cfg.Logger' a.dir hpf) $$ Hwpkg Hzap Hosi Hleft [Hcp]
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
    wp_apply (wal.Repair.wp_filesLent hRepair Nk Wt RowsT RowsP cfg.Logger' a
        iw (fun d => walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) go!"wal" qp o0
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
  have hpd : walPendDrop (d2.H.map WalOpG.toM) = walPendDrop Hs := by
    rw [← walPendDrop_srvHist, hd2.1.1]
  obtain ⟨pd, hpd'⟩ : ∃ pd, walPendDrop (d2.H.map WalOpG.toM) = pd := ⟨_, rfl⟩
  rw [hpd'] at hpd ⊢
  wp_apply (wal.WAL.RecordSnapshotDrop.wp_filesLent hDrop Nk Wt RowsT RowsP a
      iw Hs w pd o0 o1 hpd ho hNk
      hdrop hPd) $$ [Hwfd Hw] as %err3 ⟨Hw, Hdr⟩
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
  ihave ⟨#Hsy, Hlen⟩ : (WalFs.walSyncedLb a.dir iw (walRestartHist Hs).length ∗
      WalFs.walLenLb w a.dir iw (walRestartHist Hs).length : IProp GF) $$ [Hsy Hlen Hlb]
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
  imod hstep w qp hPt $$ [Hw Hnc Hwfi Hpurge Hlen Hcp Hpath Hres] with ⟨Hnc, Hh, Hcp, Hpath, Hres⟩
  · iframe HSl Hw Hnc Hwfi Hpurge Hsy Hlen Harea Hcp Hpath Hres
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  -- `unmarshalWALMetadata(wmetadata)`: the files' metadata is `walMetaEnc id cid`
  have hmd : d2.metadata = walMetaEnc id cid := hd2.1.2.2.2.2.2.1
  rw [hmd]
  wp_apply (hUnm mdp DFrac.discard id cid) $$ [Hmd] as -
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

/-- **`pm.GetIndex()` on `smPtsCCcs`** (run 11, P10-2's (b), coordinator-E #84 7601674536): the proof of
`raftpb.SnapshotMetadata.GetIndex.wp_proofCC` over the real code, the frozen conf state framed. -/
theorem smPtsCCcs_getIndex (pm : Loc) (m : SnapMetaC) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ smPtsCCcs pm m }}
      (App (Val (pm @!! go.GoType.PointerType raftpb.SnapshotMetadata.ty @!! go!"GetIndex")) (Val #()))
    {{ RET #m.model.Index'; smPtsCCcs pm m }} := by
  wp_start as Hm
  rw [show m.model.Index' = m.index.getD (zero_val w64) from rfl]
  unfold smPtsCCcs
  icases Hm with ⟨%pc, %pi, %pt, %Hnn, HC, Hc, HI, #cI, HT, #cT, #Hpb⟩
  ihave #cR := optCell_cellRO pi m.index $$ cI
  wp_auto
  wp_if_destruct
  · exact absurd rfl Hnn
  ihave (⟨%Hq, %Hv⟩ | ⟨#Hq, %Hqn⟩) := cellRO_cases $$ cR
  · subst Hq
    wp_auto
    rw [show (W64 0) = m.index.getD (zero_val w64) from Hv.symm]
    iapply HΦ
    iexists pc, null, pt
    iframe HC Hc HI cI HT cT Hpb
    ipureintro; exact Hnn
  · wp_if_destruct
    · exact absurd rfl Hqn
    · iapply HΦ
      iexists pc, pi, pt
      iframe HC Hc HI cI HT cT Hpb
      ipureintro; exact Hnn

/-- **`pm.GetTerm()` on `smPtsCCcs`** (run 11, P10-2's (b), coordinator-E #84 7601674536): the proof of
`raftpb.SnapshotMetadata.GetTerm.wp_proofCC` over the real code, the frozen conf state framed. -/
theorem smPtsCCcs_getTerm (pm : Loc) (m : SnapMetaC) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ smPtsCCcs pm m }}
      (App (Val (pm @!! go.GoType.PointerType raftpb.SnapshotMetadata.ty @!! go!"GetTerm")) (Val #()))
    {{ RET #m.model.Term'; smPtsCCcs pm m }} := by
  wp_start as Hm
  rw [show m.model.Term' = m.term.getD (zero_val w64) from rfl]
  unfold smPtsCCcs
  icases Hm with ⟨%pc, %pi, %pt, %Hnn, HC, Hc, HI, #cI, HT, #cT, #Hpb⟩
  ihave #cR := optCell_cellRO pt m.term $$ cT
  wp_auto
  wp_if_destruct
  · exact absurd rfl Hnn
  ihave (⟨%Hq, %Hv⟩ | ⟨#Hq, %Hqn⟩) := cellRO_cases $$ cR
  · subst Hq
    wp_auto
    rw [show (W64 0) = m.term.getD (zero_val w64) from Hv.symm]
    iapply HΦ
    iexists pc, pi, null
    iframe HC Hc HI cI HT cT Hpb
    ipureintro; exact Hnn
  · wp_if_destruct
    · exact absurd rfl Hqn
    · iapply HΦ
      iexists pc, pi, pt
      iframe HC Hc HI cI HT cT Hpb
      ipureintro; exact Hnn

/-- (run 11, P10-2's sub-question (b), coordinator-E #84 7601674536) **`openWALFromSnapshot.wp_filesLentG` at a
snapshot owned but for its frozen conf state** (`snapCCcs sp m`, catch-up's case (B) reopen, lent and returned):
the same proof, the snapshot's index and term read by `smPtsCCcs_getIndex`/`smPtsCCcs_getTerm`.
The original's docstring: **`openWALFromSnapshot(cfg, snapshot)` on the lent rows** (R18): `openWALFromSnapshot.spec` at the rows' area,
cluster, read and history (`a`, `cid`, `σ`, `Hs`), with `walReadFacts σ`; the files (`walFilesSnapT`) as
the code-held part (`walFilesH`), the newest-or-torn fact (persistent), the witness at `o0` and the lent
rows. Its WAL calls are the lent forms (`Open`, `ReadAll`, `Repair` at the rows' kept files; `RecordSnapshotDrop` to
`⟨.files true, b⟩`), then the handle step (here the hypothesis `hstep`). If it returns: the plain post with
`walReopened` replaced by the read's fact (`walReadAllOk` at a state of the kept files), the witness at
`⟨.handle, b⟩`, and the shot handle `h` with its tie and `wal.restartOkL`. -/
theorem openWALFromSnapshot.wp_filesLentGcs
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
    [inj : go.BasicIntoValInj] {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace)
    (Wt RowsT RowsP : Ph → IProp GF) (Sl : IProp GF) [Persistent Sl] (a : WalA GF) (id cid : w64) (iw : Nat)
    (σ : StorContents) (Hs : WalHist) (o0 o1 : Ph) (Post : Loc → IProp GF) (Pt : Prop)
    (hlent : Sl ⊢ srvFilesLent Nk Wt RowsT RowsP)
    (htor : Sl ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(□ (⌜Pt⌝ ∨ WalFs.walTornI a.dir iw))))
    (hrow : walRowUnl RowsT a iw (fun d => walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) o0)
    (ho : o0 ≤ o1) (hdrop : walRowDrop RowsT a iw Hs o0 o1) (hPd : iprop(▷ □ RowsP o0) ⊢ iprop(▷ □ RowsP o1))
    (hstep : ∀ (w : Loc) (qp : Qp), Pt → (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      Sl ∗ Wt o1 ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      WalFs.walOpenWFI walSrvP walSrvMr w a.dir iw ∗ WalFs.walPurgeW w a.dir ∗
      WalFs.walSyncedLb a.dir iw (walRestartHist Hs).length ∗ WalFs.walLenLb w a.dir iw (walRestartHist Hs).length ∗
      WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗
      Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr ⊢
      |={⊤}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Post w ∗
        (Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
          WalFs.walAreaRes a.jr)))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (sp : Loc) (m : SnapMetaC) (qp : Qp)
    (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask)
    (hnf : cfg.UnsafeNoFsync' = false) (hdir : a.dir = cfg.DedicatedWALDir') (hdne : a.dir ≠ [])
    (hia : WalFs.InArea a.r a.dir go!"wal") (hca : cleanAbsPath a.r) (hpf : Fs.PathFits a.dir)
    :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        snapCCcs sp m ∗ walFilesH a ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(□ (⌜∀ d : WalDur, (walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) →
            some (snapPairOf ((some (⟨none, some m, []⟩ : SnapC)).map SnapC.model)) = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨
          WalFs.walTornI a.dir iw))) ∗
        Wt o0 ∗ Sl ∗ walAreaHeld a qp }}
      (App (App (Val (@! openWALFromSnapshot)) (Val #cfg)) (Val #sp))
    {{ (w hp : Loc) (esl : GoSlice) (sp' mp : Loc),
        RET (PairV (PairV (PairV (PairV #w #hp) #esl) #sp') #mp);
        ⌜sp' = sp⌝ ∗ snapCCcs sp m ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
         WalFs.walAreaRes a.jr)) ∗
        mp ↦ snapshotMetadata.mk id cid ∗
        ∃ (σr : StorContents) (esL : List Loc), walSrvP.hsIn hp σr.hs ∗ esl ↦*□ esL ∗
          WalFs.walEntsIn walSrvP esL σr.ents ∗
          ⌜∃ d : WalDur, (walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) ∧
            WalEnc.walReadAllOk (d.H.map WalOpG.toM) d.cut (snapPairOf ((some (⟨none, some m, []⟩ : SnapC)).map SnapC.model)) σr⌝ ∗
          Post w }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  haveI := a.sat
  wp_start as ⟨#Hzap, Hsnap, Hfh, #Hor, Hw, #HSl, Harea⟩
  ihave #Hlent := hlent $$ HSl
  ihave #Htor := htor $$ HSl
  iunfold walFilesH at Hfh
  icases Hfh with ⟨Htok, Hcp1⟩
  iunfold walAreaHeld at Harea
  icases Harea with ⟨#Harea, Hpath, Hres, Hcp2, %har⟩
  icases Fs.osPathS_callKey a.R a.r _ a.jr $$ Hpath with ⟨Hpath, %hkc⟩
  have hkw : Fs.callKey a.R a.dir = Fs.callKey a.R a.r := by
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
  iapply (wp_wand (Φ := fun v => iprop(|={⊤}=> ⌜v = executeVal⌝ ∗ snapshot_ptr ↦ sp ∗ snapCCcs sp m ∗
      walSnapIdTerm (GF := GF) walsnap_ptr (snapPairOf ((some (⟨none, some m, []⟩ : SnapC)).map SnapC.model))))) $$ [snapshot Hsnap walsnap]
  · -- `snapshot != nil`: its metadata's index and term
    iunfold snapCCcs at Hsnap
    icases Hsnap with ⟨%pm, %Hnn, HD, HM, Hm, #Hpb⟩
    rw [decide_eq_false Hnn]
    wp_auto
    iStructNamed walsnap
    wp_apply smPtsCCcs_getIndex pm m $$ [Hm] as Hm
    · iframe
    wp_apply smPtsCCcs_getTerm pm m $$ [Hm] as Hm
    · iframe
    (try wp_auto)
    ipersist «$r0»
    ipersist «$r1»
    imod walSnapIdTerm_litF walsnap_ptr _ _ _ _ _ _ (some (m.index.getD (zero_val w64)))
      (some (m.term.getD (zero_val w64))) Hwsn rfl rfl
      $$ state Index Term ConfState unknownFields sizeCache [] [] with #Hws
    · iunfold recCell; iexact «$r0»
    · iunfold recCell; iexact «$r1»
    imodintro
    isplitr
    · ipureintro; trivial
    iframe snapshot
    isplitr [Hws]
    · iunfold snapCCcs
      iexists pm
      iframe; iframe #
      ipureintro; exact Hnn
    rw [show snapPairOf ((some (⟨none, some m, []⟩ : SnapC)).map SnapC.model) =
      ((some (m.index.getD (zero_val w64))).getD (W64 0), (some (m.term.getD (zero_val w64))).getD (W64 0)) from rfl]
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
  -- the loop: `Open`, `ReadAll`, and on a failed read `Close`, `Repair` once; the files lent at `o0`
  ihave Hinv : (∃ (rp : Bool), "repaired" ∷ repaired_ptr ↦ rp ∗ "Hw" ∷ Wt o0 ∗
      "Htok" ∷ WalFs.walUnlockedTok ∗ "Hcp" ∷ Fs.osCallPerm (Fs.callKey a.R a.r) 1 : IProp GF)
    $$ [repaired Hw Htok Hcp]
  · iexists false
    iframe
  wp_for Hinv
  wp_apply hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' hwd $$ [] as -
  · iframe #
  rw [← hdir]
  wp_apply (wal.Open.wp_filesLent hOpen Nk Wt RowsT RowsP cfg.Logger' a iw
      (fun d => walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) go!"wal" walsnap_ptr
      (snapPairOf ((some (⟨none, some m, []⟩ : SnapC)).map SnapC.model)) qp o0 hia hnm hca hpf hNk hrow)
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
  wp_apply (wal.WAL.ReadAll.wp_filesLentT hReadAll Nk Wt RowsT RowsP a iw
      (fun d => walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) go!"wal" w
      (snapPairOf ((some (⟨none, some m, []⟩ : SnapC)).map SnapC.model)) qp (Qp.half 1) o0 Pt hia hca hNk hrow
      (fun d hd => walFilesFactsC_commitMono hd.1))
    $$ [Hpath Hcp Hop Hw] as %mdp %hp %sl %err2 ⟨Hpath, Hcp, Hw, %d2, %hd2, Hr⟩
  · iframe; iframe #
  icases Hr with (⟨%hne2, Hfail, #Hterm⟩ | ⟨%heq2, %hPt, %σr, %esL, %hrd, Hhs, #Hsl, Hents, #Hmd, Hwfd, -, Hsy,
    Hlen, Hpurge⟩)
  · -- `ReadAll` failed: `Close`, then `Repair` once
    obtain ⟨ti, rfl⟩ : ∃ ti, err2 = GoInterface.ok ti := by
      cases err2 with
      | nil => exact absurd rfl hne2
      | ok ti => exact ⟨ti, rfl⟩
    wp_auto
    have hC := hClose a.Sio a.R a.jr a.r w a.dir .failed (fun _ => iprop(True))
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
    wp_apply hWALDir cfg_ptr DFrac.discard a.dir hdne $$ [] as -
    · iframe #
    icases Hc with (⟨Htok, Hc2⟩ | ⟨%hcne, Hleft⟩)
    rotate_left
    · -- `Close` failed with the last segment's lock held: `Repair` fails
      wp_apply (wal.Repair.wp_afterCloseFailed hRepairH cfg.Logger' a.dir hpf) $$ Hwpkg Hzap Hosi Hleft [Hcp]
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
    wp_apply (wal.Repair.wp_filesLent hRepair Nk Wt RowsT RowsP cfg.Logger' a
        iw (fun d => walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) go!"wal" qp o0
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
  have hpd : walPendDrop (d2.H.map WalOpG.toM) = walPendDrop Hs := by
    rw [← walPendDrop_srvHist, hd2.1.1]
  obtain ⟨pd, hpd'⟩ : ∃ pd, walPendDrop (d2.H.map WalOpG.toM) = pd := ⟨_, rfl⟩
  rw [hpd'] at hpd ⊢
  wp_apply (wal.WAL.RecordSnapshotDrop.wp_filesLent hDrop Nk Wt RowsT RowsP a
      iw Hs w pd o0 o1 hpd ho hNk
      hdrop hPd) $$ [Hwfd Hw] as %err3 ⟨Hw, Hdr⟩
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
  ihave ⟨#Hsy, Hlen⟩ : (WalFs.walSyncedLb a.dir iw (walRestartHist Hs).length ∗
      WalFs.walLenLb w a.dir iw (walRestartHist Hs).length : IProp GF) $$ [Hsy Hlen Hlb]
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
  imod hstep w qp hPt $$ [Hw Hnc Hwfi Hpurge Hlen Hcp Hpath Hres] with ⟨Hnc, Hh, Hcp, Hpath, Hres⟩
  · iframe HSl Hw Hnc Hwfi Hpurge Hsy Hlen Harea Hcp Hpath Hres
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  -- `unmarshalWALMetadata(wmetadata)`: the files' metadata is `walMetaEnc id cid`
  have hmd : d2.metadata = walMetaEnc id cid := hd2.1.2.2.2.2.2.1
  rw [hmd]
  wp_apply (hUnm mdp DFrac.discard id cid) $$ [Hmd] as -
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
private instance hsOpt_persistentG (p : Loc) (hs : HardStateM) : Persistent (hsOpt (GF := GF) p hs) := by
  unfold hsOpt hsRO; infer_instance

/-- **The WAL instance's hard states are raft's optional hard states** (a copy of `bootstrapWALFromSnapshot.lean`'s
private lemma). -/
private theorem walHsIn_hsOptG (p : Loc) (h : HardStateM) : walHsIn (GF := GF) p h ⊢ hsOpt p h := by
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
private theorem getCommit_hsOptG (hGC : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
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
private theorem getTerm_hsOptG (hGT : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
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
area, cluster, read and history, with `walReadFacts σ`, the files as `openWALFromSnapshot.wp_filesLent`'s pre takes
them; its `openWALFromSnapshot` call is `openWALFromSnapshot.wp_filesLentG` (generalized: the lens and the handle step
as hypotheses). Post: the plain post with `walReopened … ∗ ⌜σr facts⌝` replaced by the σr facts, the read's
fact, the witness at `⟨.handle, b⟩` and the shot handle with its tie and `wal.restartOkL`. -/
theorem bootstrapWALFromSnapshot.wp_filesLentG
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
    (hCU : bootstrappedWAL.catchUpWithBackend.spec (GF := GF) (hG := hG))
    (hIDStrP : types.ID.String_ptr.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hGCh : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (hGTh : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (hSRT : consistentIndex.SetRaftTerm.spec (GF := GF) (hG := hG))
    [inj : go.BasicIntoValInj] {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace)
    (Wt RowsT RowsP : Ph → IProp GF) (Sl : IProp GF) [Persistent Sl] (a : WalA GF) (id cid : w64) (iw : Nat)
    (σ : StorContents) (Hs : WalHist) (o0 o1 : Ph) (Post : Loc → IProp GF) (Pt : Prop)
    (hlent : Sl ⊢ srvFilesLent Nk Wt RowsT RowsP)
    (htor : Sl ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(□ (⌜Pt⌝ ∨ WalFs.walTornI a.dir iw))))
    (hrow : walRowUnl RowsT a iw (fun d => walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) o0)
    (ho : o0 ≤ o1) (hdrop : walRowDrop RowsT a iw Hs o0 o1) (hPd : iprop(▷ □ RowsP o0) ⊢ iprop(▷ □ RowsP o1))
    (hstep : ∀ (w : Loc) (qp : Qp), Pt → (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      Sl ∗ Wt o1 ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      WalFs.walOpenWFI walSrvP walSrvMr w a.dir iw ∗ WalFs.walPurgeW w a.dir ∗
      WalFs.walSyncedLb a.dir iw (walRestartHist Hs).length ∗ WalFs.walLenLb w a.dir iw (walRestartHist Hs).length ∗
      WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗
      Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr ⊢
      |={⊤}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Post w ∗
        (Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
          WalFs.walAreaRes a.jr)))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bp : Loc) (bdq : DFrac)
    (bb : bootstrappedBackend) (sdq : DFrac) (so : Option SnapC) (qp : Qp) (E : CoPset) (View : MetaCI → IProp GF)
    (RT BL : IProp GF) (ci : Loc) (γ : CINames) (P : w64 → w64 → w64 → IProp GF) (rt : w64) (R : IProp GF)
    (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask)
    (hF : cfg.ForceNewCluster' = false) (hU : cfg.UnsafeNoFsync' = false) (hD : a.dir = cfg.DedicatedWALDir')
    (hN : a.dir ≠ []) (hA : WalFs.InArea a.r a.dir go!"wal") (hC : cleanAbsPath a.r)
    (hP : Fs.PathFits a.dir)
    (hci : bb.ci' = interface.mkOk (go.GoType.PointerType consistentIndex.ty) #ci)
    :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        bp ↦{bdq} bb ∗ snapOptCC bb.snapshot' sdq so ∗ walFilesH a ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(□ (⌜∀ d : WalDur, (walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) →
            some (snapPairOf (so.map SnapC.model)) = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨
          WalFs.walTornI a.dir iw))) ∗
        Wt o0 ∗ Sl ∗
        walAreaHeld a qp ∗ isMetaBackend bb.be' E View RT BL ∗ RT ∗
        □ (|={⊤,E}=> ∃ m : MetaCI, View m ∗ ⌜uint.nat m.1 ≤ uint.nat σ.hs.Commit'⌝ ∗ (View m ={E,⊤}=∗ True)) ∗
        isCI ci γ P ∗ ciRaftTerm γ rt ∗
        (∀ k : w64, ∀ t : w64, RT -∗ (⌜k = W64 0⌝ ∨ □ P k t rt) -∗
          |={⊤}=> ((⌜k = W64 0⌝ ∨ □ P k t (rtMax rt σ.hs.Term')) ∗ RT ∗ R)) }}
      (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bp))
    {{ (bw w hp : Loc) (esl : GoSlice) (mp : Loc), RET (PairV #bw #(GoInterface.nil));
        bw ↦ bootstrappedWAL.mk cfg.Logger' true w hp esl bb.snapshot' mp ∗ bp ↦{bdq} bb ∗
        snapOptCC bb.snapshot' sdq so ∗ RT ∗ ciRaftTerm γ (rtMax rt σ.hs.Term') ∗ R ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
         WalFs.walAreaRes a.jr)) ∗
        mp ↦ snapshotMetadata.mk id cid ∗ hsOpt hp σ.hs ∗
        ∃ (σr : StorContents) (esL : List Loc), walSrvP.hsIn hp σr.hs ∗ esl ↦*□ esL ∗
          WalFs.walEntsIn walSrvP esL σr.ents ∗
          ⌜σr.hs = σ.hs ∧ σr.ents.map walEntUnwrap = σ.ents⌝ ∗
          ⌜∃ d : WalDur, (walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) ∧
            WalEnc.walReadAllOk (d.H.map WalOpG.toM) d.cut (snapPairOf (so.map SnapC.model)) σr⌝ ∗
          Post w }} := by
  wp_start as ⟨#Hlg, Hbp, Hsnap, Hfh, #Hor, Hw, #HSl, Hheld, #Hbe, HRT, #Hacc, #HisCI, Hrt, HPm⟩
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
  wp_apply (openWALFromSnapshot.wp_filesLentG hWALDir hFatal hInfo hErr hGI hGT hOpen hReadAll hClose hRepair
      hRepairH hDrop hUnm Nk Wt RowsT RowsP Sl a id cid iw σ Hs o0 o1 Post Pt hlent htor hrow ho hdrop hPd hstep
      cfg bb.snapshot' sdq so qp hNk hU hD hN hA hC hP)
    $$ [Hsnap Hfh Hw Hheld]
    as %w %hp %esl %sp' %mp ⟨%Hsp, Hsnap, Harea, Hmp, %σr, %esL, #Hhs, #Hesl, Hents, %hrd0, Hh⟩
  · iframe Hlg Hsnap Hfh Hw Hheld Hor HSl
  subst Hsp
  have hrd : σr.hs = σ.hs ∧ σr.ents.map walEntUnwrap = σ.ents := by
    obtain ⟨d, hd, hra⟩ := hrd0
    exact walReopenRead_eq hd.1 hra
  ihave #Hst : hsOpt hp σ.hs $$ []
  · rw [← hrd.1]
    iapply walHsIn_hsOptG
    iexact Hhs
  (try wp_auto)
  -- `bwal.catchUpWithBackend(cfg, be.be)`: the backend is not ahead of the read
  wp_apply (bootstrappedWAL.catchUpWithBackend.spec_le hCU a inj cfg «$r0_ptr» (bootstrappedWAL.mk cfg.Logger' true w hp esl bb.snapshot' mp) σ.hs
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
  wp_apply (hIDStrP _ (DFrac.own 1) cid) $$ [MclusterID] as %s1 ⟨MclusterID, -⟩
  · iframe MclusterID
  wp_apply hStr as %f1 -
  try (· iframe #)
  try wp_auto
  wp_apply (hIDStrP _ (DFrac.own 1) id) $$ [MnodeID] as %s2 ⟨MnodeID, -⟩
  · iframe MnodeID
  wp_apply hStr as %f2 -
  try (· iframe #)
  try wp_auto
  wp_apply (getCommit_hsOptG hGCh hp σ.hs) $$ []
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
  wp_apply (getTerm_hsOptG hGTh hp σ.hs) $$ []
  · iexact Hst
  try wp_auto
  rw [hci]
  try wp_auto
  wp_apply (hSRT ci γ P rt σ.hs.Term' iprop(RT ∗ R)) $$ [Hrt HPm HRT] as ⟨Hrt, HRT, HR⟩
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
  ihave Hmp : (mp ↦ snapshotMetadata.mk id cid : IProp GF) $$ [MnodeID MclusterID]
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
  iframe Hesl Hents Hh
  simp only [walSrvP]
  iframe Hhs
  isplitr
  · ipureintro; exact hrd
  ipureintro; exact hrd0


/-- `htor` at `Pt := True`: the callers that need nothing of the incarnation. -/
theorem walTornTrue_of (Sl : IProp GF) (a : WalA GF) (iw : Nat) :
    Sl ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(□ (⌜True⌝ ∨ WalFs.walTornI a.dir iw))) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro -
  iintro !>
  ileft; ipureintro; trivial

open go_etcd_io.etcd.server.v3.etcdserver.cindex in
/-- **On a torn incarnation `bootstrapWALFromSnapshot` does not return** (hNS H7 vse-wo, the `(false, nil)` half of
`bootFirstG.haveTorn.law`; ledger 2026-12-09): `bootstrapWALFromSnapshot.wp_filesLentG` at `Pt := False`, the lent
facts `Sl` giving `walTornI a.dir iw` (`htorn`). Every `ReadAll` of the incarnation fails (R1: `WAL.ReadAll.spec`'s
success gives `Pt`), the one after `Repair` too (the token is persistent and `Repair` keeps the incarnation), so
`openWALFromSnapshot` `Fatal`s. The post is `bootFirstG.haveTorn.law`'s. -/
theorem bootstrapWALFromSnapshot.wp_tornLentG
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
    (hCU : bootstrappedWAL.catchUpWithBackend.spec (GF := GF) (hG := hG))
    (hIDStrP : types.ID.String_ptr.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hGCh : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG))
    (hGTh : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG))
    (hSRT : consistentIndex.SetRaftTerm.spec (GF := GF) (hG := hG))
    [inj : go.BasicIntoValInj] {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace)
    (Wt RowsT RowsP : Ph → IProp GF) (Sl : IProp GF) [Persistent Sl] (a : WalA GF) (id cid : w64) (iw : Nat)
    (σ : StorContents) (Hs : WalHist) (o0 o1 : Ph)
    (hlent : Sl ⊢ srvFilesLent Nk Wt RowsT RowsP)
    (hrow : walRowUnl RowsT a iw (fun d => walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) o0)
    (ho : o0 ≤ o1) (hdrop : walRowDrop RowsT a iw Hs o0 o1) (hPd : iprop(▷ □ RowsP o0) ⊢ iprop(▷ □ RowsP o1))
    (htorn : Sl ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(WalFs.walTornI a.dir iw)))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bp : Loc) (bdq : DFrac)
    (bb : bootstrappedBackend) (sdq : DFrac) (so : Option SnapC) (qp : Qp) (E : CoPset) (View : MetaCI → IProp GF)
    (RT BL : IProp GF) (ci : Loc) (γ : CINames) (P : w64 → w64 → w64 → IProp GF) (rt : w64) (R : IProp GF)
    (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask)
    (hF : cfg.ForceNewCluster' = false) (hU : cfg.UnsafeNoFsync' = false) (hD : a.dir = cfg.DedicatedWALDir')
    (hN : a.dir ≠ []) (hA : WalFs.InArea a.r a.dir go!"wal") (hC : cleanAbsPath a.r)
    (hP : Fs.PathFits a.dir)
    (hci : bb.ci' = interface.mkOk (go.GoType.PointerType consistentIndex.ty) #ci)
    :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        bp ↦{bdq} bb ∗ snapOptCC bb.snapshot' sdq so ∗ walFilesH a ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(□ (⌜∀ d : WalDur, (walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) →
            some (snapPairOf (so.map SnapC.model)) = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨
          WalFs.walTornI a.dir iw))) ∗
        Wt o0 ∗ Sl ∗
        walAreaHeld a qp ∗ isMetaBackend bb.be' E View RT BL ∗ RT ∗
        □ (|={⊤,E}=> ∃ m : MetaCI, View m ∗ ⌜uint.nat m.1 ≤ uint.nat σ.hs.Commit'⌝ ∗ (View m ={E,⊤}=∗ True)) ∗
        isCI ci γ P ∗ ciRaftTerm γ rt ∗
        (∀ k : w64, ∀ t : w64, RT -∗ (⌜k = W64 0⌝ ∨ □ P k t rt) -∗
          |={⊤}=> ((⌜k = W64 0⌝ ∨ □ P k t (rtMax rt σ.hs.Term')) ∗ RT ∗ R)) }}
      (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bp))
    {{ (bw : Loc) (err : GoInterface), RET (PairV #bw #err); False }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  have htor : Sl ⊢ iprop(□ (⌜False⌝ ∨ WalFs.walTornI a.dir iw)) := by
    iintro #HSl
    iintro !>
    iright
    iapply htorn
    iexact HSl
  iintro %Φ Hpre HΦ
  wp_apply (bootstrapWALFromSnapshot.wp_filesLentG hWALDir hFatal hInfo hErr hGI hGT hOpen hReadAll hClose hRepair
      hRepairH hDrop hUnm hCU hIDStrP hStr hU64 hGCh hGTh hSRT Nk Wt RowsT RowsP Sl a id cid iw σ Hs o0 o1
      (fun _ => iprop(False)) False hlent htor hrow ho hdrop hPd (fun _ _ h => h.elim) cfg bp bdq bb sdq so qp E
      View RT BL ci γ P rt R hNk hF hU hD hN hA hC hP hci)
    $$ [Hpre] as %bw %w %hp %esl %mp ⟨-, -, -, -, -, -, -, -, -, %σr, %esL, -, -, -, -, -, Hf⟩
  · iexact Hpre
  iexfalso
  iexact Hf

end lent

end EtcdGrove
end Perennial
