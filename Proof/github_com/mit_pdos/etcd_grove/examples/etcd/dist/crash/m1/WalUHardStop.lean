/- Lean-first (no Rocq counterpart).

**`bootstrapWALFromSnapshot` at a hard-stop tail does not return (`WalU.openHardStop.law`, W02 `ohs`)** (I-W, I-F;
`bootstrap.go:111`, `:840-869`).

Proves `openHardStop.law` over the lent WAL rows (`WalUHardLent.hardLent`, `hardRows_unl` at `walNoWriteD`),
using `walHardStopBU`'s `snapPairOf (so.map SnapC.model) = (W64 0, W64 0)` and `walValidSnaps_of_noWrite` to
discharge `WAL.ReadAll.spec`'s newest-snapshot-pair premise at `hard := true` with `WalFs.walDecStopI a.dir i`.
At `hard := true`, `WAL.ReadAll.spec` excludes the success arm; `openWALFromSnapshot` `Fatal`s either immediately
or after one `Repair` attempt (since `walDecStopI` is persistent).

Defs tier: every callee spec is a hypothesis. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUHardLent
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUHardVse
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalBootLent

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalU

open Iris Iris.BI Iris.ProofMode Fs go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section hardstop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [inj : go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable [walpb_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [raftpb_sem : go_etcd_io.raft.v3.raftpb.Assumptions]
include walpb_sem raftpb_sem

/-- **`w.ReadAll()` at `hard := true` over the lent rows**: twin of `wal.WAL.ReadAll.wp_filesLentT` with
`WalFs.walDecStopI a.dir iw`, returning only the error arm. -/
theorem wal_readAll_wp_filesLentH
    (hRA : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.ReadAll.spec (GF := GF) walSrvP walSrvMr)
    {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (a : WalA GF) (iw : Nat) (P : WalDur → Prop) (nm : GoString) (w : Loc) (s : w64 × w64)
    (qp qc : Qp) (o : Ph)
    (hia : WalFs.InArea a.r a.dir nm) (hca : cleanAbsPath a.r) (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask)
    (hrow : walRowUnl RowsT a iw P o) (hP : ∀ d, P d → walCommitMono (d.H.map WalOpG.toM)) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
        WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
        Fs.osCallPerm (Fs.callKey a.R a.r) qc ∗ WalFs.walOpeningF w a.dir s iw ∗
        □ (⌜∀ d, P d → some s = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨ WalFs.walTornI a.dir iw) ∗
        WalFs.walDecStopI a.dir iw ∗ Wt o ∗ srvFilesLent Nk Wt RowsT RowsP }}
      (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"ReadAll"))
        (Val #()))
    {{ (mdp : GoSlice) (hp : Loc) (sl : GoSlice) (err : GoInterface),
        RET (PairV (PairV (PairV #mdp #hp) #sl) #err);
        Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ Fs.osCallPerm (Fs.callKey a.R a.r) qc ∗ Wt o ∗
        ∃ d : WalDur, ⌜P d⌝ ∗
          ⌜err ≠ GoInterface.nil⌝ ∗ WalFs.walReadFailedF walSrvMr w a.dir ∗ errIsTerm err ∗
          errReadable err }}) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hao, Hpath, Hcp, Hop, #Hs, #Hds, Hw, #Hlent⟩ HΦ
  ihave Hau := walRowUnl_auNcRead Nk Wt RowsT RowsP a iw P o s hNk hrow hP $$ Hlent Hs Hw
  ihave Hhd : (if true = true then WalFs.walDecStopI a.dir iw else (True : IProp GF)) $$ []
  · isimp only [↓reduceIte]; iexact Hds
  ihave Hpt : (⌜True⌝ ∨ WalFs.walTornI a.dir iw : IProp GF) $$ []
  · ileft; ipureintro; trivial
  wp_apply (hRA true a.R a.jr a.r a.dir nm w s qp qc (fun d => iprop(⌜P d⌝ ∗ Wt o)) iw True hia hca)
    $$ [Hpath Hcp Hop Hau Hhd Hpt] as %mdp %hp %sl %err ⟨Hpath, Hcp, %d, ⟨%hd, Hw⟩, Hr⟩
  · iframe; iframe #
  try isimp only [↓reduceIte] at Hr
  iapply HΦ
  iframe Hpath Hcp Hw
  iexists d
  isplitr
  · ipureintro; exact hd
  iexact Hr

/-- **`openWALFromSnapshot(cfg, snapshot)` at a hard-stop tail over the lent rows does not return**. -/
theorem openWALFromSnapshot.wp_proofHardStopLent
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
    {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace)
    (Wt RowsT RowsP : Ph → IProp GF) (Sl : IProp GF) [Persistent Sl] (a : WalA GF) (iw : Nat)
    (P : WalDur → Prop) (o0 : Ph)
    (hlent : Sl ⊢ srvFilesLent Nk Wt RowsT RowsP)
    (hPm : ∀ d, P d → walCommitMono (d.H.map WalOpG.toM)) (hrow : walRowUnl RowsT a iw P o0)
    (hds : Sl ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(WalFs.walDecStopI a.dir iw)))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (sp : Loc) (dq : DFrac) (so : Option SnapC) (qp : Qp)
    (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask)
    (hnf : cfg.UnsafeNoFsync' = false) (hdir : a.dir = cfg.DedicatedWALDir') (hdne : a.dir ≠ [])
    (hia : WalFs.InArea a.r a.dir go!"wal") (hca : cleanAbsPath a.r) (hpf : Fs.PathFits a.dir) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        snapOptCC sp dq so ∗ walFilesH a ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(□ (⌜∀ d : WalDur, P d →
            some (snapPairOf (so.map SnapC.model)) = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨
          WalFs.walTornI a.dir iw))) ∗
        Wt o0 ∗ Sl ∗ walAreaHeld a qp }}
      (App (App (Val (@! openWALFromSnapshot)) (Val #cfg)) (Val #sp))
    {{ (w hp : Loc) (esl : GoSlice) (sp' mp : Loc),
        RET (PairV (PairV (PairV (PairV #w #hp) #esl) #sp') #mp); False }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  haveI := a.sat
  wp_start as ⟨#Hzap, Hsnap, Hfh, #Hor, Hw, #HSl, Harea⟩
  ihave #Hlent := hlent $$ HSl
  ihave #Hds := hds $$ HSl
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
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(|={⊤}=> ⌜v = executeVal⌝ ∗ snapshot_ptr ↦ sp ∗ snapOptCC sp dq so ∗
      walSnapIdTerm (GF := GF) walsnap_ptr (snapPairOf (so.map SnapC.model))))) $$ [snapshot Hsnap walsnap]
  · rcases so with _ | sn
    · iunfold snapOptCC at Hsnap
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
      P go!"wal" walsnap_ptr
      (snapPairOf (so.map SnapC.model)) qp o0 hia hnm hca hpf hNk hrow)
    $$ [Hpath Hres Hcp Htok Hw] as %w %err ⟨Hpath, Hres, Hw, %x, %hx, Ho⟩
  · iframe; iframe #
  icases Ho with (⟨%hne, #Hrd1, Htok, Hcp⟩ | ⟨%heq, -, Hop, Hcp⟩)
  · obtain ⟨ti, rfl⟩ : ∃ ti, err = GoInterface.ok ti := by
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
  wp_apply (wal_readAll_wp_filesLentH hReadAll Nk Wt RowsT RowsP a iw
      P go!"wal" w
      (snapPairOf (so.map SnapC.model)) qp (Qp.half 1) o0 hia hca hNk hrow
      hPm)
    $$ [Hpath Hcp Hop Hw] as %mdp %hp %sl %err2 ⟨Hpath, Hcp, Hw, %d2, %hd2, %hne2, Hfail, #Hterm, #Hrd2⟩
  · iframe; iframe #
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
  · wp_auto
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
  iunfold errIsTerm at Hterm
  ihave #Hq := Hterm $$ %(interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xU)
    %(fun tii h => by cases h; exact ⟨_, _, rfl, rfl⟩)
  wp_apply Hq as %bis -
  cases bis
  · wp_auto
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
  wp_apply hWALDir cfg_ptr DFrac.discard a.dir hdne $$ [] as -
  · iframe #
  icases Hc with (⟨Htok, Hc2⟩ | ⟨%hcne, Hleft⟩)
  rotate_left
  · wp_apply (wal.Repair.wp_afterCloseFailed hRepairH cfg.Logger' a.dir hpf) $$ Hwpkg Hzap Hosi Hleft [Hcp]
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
      iw P go!"wal" qp o0
      hia hnm hca hpf hNk hrow)
    $$ [Hpath Hres Hcp Htok Hw] as %brep ⟨Hpath, Hres, Hcp, Htok, Hw, %-⟩
  · iframe; iframe #
  cases brep
  · wp_auto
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

/-- **`bootstrapWALFromSnapshot(cfg, bp)` at a hard-stop tail over the lent rows does not return**. -/
theorem bootstrapWALFromSnapshot.wp_proofHardStopLent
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
    {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace)
    (Wt RowsT RowsP : Ph → IProp GF) (Sl : IProp GF) [Persistent Sl] (a : WalA GF) (iw : Nat)
    (P : WalDur → Prop) (o0 : Ph)
    (hlent : Sl ⊢ srvFilesLent Nk Wt RowsT RowsP)
    (hPm : ∀ d, P d → walCommitMono (d.H.map WalOpG.toM)) (hrow : walRowUnl RowsT a iw P o0)
    (hds : Sl ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(WalFs.walDecStopI a.dir iw)))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bp : Loc) (bdq : DFrac)
    (bb : bootstrappedBackend) (sdq : DFrac) (so : Option SnapC) (qp : Qp)
    (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask)
    (hU : cfg.UnsafeNoFsync' = false) (hD : a.dir = cfg.DedicatedWALDir')
    (hN : a.dir ≠ []) (hA : WalFs.InArea a.r a.dir go!"wal") (hC : cleanAbsPath a.r)
    (hP : Fs.PathFits a.dir) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        bp ↦{bdq} bb ∗ snapOptCC bb.snapshot' sdq so ∗ walFilesH a ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(□ (⌜∀ d : WalDur, P d →
            some (snapPairOf (so.map SnapC.model)) = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨
          WalFs.walTornI a.dir iw))) ∗
        Wt o0 ∗ Sl ∗ walAreaHeld a qp }}
      (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bp))
    {{ (bw : Loc) (err : GoInterface), RET (PairV #bw #err); False }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  wp_start as ⟨#Hlg, Hbp, Hsnap, Hfh, #Hor, Hw, #HSl, Hheld⟩
  ihave #Hrpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_auto
  icases typedPointsto_not_null_dup _ _ _ $$ Hbp with ⟨Hbp, %Hbpnn⟩
  iStructNamedPrefix Hbp "B"
  (try wp_auto)
  wp_apply (openWALFromSnapshot.wp_proofHardStopLent hWALDir hFatal hInfo hErr hGI hGT hOpen hReadAll hClose hRepair
      hRepairH Nk Wt RowsT RowsP Sl a iw P o0 hlent hPm hrow hds cfg bb.snapshot' sdq so qp hNk hU hD hN hA hC hP)
    $$ [Hsnap Hfh Hw Hheld]
    as %w %hp %esl %sp' %mp Hf
  · iframe Hlg Hsnap Hfh Hw Hheld Hor HSl
  iexfalso
  iexact Hf

/-- **Discharges `WalU.openHardStop.law` (`ohs`)**: at a hard-stop tail (`walHardStopBU`), `snapPairOf` is `(0, 0)`
which matches `walNewestPair (walValidSnaps _ _) = some (0, 0)` on `walNoWriteD` (`walValidSnaps_of_noWrite`). -/
theorem walU_openHardStop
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
    (ℓ : WalLoc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    openHardStop.law (GF := GF) ℓ cfg := by
  intro hdir hU γw bkl
  iintro %Φ ⟨#Hpkg, #Hlg, Hh⟩ HΦ
  iunfold walHardStopBU at Hh
  icases Hh with ⟨Hh, Hbk⟩
  iunfold walHardStopU at Hh
  icases Hh with ⟨%a, %i, %m, %x, %hp, #Hsi, #Hai, Hak, Hpin, Hhd, #Hds⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  have hd : a.dir = ℓ.dir := hp.1.1
  have hD : a.dir = cfg.DedicatedWALDir' := hd.trans hdir.symm
  icases Robust.walAreaFreshAK_split a _ $$ Hak with ⟨Hfh, Hheld, -⟩
  icases walAreaHeld_facts a 1 $$ Hheld with ⟨Hheld, %hfa⟩
  obtain ⟨hia, hca, hP⟩ := hfa
  have hN : a.dir ≠ [] := by
    obtain ⟨-, hd'⟩ := hia
    intro h
    rw [hd'] at h
    first
      | simp at h
      | (have := congrArg List.length h; simp at this)
  ihave #Hlent := hardLent a γw i m x $$ Hsi
  ihave Hw : hardWt (GF := GF) γw i m x .handle $$ [Hpin Hhd]
  · iunfold hardWt
    iframe Hpin Hhd
  icases Hbk with ⟨%bdq, %bb, %sdq, %so, Hbp, Hsnap, %hsp⟩
  wp_apply (bootstrapWALFromSnapshot.wp_proofHardStopLent hWALDir hFatal hInfo hErr hGI hGT hOpen hReadAll hClose
      hRepair hRepairH
      walStoreUN (hardWt (GF := GF) γw i m x) (hardRows a γw i m x) hardRowsP
      iprop(srvFilesLent walStoreUN (hardWt (GF := GF) γw i m x) (hardRows a γw i m x) hardRowsP ∗
        WalFs.walDecStopI a.dir i)
      a i walNoWriteD .handle
      (by iintro ⟨#H, -⟩; iexact H)
      (fun _ h => walCommitMono_of_noWrite h)
      (hardRows_unl a γw i m x .handle)
      (by iintro ⟨-, #H⟩; iexact H)
      cfg bkl bdq bb sdq so 1 walStoreUN_sub_walAuMask hU hD hN hia hca hP)
    $$ [Hbp Hsnap Hfh Hw Hheld] as %bw %err Hf
  · iframe; iframe #
    iintro !>; ileft; ipureintro
    intro d hnw
    rw [hsp, walValidSnaps_of_noWrite hnw]
    rfl
  iexfalso
  iexact Hf

end hardstop

end WalU
end Skel
end etcd_dist
end EtcdGrove
end Perennial
