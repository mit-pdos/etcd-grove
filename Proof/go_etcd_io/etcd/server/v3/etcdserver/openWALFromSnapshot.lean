/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/openWALFromSnapshot.lean` (bootstrap restart S2, 2026-11-30).
Over the WAL's specs at the area's instances (`Open`, `ReadAll`, `Close`, `Repair`, `RecordSnapshotDrop`),
each callee's atomic update committed at once on the WAL directory the restart holds (`au_own`, `au_ownP`), and
the metadata's decoding (`unmarshalWALMetadata`, the WAL metadata codec of the etcd fork's `d60ae0595`). Lean-first.

`hReadAll` is `WAL.ReadAll.spec`, proved (its error arm gives `errIsTerm err`, which `errors.Is(err,
io.ErrUnexpectedEOF)` needs; the twin `specTerm` it once took is retired, #50 7342748408). Not linked yet: S5 links
it with `bootstrapClusterWithWAL`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.openWALFromSnapshot
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__WALDir
public import Spec.go_uber_org.zap.Logger__Fatal
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Error
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndexCC
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetTermCC
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Open
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__ReadAll
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__Close
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Repair
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__RecordSnapshotDrop
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CloseFailedRepair
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.unmarshalWALMetadata

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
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

/-- (F12 (D1)) **`ReadAll`'s post at `hard`, as one disjunction**: at `hard` only the error arm, else either. -/
theorem ite_hard_or (hard : Bool) (P Q : IProp GF) :
    (if hard then P else (P ∨ Q)) ⊢ P ∨ (⌜hard = false⌝ ∗ Q) := by
  cases hard
  · simp only [Bool.false_eq_true, ite_false]
    iintro (H | H)
    · ileft; iexact H
    · iright; isplitr
      · ipureintro; first | rfl | trivial
      iexact H
  · simp only [ite_true]
    iintro H; ileft; iexact H

/-- (F12 (D1e)) **The witness at `hard`, split for the callees**: the `hard` flag `hr` passed to `ReadAll` and `Repair`
(`true` at a hard stop, `walDecStopI`) and `ReadAll`'s `Pt` (`False` at a `Type`-0 record, `walTornI`, R1); at `hard` one
of the two excludes `ReadAll`'s success. -/
theorem openWal_hardWit [W : WalFs.WalGS GF] (hard : Bool) (dir : GoString) (i : Nat) :
    (if hard then (WalFs.walDecStopI dir i ∨ WalFs.walTornI dir i) else (True : IProp GF)) ⊢
      ∃ (hr : Bool) (Pt : Prop), ⌜hard = true → hr = true ∨ ¬ Pt⌝ ∗
        □ (if hr then WalFs.walDecStopI dir i else (True : IProp GF)) ∗ □ (⌜Pt⌝ ∨ WalFs.walTornI dir i) := by
  cases hard
  · simp only [Bool.false_eq_true, ite_false]
    iintro -
    iexists false, True
    isplitr
    · ipureintro; intro h; cases h
    isplitr
    · simp only [Bool.false_eq_true, ite_false]; imodintro; itrivial
    imodintro; ileft; ipureintro; trivial
  · simp only [ite_true]
    iintro (#Hd | #Ht)
    · iexists true, True
      isplitr
      · ipureintro; intro _; exact Or.inl rfl
      isplitr
      · simp only [ite_true]; imodintro; iexact Hd
      imodintro; ileft; ipureintro; trivial
    · iexists false, False
      isplitr
      · ipureintro; intro _; exact Or.inr id
      isplitr
      · simp only [Bool.false_eq_true, ite_false]; imodintro; itrivial
      imodintro; iright; iexact Ht

theorem openWALFromSnapshot.wp_proof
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
    (hUnm : unmarshalWALMetadata.spec (GF := GF) (hG := hG)) :
    openWALFromSnapshot.spec (GF := GF) (hG := hG) := by
  intro hard inj cfg sp dq so a id cid σ Hs qp hnf hdir hdne hia hca hpf
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  haveI := a.sat
  wp_start as ⟨#Hzap, Hsnap, Hfiles, Harea⟩
  iunfold walFilesSnapTH at Hfiles
  icases Hfiles with ⟨%i, %d, Hdisk, #Hn, Htok, Hcp1, %hf, #Hor, #Hhd⟩
  icases openWal_hardWit hard a.dir i $$ Hhd with ⟨%hr, %Pt, %hhr, #Hhw, #Hpt⟩
  obtain ⟨hf, hcut0⟩ := hf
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
  -- the loop: `Open`, `ReadAll`, and on a failed read `Close`, `Repair` once
  ihave Hinv : (∃ (rp : Bool) (d0 : WalDur), "repaired" ∷ repaired_ptr ↦ rp ∗
      "Hdisk" ∷ WalFs.walDiskAtI a.dir i d0 ∗ "%hf0" ∷ ⌜walFilesFactsC id cid σ Hs d0 ∧ d0.H = d.H ∧ d0.cut = d.cut ∧ d0.pur = d.pur⌝ ∗
      "Htok" ∷ WalFs.walUnlockedTok ∗ "Hcp" ∷ Fs.osCallPerm (Fs.callKey a.R a.r) 1 : IProp GF)
    $$ [repaired Hdisk Htok Hcp]
  · iexists false, d
    iframe
    ipureintro; exact ⟨hf, rfl, rfl, rfl⟩
  wp_for Hinv
  wp_apply hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' hwd $$ [] as -
  · iframe #
  rw [← hdir]
  iunfold WalFs.walDiskAtI at Hdisk
  let fo : Option WalDur → Option WalDur :=
    fun o => o.map (fun d => { d with unl := max d.unl (walOpenPos (d.H.map WalOpG.toM) (snapPairOf (so.map SnapC.model)).1) })
  ihave Hau := au_own (WalFs.walDirIsI a.dir i) (some d0) fo WalFs.walAuMask $$ Hdisk
  ihave Hau := au_frameComm _ _ _ (notCrashed (hC := hG.goose_localGS.goose_crashGS)) _ $$ Hau
  wp_apply (hOpen cfg.Logger' a.R a.jr a.r a.dir go!"wal" walsnap_ptr (snapPairOf (so.map SnapC.model)) qp
      (fun o => iprop(⌜o = some d0⌝ ∗ WalFs.walDirIsI a.dir i (fo (some d0)))) i hia hnm hca hpf)
    $$ [Hpath Hres Hcp Htok Hau] as %w %err ⟨Hpath, Hres, %o, ⟨%ho, Hdisk⟩, Ho⟩
  · iframe; iframe #
  icases Ho with (⟨%hne, #Hrd1, Htok, Hcp⟩ | ⟨%heq, -, Hop, Hcp⟩)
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
  have hro : walCommitMono (d0.H.map WalOpG.toM) := by
    obtain ⟨⟨h1, -, -, h4, -, -, -, -⟩, -, -⟩ := hf0
    refine walCommitMono_of_mapE walEntUnwrap ?_
    rw [← h1] at h4; exact h4
  let d1 : WalDur := { d0 with unl := max d0.unl (walOpenPos (d0.H.map WalOpG.toM) (snapPairOf (so.map SnapC.model)).1) }
  have hfo : fo (some d0) = some d1 := rfl
  rw [hfo]
  ihave Hdisk : WalFs.walDiskAtI a.dir i d1 $$ [Hdisk]
  · iunfold WalFs.walDiskAtI; iexact Hdisk
  have hHc : d1.H = d.H ∧ d1.cut = d.cut := ⟨hf0.2.1, hf0.2.2.1⟩
  have hHp : d1.pur = d.pur := hf0.2.2.2
  ihave #Hor1 : (⌜some (snapPairOf (so.map SnapC.model)) = walNewestPair (walValidSnaps (d1.H.map WalOpG.toM) d1.cut)⌝ ∨
      WalFs.walTornI a.dir i : IProp GF) $$ []
  · rw [hHc.1, hHc.2]; iexact Hor
  -- `ReadAll`'s update raises `unl` to the position `Open`'s already raised it to: `d1` is fixed
  have hfix : ({ d1 with unl := max d1.unl (walOpenPos (d1.H.map WalOpG.toM) (snapPairOf (so.map SnapC.model)).1) } :
      WalDur) = d1 := by
    simp only [d1, Nat.max_assoc, Nat.max_self]
  ihave Hau := au_ownPorPfix (WalFs.walDiskAtI a.dir i)
    (fun d => walCommitMono (d.H.map WalOpG.toM))
    (fun d => some (snapPairOf (so.map SnapC.model)) = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut))
    (fun _ => WalFs.walTornI a.dir i)
    d1 hro (fun d => { d with unl := max d.unl (walOpenPos (d.H.map WalOpG.toM) (snapPairOf (so.map SnapC.model)).1) })
    hfix WalFs.walAuMask $$ [Hdisk]
  · isplitr
    · imodintro; iexact Hor1
    iexact Hdisk
  ihave Hau := au_frameComm _ _ _ (notCrashed (hC := hG.goose_localGS.goose_crashGS)) _ $$ Hau
  wp_apply (hReadAll hr a.R a.jr a.r a.dir go!"wal" w (snapPairOf (so.map SnapC.model)) qp (Qp.half 1)
      (fun d => iprop(⌜d = d1⌝ ∗ WalFs.walDiskAtI a.dir i d1)) i Pt hia hca)
    $$ [Hpath Hcp Hop Hau] as %mdp %hp %sl %err2 ⟨Hpath, Hcp, %d2, ⟨%hd2, Hdisk⟩, Hr⟩
  · iframe; iframe #
  -- (F12 (D1)) at `hard` only the error arm: `Fatal` below, or `Repair` (at `false`) and the next `ReadAll`'s failure
  ihave Hr := ite_hard_or hr _ _ $$ Hr
  icases Hr with (⟨%hne2, Hfail, #Hterm, #Hrd2⟩ | ⟨%hhf, %heq2, %hpt, %σr, %esL, %hrd, Hhs, #Hsl, Hents, #Hmd, Hwfd, #Hn2, Hsy,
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
    iunfold WalFs.walDiskAtI at Hdisk
    ihave Hau := au_own (WalFs.walDirIsI a.dir i) (some d1) (fun x => x) WalFs.walAuMask $$ Hdisk
    ihave Hau := au_frameComm _ _ _ (notCrashed (hC := hG.goose_localGS.goose_crashGS)) _ $$ Hau
    wp_apply (hRepair hr cfg.Logger' a.R a.jr a.r a.dir go!"wal" qp
        (fun o => iprop(⌜o = some d1⌝ ∗ WalFs.walDirIsI a.dir i (some d1))) i hia hnm hca hpf)
      $$ [Hpath Hres Hcp Htok Hau] as %brep ⟨Hpath, Hres, Hcp, Htok, ⟨%o2, ⟨%ho2, Hdisk⟩⟩, -⟩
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
    ihave Hdisk : WalFs.walDiskAtI a.dir i d1 $$ [Hdisk]
    · iunfold WalFs.walDiskAtI; iexact Hdisk
    iframe
    iexists true, d1
    isplitl [repaired]
    · iexact repaired
    isplitl [Hdisk]
    · iexact Hdisk
    iframe
    ipureintro; exact hf0
  -- `ReadAll` succeeded (so not `hard`): `RecordSnapshotDrop`, then the metadata
  subst hhf
  have hhd : hard = false := by
    cases hard
    · rfl
    · rcases hhr rfl with h | h
      · cases h
      · exact absurd hpt h
  subst hhd
  simp only [Bool.false_eq_true, ite_false]
  subst heq2
  subst hd2
  wp_auto
  obtain ⟨pd, hpd⟩ : ∃ pd, walPendDrop (d1.H.map WalOpG.toM) = pd := ⟨_, rfl⟩
  rw [hpd]
  let fd : WalDur → WalDur := fun d => { d with H := d.H ++ walDropOps pd }
  ihave Hau := au_ownP (WalFs.walDiskAtI a.dir i) (fun d => d.sized = d1.sized) d1 rfl fd
    WalFs.walAuMask $$ Hdisk
  ihave Hau := au_frameComm _ _ _ (notCrashed (hC := hG.goose_localGS.goose_crashGS)) _ $$ Hau
  wp_apply (hDrop a.R a.jr a.r w a.dir i pd d1.sized
      (fun d => iprop(⌜d = d1⌝ ∗ WalFs.walDiskAtI a.dir i (fd d1)))) $$ [Hwfd Hau] as %err3 Hdr
  · iframe; iframe #
  icases Hdr with (⟨%he3, Hwfi, %d3, ⟨%hd3, Hdisk⟩, Hlb⟩ | ⟨%hne3, #Hrd3, -⟩)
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
  subst hd3
  wp_auto
  -- `unmarshalWALMetadata(wmetadata)`: the files' metadata is `walMetaEnc id cid`
  have hmd : d1.metadata = walMetaEnc id cid := hf0.1.2.2.2.2.2.1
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
  iunfold walReopened
  iexists i, d1, fd d1
  iframe
  simp only [fd]
  isplitr
  · iexact Hn
  cases pd with
  | none =>
    simp only [walDropOps, List.append_nil]
    iframe
    isplitr
    · iexact Harea
    isplitr
    · ipureintro
      exact ⟨hf0.1, by simp [hpd], trivial, trivial, trivial, trivial, hrd, hHc.2.trans hcut0.1, hHp.trans hcut0.2⟩
    iexact Hor1
  | some hs =>
    simp only [walDropOps, List.length_append, List.length_singleton]
    icases Hlb with ⟨Hsy1, Hlen1⟩
    iframe
    isplitr
    · iexact Harea
    isplitr
    · ipureintro
      exact ⟨hf0.1, by simp [hpd], trivial, trivial, trivial, trivial, hrd, hHc.2.trans hcut0.1, hHp.trans hcut0.2⟩
    iexact Hor1

end proof

end EtcdGrove
end Perennial
