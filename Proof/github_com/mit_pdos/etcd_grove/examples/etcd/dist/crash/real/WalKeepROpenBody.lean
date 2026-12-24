/- Lean-first (no Rocq counterpart).

**`openWALFromSnapshot` over the restart store** (raftcrash piece 4, the open's step 4; ledger 2026-12-12, piece 4
amendments 3-5; I-W). The body of `openWALFromSnapshot.wp_filesLent` (`etcdserver/RestartWalBootLent.lean`) re-proved
with the restart store's per-call instance (`storeR_filesLent`, `WalKeepROpen.lean`) in place of the server rows' lens:
the same lent forms of `Open`, `ReadAll`, `Repair` and `RecordSnapshotDrop` at the store's rows (`storeRowsTR`,
lenses `storeRowsTR_unl`/`storeRowsTR_drop`), then the store's handle step (`storeR_handleStep`) in place of
`walHandleStepLent`. Each WAL call is an atomic update on `storeInvR`; between calls the store is closed, dropped, then
open (coordinator's route ruling, 2026-12-12). The text is a copy of `wp_filesLent`'s, the rows' names substituted.

Defs tier: every callee spec, and the handle-step law, a hypothesis. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepROpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalBootLent

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalKeepR

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open WalU (auxOf HandV)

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

/-- **`openWALFromSnapshot(cfg, snapshot)` over the restart store** (I-W; the open's step 4): the store's invariant
and its record of the history at rest `Hs0`, the code's witness at the closed phase (`storeWtR … false`: its halves
of the pin and of the abstract state), the files' code-held part (`walFilesH`), the area held, and the newest-or-torn
fact over the files' facts (`storeFactsR`, persistent). If it returns: the plain post (the snapshot argument back,
the area's pieces, the metadata record at the files' `id cid`, the read-back with `ReadAll`'s fact at a state of the
files), and the store open at the handle `h` (`storeR_handleStep`'s post: the code's pin half at `h`'s tie, its half
of the dropped state, `wal.restartOkL`). -/
theorem openWALFromSnapshot.wp_proofStoreR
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
    [inj : go.BasicIntoValInj] (a : WalA GF) (γw : GName) (cl : Cluster) (nid : w64) (sd : w64 → IProp GF)
    [∀ x, Timeless (sd x)] (i : Nat) (md : Robust.WalMeta) (Hs0 : WalHist)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (sp : Loc) (dq : DFrac) (so : Option SnapC) (qp : Qp)
    (hnf : cfg.UnsafeNoFsync' = false) (hdir : a.dir = cfg.DedicatedWALDir') (hdne : a.dir ≠ [])
    (hia : WalFs.InArea a.r a.dir go!"wal") (hca : cleanAbsPath a.r) (hpf : Fs.PathFits a.dir) (bt : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        snapOptCC sp dq so ∗ walFilesH a ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(□ (⌜∀ d : WalDur, storeFactsR md Hs0 false d →
            some (snapPairOf (so.map SnapC.model)) = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨
          WalFs.walTornI a.dir i))) ∗
        storeWtR γw i md Hs0 false ∗ storeInvR a γw cl nid sd sloc ∗ histAtR γw Hs0 ∗ walAreaHeld a qp ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(if bt then permR γw else □ WalFs.walTornI a.dir i)) }}
      (App (App (Val (@! openWALFromSnapshot)) (Val #cfg)) (Val #sp))
    {{ (w hp : Loc) (esl : GoSlice) (sp' mp : Loc),
        RET (PairV (PairV (PairV (PairV #w #hp) #esl) #sp') #mp);
        ⌜sp' = sp⌝ ∗ ⌜bt = true⌝ ∗ snapOptCC sp dq so ∗
        ⌜some (snapPairOf (so.map SnapC.model)) = walNewestPair (walValidSnaps Hs0 0)⌝ ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
         WalFs.walAreaRes a.jr)) ∗
        ∃ id cid : w64, ⌜md = walMetaEnc id cid⌝ ∗ mp ↦ snapshotMetadata.mk id cid ∗
        ∃ (σr : StorContents) (esL : List Loc), walSrvP.hsIn hp σr.hs ∗ esl ↦*□ esL ∗
          WalFs.walEntsIn walSrvP esL σr.ents ∗
          ⌜∃ d : WalDur, storeFactsR md Hs0 false d ∧
            WalEnc.walReadAllOk (d.H.map WalOpG.toM) d.cut (snapPairOf (so.map SnapC.model)) σr⌝ ∗
          (∃ (h : WalH GF) (σ : StorContents) (id cid : w64),
            ⌜h.toWalA = a ∧ h.γ.inc = i ∧ h.md = md ∧ md = walMetaEnc id cid⌝ ∗
            ghostVar (GF := GF) (auxOf γw).2.1 (1 : Qp).half ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) ∗
            walAbsU (GF := GF) γw (1 : Qp).half (wOfR md Hs0 true) ∗ wal.restartOkL cfg id cid w h σ Hs0 ∗
            ∃ γs, histGsR γw γs ∗ walHistShLbK γs (walRestartHist Hs0) ∗ walHistInvK h γs (walAbsPartK γw h.md) ∗
              (letI := h.W; WalFs.walLenLb w h.dir h.γ.inc (walRestartHist Hs0).length)) }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  haveI := a.sat
  have hrow := storeRowsTR_unl a i md Hs0 false
  wp_start as ⟨#Hzap, Hsnap, Hfh, #Hor, Hw, #Hsi, #Hhr, Harea, Hbt⟩
  ihave #Hlent := storeR_filesLentU a γw cl nid sd i md Hs0 $$ Hsi Hhr
  ihave #HlentB := storeR_filesLent a γw cl nid sd i md Hs0 $$ Hsi Hhr
  -- (WAL lead 78) `ReadAll`'s alternative: the newest snapshot with the permit held, or the torn files
  ihave #Hor2 : □ (⌜(∀ d : WalDur, storeFactsR md Hs0 false d →
      some (snapPairOf (so.map SnapC.model)) = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)) ∧
      bt = true⌝ ∨ WalFs.walTornI a.dir i) $$ [Hbt]
  · cases bt
    · isimp only [Bool.false_eq_true, ↓reduceIte] at Hbt
      icases Hbt with #Ht
      imodintro; iright; iexact Ht
    · icases Hor with (%hn | #Ht)
      · imodintro; ileft; ipureintro; exact ⟨hn, rfl⟩
      · imodintro; iright; iexact Ht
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
  -- the loop: `Open`, `ReadAll`, and on a failed read `Close`, `Repair` once; the files lent at `false`
  ihave Hinv : (∃ (rp : Bool), "repaired" ∷ repaired_ptr ↦ rp ∗ "Hw" ∷ storeWtR γw i md Hs0 false ∗
      "Htok" ∷ WalFs.walUnlockedTok ∗ "Hcp" ∷ Fs.osCallPerm (Fs.callKey a.R a.r) 1 : IProp GF)
    $$ [repaired Hw Htok Hcp]
  · iexists false
    iframe
  wp_for Hinv
  wp_apply hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' hwd $$ [] as -
  · iframe #
  rw [← hdir]
  wp_apply (wal.Open.wp_filesLent hOpen walStoreRN (fun _ : Unit => storeWtR γw i md Hs0 false) (fun _ : Unit => storeRowsTR a i md Hs0 false) (fun _ => iprop(True)) cfg.Logger' a i
      (storeFactsR md Hs0 false) go!"wal" walsnap_ptr
      (snapPairOf (so.map SnapC.model)) qp () hia hnm hca hpf walStoreRN_sub_walAuMask hrow)
    $$ [Hpath Hres Hcp Htok Hw] as %w %err ⟨Hpath, Hres, Hw, %x, %hx, Ho⟩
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
  wp_apply (wal.WAL.ReadAll.wp_filesLentT hReadAll walStoreRN (fun _ : Unit => storeWtR γw i md Hs0 false) (fun _ : Unit => storeRowsTR a i md Hs0 false) (fun _ => iprop(True)) a i
      (storeFactsR md Hs0 false) go!"wal" w
      (snapPairOf (so.map SnapC.model)) qp (Qp.half 1) ()
      ((∀ d : WalDur, storeFactsR md Hs0 false d →
        some (snapPairOf (so.map SnapC.model)) = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)) ∧
        bt = true)
      hia hca walStoreRN_sub_walAuMask hrow
      (storeFactsR_commitMono md Hs0 false))
    $$ [Hpath Hcp Hop Hw] as %mdp %hp %sl %err2 ⟨Hpath, Hcp, Hw, %d2, %hd2, Hr⟩
  · iframe; iframe #
  icases Hr with (⟨%hne2, Hfail, #Hterm, #Hrd2⟩ | ⟨%heq2, %hPt, %σr, %esL, %hrd, Hhs, #Hsl, Hents, #Hmd, Hwfd, -, Hsy,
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
    wp_apply (wal.Repair.wp_filesLent hRepair walStoreRN (fun _ : Unit => storeWtR γw i md Hs0 false) (fun _ : Unit => storeRowsTR a i md Hs0 false) (fun _ => iprop(True)) cfg.Logger' a
        i (storeFactsR md Hs0 false) go!"wal" qp ()
        hia hnm hca hpf walStoreRN_sub_walAuMask hrow)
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
  -- `ReadAll` succeeded: `RecordSnapshotDrop` (the drop phase), then the handle step, then the metadata
  subst heq2
  wp_auto
  have hd2' := hd2
  obtain ⟨σ2, id2, cid2, hmd2, hfc2, hcut2, -⟩ := hd2'
  -- the opened pair is the history at rest's newest (ledger piece 4 amendment 9)
  have hpair : some (snapPairOf (so.map SnapC.model)) = walNewestPair (walValidSnaps Hs0 0) := by
    have h1 := hPt.1 d2 hd2
    rw [hcut2] at h1
    have e : walSrvHist d2.H = Hs0 := by have := hfc2.1; simpa using this
    rw [h1, ← e]
    unfold walSrvHist
    rw [walValidSnaps_map]
  simp only [Bool.false_eq_true, ↓reduceIte] at hfc2
  have hpd : walPendDrop (d2.H.map WalOpG.toM) = walPendDrop Hs0 := by
    rw [← walPendDrop_srvHist, hfc2.1]
  obtain ⟨pd, hpd'⟩ : ∃ pd, walPendDrop (d2.H.map WalOpG.toM) = pd := ⟨_, rfl⟩
  rw [hpd'] at hpd ⊢
  -- (WAL lead 78) the read succeeded, so the code holds the permit: the drop's lens takes it
  obtain ⟨-, rfl⟩ := hPt
  isimp only [↓reduceIte] at Hbt
  wp_apply (wal.WAL.RecordSnapshotDrop.wp_filesLent hDrop walStoreRN
      (fun o => iprop(storeWtR γw i md Hs0 o ∗ permR γw)) (storeRowsTR a i md Hs0) (fun _ => iprop(True)) a
      i Hs0 w pd false true hpd (fun _ => rfl) walStoreRN_sub_walAuMask
      (storeRowsTR_drop a i md Hs0) .rfl) $$ [Hwfd Hw Hbt] as %err3 ⟨⟨Hw, Hpm⟩, Hdr⟩
  · iframe; iframe #
  icases Hdr with (⟨%he3, Hwfi, %d3, %hd3, Hlb⟩ | ⟨%hne3, #Hrd3⟩)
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
  ihave ⟨#Hsy, Hlen⟩ : (WalFs.walSyncedLb a.dir i (walRestartHist Hs0).length ∗
      WalFs.walLenLb w a.dir i (walRestartHist Hs0).length : IProp GF) $$ [Hsy Hlen Hlb]
  · cases pd with
    | none =>
      rw [walRestartHist_none hpd.symm, ← hfc2.1, walSrvHist_length]
      iframe Hsy Hlen
    | some x =>
      rw [walRestartHist_length_some hpd.symm, ← hd3, walSrvHist_length]
      iexact Hlb
  -- the handle step (`.files true → .handle`), at the next program step
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod storeR_handleStep hStep a γw cl nid sd i md Hs0 cfg w qp ⊤ CoPset.subseteq_top hdir
    $$ [Hw Hpm Hnc Hwfi Hpurge Hlen Hcp Hpath Hres] with ⟨Hnc, Hh, Hcp, Hpath, Hres⟩
  · iframe Hsi Hhr Hw Hpm Hnc Hwfi Hpurge Hsy Hlen Harea Hcp Hpath Hres
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  -- `unmarshalWALMetadata(wmetadata)`: the files' metadata is `walMetaEnc id2 cid2`
  have hmd : d2.metadata = walMetaEnc id2 cid2 := hfc2.2.2.2.2.2.1
  rw [hmd]
  wp_apply (hUnm mdp DFrac.discard id2 cid2) $$ [Hmd] as -
  · iframe; iframe #
  try wp_auto
  wp_for_post
  try wp_auto
  iapply HΦ
  iframe
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; exact hpair
  isplitr
  · ipureintro; exact hmd2
  isplitl [Hhs]
  · rw [show (walSrvP (GF := GF)).hsIn = walHsIn from rfl]
    iexact Hhs
  isplitr
  · iexact Hsl
  ipureintro
  exact ⟨d2, hd2, hrd⟩

end lent

end WalKeepR
end Skel
end etcd_dist
end EtcdGrove
end Perennial
