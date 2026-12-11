/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4's WAL restart; branch `robust-m4-wal/2026-12-09`, not for landing).**
`openWALFromSnapshot` over the restart's store: `openWALFromSnapshot.wp_filesLentG` (`WalRestartBoot.lean`) at the
store's lens (`walStoreR_lentQ`, at the witness `walRWQ`: S0 reshape R3; `walClosedRows_unlF`, `walClosedRows_drop`) and the closed→open step
(`walStoreR_handle`; the synced mark at `|o.Hs|` is the closed arm's, walarm step 1). Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartBoot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartOps

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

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

/-- **What `openWALFromSnapshot` leaves of the store** (beyond the plain post): the handle `h` chosen, the store's open
arm at `h` (its born arm lent, decision (c); (4(b), H1) the store stays at `walRepR`'s view, since catch-up's reopen may
still move the current handle: `walStoreR_settle` or the reopen pins it), code's half of the second one-shot and
(P4, coordinator-E #84 7596960459) of the pins `γk` at the dropped phase, the caller's half at the dropped abstract state, the reopened WAL's
history `walHistH` (returned to the caller, which hands it to raft: `newRaftNode`'s durability invariant), and
`wal.restartOkL` at `h`. -/
def walOpenPost (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) (o : WalRPh) (md : WalMeta) (w : Loc) : IProp GF :=
  iprop(∃ (h : WalH GF) (σ : StorContents), walHdlS γhw h ∗
    ⌜h.toWalA = a ∧ h.γ.inc = o.iw ∧ h.md = md ∧ md = walMetaEnc o.ic.1 o.ic.2 ∧ walRead o.Hs = some σ⌝ ∗
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗
    ghostVar γw (1 : Qp).half o.drop.w ∗ walHdlP γhw2 ∗ ghostVar γk (1 : Qp).half (o.iw, o.Hs, true, o.ic) ∗
    walHistH h (walRestartHist o.Hs) true ∗ srvWalKeep h ∗ wal.restartOkL cfg o.ic.1 o.ic.2 w h σ o.Hs)

/-- **The handle step for the composites** (`walStoreR_handle` at the dropped phase, in the shape
`openWALFromSnapshot.wp_filesLentG`'s `hstep` takes). (S0 reshape R3) The witness is `walRWQ`: code's `walRW` with the
run's keep slot's quarter `walHdlQ γhw`, which the step shoots. -/
theorem walStoreR_openStep (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG))
    [inj : go.BasicIntoValInj] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF)
    (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) [Timeless tok]
    (o : WalRPh) (σ : StorContents) (md : WalMeta) (c : StorContents) (H : List StorContents) (m : Nat)
    (ho : o.w = .made md (c :: H) m) (hσ : walRead o.Hs = some σ) (hrf : walReadFacts σ)
    (hdir : a.dir = cfg.DedicatedWALDir') :
    ∀ (w : Loc) (qp : Qp), (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗
      walAreaInv a) ∗ walRWQ γw γk γhw γhw2 o.drop ∗
    notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
    WalFs.walOpenWFI walSrvP walSrvMr w a.dir o.iw ∗ WalFs.walPurgeW w a.dir ∗
    WalFs.walSyncedLb a.dir o.iw (walRestartHist o.Hs).length ∗
    WalFs.walLenLb w a.dir o.iw (walRestartHist o.Hs).length ∗
    WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗
    Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr ⊢
    |={⊤}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walOpenPost cfg a X γw γk γhw γhw2 γnm γds tok o md w ∗
      (Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
        WalFs.walAreaRes a.jr)) := by
  intro w qp
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  have ho' : o.drop.w = .made md (c :: (if walNeedsDrop o.Hs then H ++ (c :: H).getLast?.toList else H)) m := by
    simp only [WalRPh.drop, ho, walAbsDrop]
    split <;> simp
  have hrf' : ∀ σ', walRead o.drop.Hs = some σ' → walReadFacts σ' := by
    intro σ' h'
    have : σ' = σ := Option.some.inj (h'.symm.trans hσ)
    subst this; exact hrf
  iintro ⟨⟨#Hst, #Hai⟩, Hw, Hnc, Hwf, Hpur, #Hsy, Hlen, #Hao, Hcp, Hpath, Hres⟩
  iunfold walRWQ at Hw
  icases Hw with ⟨Hw, Hq⟩
  imod walStoreR_handle hStep cfg a X γw γk γhw γhw2 γnm γds tok o.drop md c _ m w qp ⊤ ho' rfl CoPset.subseteq_top hdir hrf'
    $$ [Hw Hq Hnc Hwf Hpur Hlen Hcp Hpath Hres] with ⟨Hnc, %h, %σ', #HS, %hh, Hst', Hg, Hp2, Hk, HH, Hkeep, Hok, Hcp, Hpath, Hres⟩
  · iframe Hst Hai Hw Hq Hnc Hwf Hpur Hsy Hlen Hao Hcp Hpath Hres
  imodintro
  iframe Hnc Hcp Hpath Hres
  unfold walOpenPost
  iexists h, σ'
  iframe HS Hst' Hg Hp2 Hk HH Hkeep Hok
  ipureintro; exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1⟩

/-- The run's WAL keep depends only on the handle's area. -/
theorem srvWalKeep_eq (h h' : WalH GF) (e : h.toWalA = h'.toWalA) : srvWalKeep h = srvWalKeep h' := by
  cases h; cases h'
  simp only at e
  subst e
  rfl

/-- The kept files at a history the drop record leaves alone are its dropped form. -/
theorem walFilesK_false_true (a : WalA GF) (id cid : w64) (iw : Nat) (σ : StorContents) (Hs : WalHist)
    (hnd : walRestartHist Hs = Hs) : walFilesK a id cid iw σ Hs false ⊢ walFilesK a id cid iw σ Hs true := by
  unfold walFilesK
  simp only [Bool.false_eq_true, ↓reduceIte, hnd]
  exact .rfl

/-- (4(b), H1, coordinator-E #84 7595595651) **What catch-up's reopen leaves of the store** (`walOpenPost` after the
second open, bootstrap.go:812-817): the second one-shot shot at the new handle `h` (after the first at some `h0`), so
the store is at `walRep h` for good (`walStoreR_pin2`); the caller's half at the phase `o`, the reopened WAL's history,
the run's keep and `wal.restartOkL` at `h`. -/
def walOpenPost2H (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    (γw γhw γhw2 : GName) (tok : IProp GF) (o : WalRPh) (md : WalMeta) (w : Loc) : IProp GF :=
  iprop(∃ (h : WalH GF) (σ : StorContents), (∃ h0 : WalH GF, walHdlS γhw h0 ∗ walHdlS γhw2 h) ∗
    ⌜h.toWalA = a ∧ h.γ.inc = o.iw ∧ h.md = md ∧ md = walMetaEnc o.ic.1 o.ic.2 ∧ walRead o.Hs = some σ⌝ ∗
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRep h w ∗ X w)) tok ∗
    ghostVar γw (1 : Qp).half o.w ∗
    walHistH h (walRestartHist o.Hs) true ∗ srvWalKeep h ∗ wal.restartOkL cfg o.ic.1 o.ic.2 w h σ o.Hs)

/-- (4(b), H1, coordinator-E #84 7595595651; P4, 7596960459) **Catch-up's reopen's handle step** (case (B),
bootstrap.go:812-817): the twin of `walStoreR_openStep` at the witness `walRWQ2` (the first open's handle `h`, closed
by `Close(.shared)` at the phase `o2`, `o2.dr = false`): the store's open arm at `h` gives the files at `o2`'s pins
(`walRepPin`), `bootstrap.walHandleStepK.law` (reused unchanged) opens them as the new handle `h'`, and the second
one-shot is shot at `h'` with code's half, the store's quarter and the slot's quarter (`walHdl_shootQ`). The reopen's
`RecordSnapshotDrop` writes nothing (`hnd`, `catchUpRes_restartHist`). The run's keep moves from `h` to `h'` (one area). -/
theorem walStoreR_reopenStep (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG))
    [inj : go.BasicIntoValInj] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF)
    (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) [Timeless tok]
    (h : WalH GF) (ha : h.toWalA = a) (o2 : WalRPh) (σ2 : StorContents) (md : WalMeta) (c : StorContents)
    (H : List StorContents) (m : Nat)
    (ho : o2.w = .made md (c :: H) m) (hdr : o2.dr = false) (hσ : walRead o2.Hs = some σ2) (hrf : walReadFacts σ2)
    (hnd : walRestartHist o2.Hs = o2.Hs) (hdir : a.dir = cfg.DedicatedWALDir') (E : CoPset)
    (hE : (↑walStoreN : CoPset) ⊆ E) :
    ∀ (w : Loc) (qp : Qp), (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗
      walAreaInv a) ∗ walRWQ2 γw γk γhw γhw2 h o2 ∗ walHdlQ γhw2 ∗ srvWalKeep h ∗
    notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
    WalFs.walOpenWFI walSrvP walSrvMr w a.dir o2.iw ∗ WalFs.walPurgeW w a.dir ∗
    WalFs.walSyncedLb a.dir o2.iw o2.Hs.length ∗ WalFs.walLenLb w a.dir o2.iw o2.Hs.length ∗
    WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗
    Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr ⊢
    |={E}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walOpenPost2H cfg a X γw γhw γhw2 tok o2 md w ∗
      (Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
        WalFs.walAreaRes a.jr)) := by
  intro w qp
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro ⟨⟨#Hinv, #Hai⟩, Hw, Hq2, Hkeep, Hnc, Hwf, Hpur, #Hsy, Hlen, #Hao, Hcp, Hpath, Hres⟩
  iunfold walRWQ2 at Hw
  icases Hw with ⟨Hg, Hk, #HS, Hp2⟩
  ihave #Hst : walStore (L := hG.goose_localGS) walStoreN γw
    (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok $$ []
  · iexact Hinv
  unfold walStore
  dsimp only
  imod inv_acc (E := E) (N := walStoreN) hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%w', Hw', Hrep, HX⟩ | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases ghostVar_agree γw _ _ _ _ $$ Hg Hw' with %hw
  subst hw
  iunfold walRepR at Hrep
  icases Hrep with (⟨%iw, %Hs, %dr, %ic, -, -, Hq, -⟩ | ⟨%h1, Hcur, %ha1, Hrk⟩ | ⟨Hf, -⟩)
  · iexfalso; iapply walHdl_QS $$ [Hq HS]; iframe Hq HS
  rotate_left
  · iexfalso; iapply walFreshK_hdlS a γk γhw γnm γds _ h $$ [Hf HS]; iframe Hf HS
  iunfold walHdlCur at Hcur
  icases Hcur with (⟨#HS1, Hq2s⟩ | ⟨%h0, -, #HS2⟩)
  rotate_left
  · iexfalso; iapply walHdl_PS $$ [Hp2 HS2]; iframe Hp2 HS2
  icases walHdl_SS γhw h h1 (ha.trans ha1.symm) $$ [HS HS1] with %e
  · iframe HS HS1
  subst e
  iunfold walRepK at Hrk
  icases Hrk with (⟨#HS2, -⟩ | ⟨%v, Hk', Hr⟩)
  · iexfalso; iapply walHdl_PS $$ [Hp2 HS2]; iframe Hp2 HS2
  icases ghostVar_agree γk _ _ _ _ $$ Hk Hk' with %hk
  subst hk
  ihave Hr : walRepPin h (o2.iw, o2.Hs, o2.dr, o2.ic) (.made md (c :: H) m) $$ [Hr]
  · rw [← ho]; iexact Hr
  iunfold walRepPin at Hr
  icases Hr with (⟨%hdt, -⟩ | ⟨%σ, -, HK, %hp⟩)
  · exfalso; simp only [hdr] at hdt; exact Bool.false_ne_true hdt
  obtain ⟨hhmd, hmd, hm, hab⟩ := hp
  ihave HK := walFilesK_false_true h.toWalA o2.ic.1 o2.ic.2 o2.iw σ o2.Hs hnd $$ HK
  ihave HK : walFilesK a o2.ic.1 o2.ic.2 o2.iw σ o2.Hs true ∗ ⌜walRead o2.Hs = some σ⌝ $$ [HK]
  · rw [← ha]
    unfold walFilesK
    icases HK with ⟨%d, Hd, Hn, Hsd, %hf⟩
    isplitl
    · iexists d; iframe Hd Hn Hsd; ipureintro; exact hf
    ipureintro
    simp only [↓reduceIte, hnd] at hf
    exact hf.1.2.1
  icases HK with ⟨HK, %hσ'⟩
  have he : σ = σ2 := Option.some.inj (hσ'.symm.trans hσ)
  subst he
  ihave #Hsy' : WalFs.walSyncedLb a.dir o2.iw (walRestartHist o2.Hs).length $$ []
  · rw [hnd]; iexact Hsy
  ihave Hlen' : WalFs.walLenLb w a.dir o2.iw (walRestartHist o2.Hs).length $$ [Hlen]
  · rw [hnd]; iexact Hlen
  imod hStep cfg a o2.ic.1 o2.ic.2 o2.iw w σ o2.Hs qp (E \ ↑walStoreN) hdir hrf
    $$ [HK Hwf Hpur Hlen' Hcp Hpath Hres] with ⟨%h', HH, %hh, Hok, Hrest⟩
  · iframe HK Hwf Hpur Hsy' Hlen' Hao Hcp Hpath Hres
  obtain ⟨ha', hinc, hhmd'⟩ := hh
  imod walHdl_shootQ γhw2 h' $$ [Hp2 Hq2 Hq2s] with #HS'
  · iframe Hp2 Hq2 Hq2s
  have hrep : ⊢ WalFs.walSyncedLb (W := h'.W) h'.dir h'.γ.inc m -∗ walRep h' (.made md (c :: H) m) := by
    simp only [walRep]
    iintro #Hsy1
    ileft
    unfold walLentAt
    iframe Hsy1
    ipureintro
    exact ⟨hhmd'.trans hmd.symm, o2.ic.1, o2.ic.2, hmd⟩
  ihave #Hsy1 : WalFs.walSyncedLb (W := h'.W) h'.dir h'.γ.inc m $$ []
  · subst ha'
    rw [hinc, hm]
    iexact Hsy
  ihave Hrep := hrep $$ Hsy1
  imod Hclose $$ [Hw' Hrep HX] with -
  · inext; ileft; iexists o2.w
    iframe Hw' HX
    iunfold walRepR
    iright; ileft
    iexists h'
    isplitr
    · iunfold walHdlCur; iright; iexists h; iframe HS HS'
    isplitr
    · ipureintro; exact ha'
    iunfold walRepK; ileft; iframe HS'
    rw [ho]; iexact Hrep
  imodintro
  iframe Hnc Hrest
  unfold walOpenPost2H
  iexists h', σ
  isplitr
  · iexists h; iframe HS HS'
  isplitr
  · ipureintro; exact ⟨ha', hinc, hhmd'.trans hmd.symm, hmd, hσ'⟩
  iframe Hg HH Hok
  isplitr
  · iapply walStoreR_pin2 a X γw γk γhw γhw2 γnm γds tok h' h ha' $$ [Hst HS HS']
    unfold walStore; dsimp only; iframe Hst HS HS'
  rw [← srvWalKeep_eq h h' (ha.trans ha'.symm)]
  iexact Hkeep

/-- **`openWALFromSnapshot(cfg, snapshot)` over the restart's store** (B4-R's lent form generalized,
`openWALFromSnapshot.wp_filesLentG`): from the undropped closed phase `o`, the read `σ` of its history with
`walReadFacts σ`; the store ends at `walRep h` (`walOpenPost`). -/
theorem openWALFromSnapshot.wp_storeR
    (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG))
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
    [inj : go.BasicIntoValInj] (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) [Timeless tok]
    (o : WalRPh) (σ : StorContents) (md : WalMeta) (c : StorContents) (H : List StorContents) (m : Nat)
    (ho : o.w = .made md (c :: H) m) (hdr : o.dr = false) (hσ : walRead o.Hs = some σ) (hrf : walReadFacts σ)
    (hX : walDropStable X) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (sp : Loc) (dq : DFrac) (so : Option SnapC) (qp : Qp)
    (hnf : cfg.UnsafeNoFsync' = false) (hdir : a.dir = cfg.DedicatedWALDir') (hdne : a.dir ≠ [])
    (hia : WalFs.InArea a.r a.dir go!"wal") (hca : cleanAbsPath a.r) (hpf : Fs.PathFits a.dir)
    :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        snapOptCC sp dq so ∗ walFilesH a ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(□ (⌜∀ d : WalDur, (walFilesFactsC o.ic.1 o.ic.2 σ o.Hs d ∧ d.cut = 0 ∧ d.pur = 0) →
            some (snapPairOf (so.map SnapC.model)) = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨
          WalFs.walTornI a.dir o.iw))) ∗
        walRWQ γw γk γhw γhw2 o ∗ (walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(walAreaInv a))) ∗ walAreaHeld a qp }}
      (App (App (Val (@! openWALFromSnapshot)) (Val #cfg)) (Val #sp))
    {{ (w hp : Loc) (esl : GoSlice) (sp' mp : Loc),
        RET (PairV (PairV (PairV (PairV #w #hp) #esl) #sp') #mp);
        ⌜sp' = sp⌝ ∗ snapOptCC sp dq so ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
         WalFs.walAreaRes a.jr)) ∗
        mp ↦ snapshotMetadata.mk o.ic.1 o.ic.2 ∗
        ∃ (σr : StorContents) (esL : List Loc), walSrvP.hsIn hp σr.hs ∗ esl ↦*□ esL ∗
          WalFs.walEntsIn walSrvP esL σr.ents ∗
          ⌜∃ d : WalDur, (walFilesFactsC o.ic.1 o.ic.2 σ o.Hs d ∧ d.cut = 0 ∧ d.pur = 0) ∧
            WalEnc.walReadAllOk (d.H.map WalOpG.toM) d.cut (snapPairOf (so.map SnapC.model)) σr⌝ ∗
          walOpenPost cfg a X γw γk γhw γhw2 γnm γds tok o md w }} := by
  have hstep := walStoreR_openStep hStep cfg a X γw γk γhw γhw2 γnm γds tok o σ md c H m ho hσ hrf hdir
  exact openWALFromSnapshot.wp_filesLentG hWALDir hFatal hInfo hErr hGI hGT hOpen hReadAll hClose hRepair hRepairH hDrop hUnm walStoreN (walRWQ γw γk γhw γhw2) (walClosedRowsX a X)
    (fun _ => iprop(True))
    iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(walAreaInv a)))
    a o.ic.1 o.ic.2 o.iw σ o.Hs o o.drop (walOpenPost cfg a X γw γk γhw γhw2 γnm γds tok o md) True
    (by iintro ⟨#Hst, -⟩; iapply walStoreR_lentQ a X γw γk γhw γhw2 γnm γds tok $$ Hst) (walTornTrue_of _ a o.iw)
    (walClosedRowsX_unlF a X o σ hdr hσ) trivial (walClosedRowsX_drop a X hX o hdr) (by iintro H; iexact H)
    (fun w qp _ => hstep w qp)
    cfg sp dq so qp walStoreN_sub_walAuMask hnf hdir hdne hia hca hpf

open go_etcd_io.etcd.server.v3.etcdserver.cindex in
/-- **`bootstrapWALFromSnapshot(cfg, be)` over the restart's store** (B4-R's lent form generalized,
`bootstrapWALFromSnapshot.wp_filesLentG`, at the store's lens and `walStoreR_openStep`). -/
theorem bootstrapWALFromSnapshot.wp_storeR
    (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG))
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
    [inj : go.BasicIntoValInj] (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) [Timeless tok]
    (o : WalRPh) (σ : StorContents) (md : WalMeta) (c : StorContents) (H : List StorContents) (m : Nat)
    (ho : o.w = .made md (c :: H) m) (hdr : o.dr = false) (hσ : walRead o.Hs = some σ) (hrf : walReadFacts σ)
    (hX : walDropStable X) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bp : Loc) (bdq : DFrac)
    (bb : bootstrappedBackend) (sdq : DFrac) (so : Option SnapC) (qp : Qp) (E : CoPset) (View : MetaCI → IProp GF)
    (RT BL : IProp GF) (ci : Loc) (γ : CINames) (P : w64 → w64 → w64 → IProp GF) (rt : w64) (R : IProp GF)
    (hF : cfg.ForceNewCluster' = false) (hU : cfg.UnsafeNoFsync' = false) (hD : a.dir = cfg.DedicatedWALDir')
    (hN : a.dir ≠ []) (hA : WalFs.InArea a.r a.dir go!"wal") (hC : cleanAbsPath a.r)
    (hP : Fs.PathFits a.dir)
    (hci : bb.ci' = interface.mkOk (go.GoType.PointerType consistentIndex.ty) #ci)
    :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        bp ↦{bdq} bb ∗ snapOptCC bb.snapshot' sdq so ∗ walFilesH a ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(□ (⌜∀ d : WalDur, (walFilesFactsC o.ic.1 o.ic.2 σ o.Hs d ∧ d.cut = 0 ∧ d.pur = 0) →
            some (snapPairOf (so.map SnapC.model)) = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨
          WalFs.walTornI a.dir o.iw))) ∗
        walRWQ γw γk γhw γhw2 o ∗ (walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(walAreaInv a))) ∗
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
        mp ↦ snapshotMetadata.mk o.ic.1 o.ic.2 ∗ hsOpt hp σ.hs ∗
        ∃ (σr : StorContents) (esL : List Loc), walSrvP.hsIn hp σr.hs ∗ esl ↦*□ esL ∗
          WalFs.walEntsIn walSrvP esL σr.ents ∗
          ⌜σr.hs = σ.hs ∧ σr.ents.map walEntUnwrap = σ.ents⌝ ∗
          ⌜∃ d : WalDur, (walFilesFactsC o.ic.1 o.ic.2 σ o.Hs d ∧ d.cut = 0 ∧ d.pur = 0) ∧
            WalEnc.walReadAllOk (d.H.map WalOpG.toM) d.cut (snapPairOf (so.map SnapC.model)) σr⌝ ∗
          walOpenPost cfg a X γw γk γhw γhw2 γnm γds tok o md w }} := by
  have hstep := walStoreR_openStep hStep cfg a X γw γk γhw γhw2 γnm γds tok o σ md c H m ho hσ hrf hD
  iintro %Φ ⟨#Hpkg, #Hlg, Hbp, Hsnap, Hfh, #Hor, Hw, HSl, Hheld, #Hbe, HRT, #Hacc, #HisCI, Hrt, HPm⟩ HΦ
  wp_apply (bootstrapWALFromSnapshot.wp_filesLentG hWALDir hFatal hInfo hErr hGI hGT hOpen hReadAll hClose hRepair hRepairH hDrop hUnm hCU hIDStrP hStr hU64 hGCh hGTh hSRT walStoreN (walRWQ γw γk γhw γhw2)
    (walClosedRowsX a X) (fun _ => iprop(True))
    iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(walAreaInv a)))
    a o.ic.1 o.ic.2 o.iw σ o.Hs o o.drop (walOpenPost cfg a X γw γk γhw γhw2 γnm γds tok o md) True
    (by iintro ⟨#Hst, -⟩; iapply walStoreR_lentQ a X γw γk γhw γhw2 γnm γds tok $$ Hst) (walTornTrue_of _ a o.iw)
    (walClosedRowsX_unlF a X o σ hdr hσ) trivial (walClosedRowsX_drop a X hX o hdr) (by iintro H; iexact H)
    (fun w qp _ => hstep w qp)
    cfg bp bdq bb sdq so qp E View RT BL ci γ P rt R walStoreN_sub_walAuMask hF hU hD hN hA hC hP hci)
    $$ [Hbp Hsnap Hfh Hw HSl Hheld HRT Hrt HPm] as %bw %w %hp %esl %mp Hq
  · iframe; iframe #
    iintro !> -
    ipureintro; trivial
  ihave HΦ' := HΦ $$ %bw %w %hp %esl %mp
  iapply HΦ'
  simp only [walSrvP]
  iexact Hq

end lent

end Robust
end EtcdGrove
end Perennial
