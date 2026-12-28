/- I-W, I-CU. C12 reopens the WAL without replacing its history owner. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartSyncLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartOpenLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartLens
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.HandleShared
import all Proof.go_etcd_io.etcd.server.v3.storage.WalRecsH

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2500000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.X04
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open WalKeepR
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist walNz walWrites)
section owner
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-W. Appending saves which wrote nothing does not change the drop test. -/
private theorem clean_extension [HasExt reflectExt] {B H : WalHist} (hp : B <+: H)
    (hlen : (walNz B).length = (walNz H).length) : walNeedsDrop H = walNeedsDrop B := by
  obtain ⟨A, rfl⟩ := hp
  rw [Robust.walNz_append, List.length_append] at hlen
  have hz : walNz A = [] := List.length_eq_zero_iff.mp (by omega)
  have hh : walLastHS (B ++ A) = walLastHS B := by
    rw [← Robust.walLastHS_walNz, Robust.walNz_append, hz, List.append_nil, Robust.walLastHS_walNz]
  unfold walNeedsDrop walNeedsDropFrom
  rw [hh, List.drop_zero, List.drop_zero]
  clear hlen hh
  rw [List.reverse_append]
  have hzrev : walNz A.reverse = [] := by simp [walNz, List.filter_reverse, show A.filter walWrites = [] from hz]
  clear hz
  generalize A.reverse = R at hzrev ⊢
  induction R with
  | nil => simp
  | cons o R ih =>
    rw [Robust.walNz_cons] at hzrev
    rw [List.cons_append]
    cases o with
    | save h es =>
      have hR : walNz R = [] := by split at hzrev <;> simp_all
      simpa [List.takeWhile_cons] using ih hR
    | snap m al => simp [walNz, walWrites] at hzrev
    | drop h => simp [walNz, walWrites] at hzrev

/-- I-W. The three halves code brings to each atomic call. -/
private def reopenWt (γw : GName) (h : WalH GF) (B : WalHist) : IProp GF :=
  iprop(allocPendR γw (1 : Qp).half ∗
    ghostVar (GF := GF) (WalU.auxOf γw).2.1 (1 : Qp).half ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) ∗
    walAbsU (GF := GF) γw (1 : Qp).half (walAbsOfHist h.md B B.length))

/-- I-W. Every disk visited during this reopen reads the same snapshot and metadata. -/
private def reopenFacts (id cid : w64) (σ : StorContents) (d : WalDur) : Prop :=
  ∃ H : WalHist, walFilesFactsC id cid σ H d ∧ d.cut = 0 ∧ d.pur = 0 ∧ walNeedsDrop H = false

/-- I-W. A single-operation disk access at the actual WAL mask. Open and ReadAll
may advance the unlock cursor. Repair and the empty drop preserve it. -/
private def reopenAcc (a : WalA GF) (iw : Nat) (P : WalDur → Prop) (W : IProp GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(□ (W -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
    |={WalFs.walAuMask, ∅}=> ∃ d : WalDur, WalFs.walDiskAtI a.dir iw d ∗ ⌜P d⌝ ∗
      ∀ u : Nat, WalFs.walDiskAtI a.dir iw { d with unl := u } ={∅, WalFs.walAuMask}=∗
        notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ W))

private instance reopenAcc_persistent (a : WalA GF) (iw : Nat) (P : WalDur → Prop) (W : IProp GF) :
    Persistent (reopenAcc a iw P W) := by unfold reopenAcc; infer_instance

/-- I-W. The pending store supplies the other history half, excluding a taken
owner. Agreement on the abstract reads determines the length of the normalized
history. A suffix of non-writing saves can change neither the read nor the drop. -/
private theorem reopen_owner [HasExt reflectExt] (h : WalH GF) (γs γw : GName) (cl : Cluster) (nid : w64)
    (sd : w64 → IProp GF) [∀ x, Timeless (sd x)] (B : WalHist) (id cid : w64) (σ : StorContents)
    (hmd : h.md = walMetaEnc id cid) (hr : walRead B = some σ) (hc : walNeedsDrop B = false) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ storeInvR h.toWalA γw cl nid sd sloc -∗ histGsR γw γs -∗
      walHistInvK h γs (walAbsPartK γw h.md) -∗ walHistShLbK γs B -∗
      reopenAcc h.toWalA h.γ.inc (reopenFacts id cid σ) (reopenWt γw h B) := by
  letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W
  have hE : (↑walHistKN : CoPset) ⊆ WalFs.walAuMask ∖ ↑walStoreRN := by
    have hd : (↑walHistKN : CoPset) ## ↑walStoreRN := ndot_ne_disjoint nroot (by decide)
    exact fun p hp => Iris.Std.LawfulSet.mem_diff.2 ⟨walHistKN_sub_walAuMask p hp, fun hn => hd p ⟨hp, hn⟩⟩
  iintro #Hinv #Hgs #Hown #Hlb
  iunfold reopenAcc
  imodintro
  iintro Hwt Hnc
  iunfold reopenWt at Hwt
  icases Hwt with ⟨Hpend, Hpin, Hw⟩
  iunfold storeInvR at Hinv
  imod inv_acc walStoreRN_sub_walAuMask $$ Hinv with ⟨Hi, Hclose⟩
  imod (storeBody_elim h.toWalA γw cl nid sd) $$ Hi with (Hb | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases Hb with ⟨%p, %Hs0, %S, %γsh, %mid, %mcid, %H, %m, Hb, Hprev, HR⟩
  iunfold storeCoreTR at Hb
  icases Hb with ⟨Hrep, #Hsr, #Hgs', Hct, Hs⟩
  icases histGsR_agree γw _ _ $$ Hgs Hgs' with %he
  subst γsh
  iunfold storeRaftRL at HR
  icases HR with (⟨HS, Hpre⟩ | ⟨-, #Ha, -⟩)
  rotate_left
  · iexfalso; iapply allocPendR_allocatedR γw _ $$ Hpend Ha
  iunfold storePreR at Hpre
  icases Hpre with ⟨Hp, Hsh, #Ht, #Hcs, %hok⟩
  ihave %hpre := walHistShK_lb_agree γs _ H B $$ Hsh Hlb
  iunfold walHistInvK at Hown
  imod inv_acc hE $$ Hown with ⟨Hi, Hdone⟩
  icases Hi with (Hbdy | Htaken)
  rotate_left
  · imod (later_exists_except0 (PROP := IProp GF)) $$ Htaken with ⟨%Hf, >Htaken⟩
    iexfalso; iapply walHistShK_half_full γs H Hf $$ Hsh Htaken
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hbdy with ⟨%H2, Hbdy⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hbdy with ⟨%k, Hbdy⟩
  icases Hbdy with ⟨>Hdisk, >Hsh2, >Hab⟩
  ihave %heq := walHistShK_agree γs _ _ H H2 $$ Hsh Hsh2
  subst H2
  iunfold walAbsPartK at Hab
  icases Hab with ⟨Hab, %hk⟩
  iunfold walAbsU at Hw
  icases ghostVar_agree γw _ _ _ _ $$ Hw Hab with %hw
  have hlen := congrArg List.length (WalAbs.made.inj hw).2.1
  rw [Robust.walReadsOf_length, Robust.walReadsOf_length] at hlen
  have he : walNz B = walNz H := (Robust.walNz_prefix hpre).eq_of_length hlen
  have hr' : walRead H = some σ := by rw [← Robust.walRead_walNz, ← he, Robust.walRead_walNz, hr]
  have hf := hok.2.1 H.length hok.2.2.2.1 (Nat.le_refl _)
  rw [List.take_length] at hf
  iunfold walHistH at Hdisk
  icases Hdisk with ⟨%d, Hd, Ha, Hname, %hd⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hmask
  iexists d
  iframe Hd
  isplitr
  · ipureintro
    exact ⟨H, ⟨hd.2.2.2.1, hr', hf.2.1, hf.2.2.1, hf.2.2.2.1, hd.1.trans hmd,
      hd.2.1, hd.2.2.1 rfl, hf.2.2.2.2⟩, hd.2.2.2.2.1, hd.2.2.2.2.2, (clean_extension hpre hlen).trans hc⟩
  iintro %u Hd
  imod Hmask with -
  imod Hdone $$ [Hsh2 Hab Hd Ha Hname] with -
  · inext; ileft; iexists H, k
    iframe Hsh2
    isplitl [Hd Ha Hname]
    · iunfold walHistH
      iexists { d with unl := u }
      iframe Hd Ha Hname
      ipureintro; exact hd
    iunfold walAbsPartK; iframe Hab
    ipureintro; exact hk
  imod Hclose $$ [Hrep Hct Hs Hprev HS Hp Hsh] with -
  · inext; ileft; iunfold storeCoreR
    iexists p, Hs0, S, γs, mid, mcid, H, m
    iframe Hprev
    isplitl [Hrep Hct Hs]
    · iunfold storeCoreTR; iframe Hrep Hsr Hgs Hct Hs
    iunfold storeRaftR; ileft; iframe HS
    iunfold storePreR; iframe Hp Hsh Ht Hcs
    ipureintro; exact hok
  imodintro
  iframe Hnc
  iunfold reopenWt
  iframe Hpend Hpin
  iunfold walAbsU; iexact Hw

open Fs WalEnc WalFs

/-- I-W. The directory update for Open. Repair instantiates it at the
identity cursor, with no change to the physical state. -/
private theorem reopen_dir (a : WalA GF) (i : Nat) (P : WalDur → Prop) (W : IProp GF)
    (f : Option WalDur → Option WalDur) (u : WalDur → Nat)
    (hf : ∀ d, f (some d) = some { d with unl := u d }) :
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    reopenAcc a i P W ⊢ W -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      AU <{ ∃∃ x : Option WalDur, WalFs.walDirIsI a.dir i x }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDirIsI a.dir i (f x),
          COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ W }> := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hacc Hw Hnc
  iunfold reopenAcc at Hacc
  iauintro
  unfold atomic_acc
  imod Hacc $$ Hw Hnc with ⟨%d, Hd, %hd, Hback⟩
  imodintro
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists (some d)
  iunfold WalFs.walDiskAtI at Hd
  iframe Hd
  isplit
  · iintro Hd
    imod Hback $$ %d.unl [Hd] with ⟨Hnc, Hw⟩
    · iunfold WalFs.walDiskAtI; iexact Hd
    imodintro; iframe Hw Hnc
  · rw [hf]
    iintro Hd
    iapply Hback $$ %(u d) [Hd]
    iunfold WalFs.walDiskAtI; iexact Hd

/-- I-W. ReadAll uses the actual committed newest pair. -/
private theorem reopen_read (a : WalA GF) (i : Nat) (id cid : w64) (σ : StorContents) (W : IProp GF)
    (s : w64 × w64) (hs : s = (σ.base.index', σ.base.term')) :
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    reopenAcc a i (reopenFacts id cid σ) W ⊢ W -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗ ⌜walCommitMono (d.H.map WalOpG.toM)⌝ ∗
          (⌜some s = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨ WalFs.walTornI a.dir i) }>
        @ WalFs.walAuMask, ∅
        <{ WalFs.walDiskAtI a.dir i { d with unl := max d.unl (walOpenPos (d.H.map WalOpG.toM) s.1) },
          COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ (⌜reopenFacts id cid σ d⌝ ∗ W) }> := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hacc Hw Hnc
  iunfold reopenAcc at Hacc
  iauintro
  unfold atomic_acc
  imod Hacc $$ Hw Hnc with ⟨%d, Hd, %hd, Hback⟩
  imodintro
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists d
  isplitl [Hd]
  · obtain ⟨H, hf, hcut, hpur, -⟩ := hd
    iframe Hd
    isplitr
    · ipureintro; exact walFilesFactsC_commitMono hf
    ileft; ipureintro; rw [hs]
    exact Perennial.EtcdGrove.Robust.walClosed_newestPair ⟨hf, hcut, hpur⟩
  isplit
  · iintro ⟨Hd, -⟩
    imod Hback $$ %d.unl Hd with ⟨Hnc, Hw⟩
    imodintro; iframe Hw Hnc
  · iintro Hd
    imod Hback $$ %(max d.unl (walOpenPos (d.H.map WalOpG.toM) s.1)) Hd with ⟨Hnc, Hw⟩
    imodintro; iframe Hnc Hw
    ipureintro; exact hd

/-- I-W. The call is real, but a clean history leaves no record to write. -/
private theorem reopen_drop (a : WalA GF) (i : Nat) (id cid : w64) (σ : StorContents) (W : IProp GF) :
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    reopenAcc a i (reopenFacts id cid σ) W ⊢ W -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI a.dir i d ∗ ⌜d.sized = true⌝ }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDiskAtI a.dir i { d with H := d.H ++ walDropOps none },
          COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ W }> := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hacc Hw Hnc
  iunfold reopenAcc at Hacc
  iauintro
  unfold atomic_acc
  imod Hacc $$ Hw Hnc with ⟨%d, Hd, %hd, Hback⟩
  imodintro
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists d
  isplitl [Hd]
  · obtain ⟨_, hf, -⟩ := hd
    iframe Hd
    ipureintro; exact hf.2.2.2.2.2.2.1
  isplit
  · iintro ⟨Hd, -⟩
    imod Hback $$ %d.unl Hd with ⟨Hnc, Hw⟩
    imodintro; iframe Hw Hnc
  · iintro Hd
    isimp only [walDropOps, List.append_nil] at Hd
    iapply Hback $$ %d.unl Hd

variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable [walpb_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [raftpb_sem : go_etcd_io.raft.v3.raftpb.Assumptions]
include walpb_sem raftpb_sem

/-- I-W, I-CU. The Go loop of openWALFromSnapshot at the installed owner.
Every retry returns the same code halves. Only the shared handle is new. -/
private theorem etcdserver.openWALFromSnapshot.wp_proofReopenBody [HasExt reflectExt]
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
    [inj : go.BasicIntoValInj] (a : WalA GF) (i : Nat) (id cid : w64) (σ : StorContents) (W : IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (sp : Loc) (dq : DFrac) (so : Option SnapC) (qp : Qp)
    (hnf : cfg.UnsafeNoFsync' = false) (hdir : a.dir = cfg.DedicatedWALDir')
    (hs : snapPairOf (so.map SnapC.model) = (σ.base.index', σ.base.term')) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        snapOptCC sp dq so ∗ walFilesH a ∗ W ∗ reopenAcc a i (reopenFacts id cid σ) W ∗ walAreaHeld a qp }}
      (App (App (Val (@! openWALFromSnapshot)) (Val #cfg)) (Val #sp))
    {{ (w hp : Loc) (esl : GoSlice) (sp' mp : Loc),
        RET (PairV (PairV (PairV (PairV #w #hp) #esl) #sp') #mp);
        ⌜sp' = sp⌝ ∗ snapOptCC sp dq so ∗ mp ↦ snapshotMetadata.mk id cid ∗
        hsOpt hp σ.hs ∗ entsPtsZ true esl DFrac.discard σ.ents ∗ W ∗ walAreaHeld a qp ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(∃ γ : WalFs.WalShN, ⌜γ.inc = i⌝ ∗
           WalFs.walOpenWS a.Sio walSrvP walSrvMr w a.dir γ 1 ∗
           WalFs.walPurgeW w a.dir ∗ WalFs.walLenLb w a.dir i 0)) }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  haveI := a.sat
  wp_start as ⟨#Hzap, Hsnap, Hfh, Hw, #Hacc, Harea⟩
  iunfold walFilesH at Hfh
  icases Hfh with ⟨Htok, Hcp1⟩
  iunfold walAreaHeld at Harea
  icases Harea with ⟨#Harea, Hpath, Hres, Hcp2, %har⟩
  obtain ⟨hia, hca, hpf⟩ := har
  have hdne : a.dir ≠ [] := by rw [hia.2]; simp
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
  ihave Hinv : (∃ (rp : Bool), "repaired" ∷ repaired_ptr ↦ rp ∗ "Hw" ∷ W ∗
      "Htok" ∷ WalFs.walUnlockedTok ∗ "Hcp" ∷ Fs.osCallPerm (Fs.callKey a.R a.r) 1 : IProp GF)
    $$ [repaired Hw Htok Hcp]
  · iexists false
    iframe
  wp_for Hinv
  wp_apply hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' hwd $$ [] as -
  · iframe #
  rw [← hdir]
  let s := snapPairOf (so.map SnapC.model)
  let u := fun d : WalDur => max d.unl (walOpenPos (d.H.map WalOpG.toM) s.1)
  ihave Hau := reopen_dir a i (reopenFacts id cid σ) W
    (fun x => x.map (fun d => { d with unl := u d })) u (fun _ => rfl) $$ Hacc Hw
  wp_apply (hOpen cfg.Logger' a.R a.jr a.r a.dir go!"wal" walsnap_ptr s qp (fun _ => W) i hia hnm hca hpf)
    $$ [Hpath Hres Hcp Htok Hau] as %w %err ⟨Hpath, Hres, %x, Hw, Ho⟩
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
  ihave Hau := reopen_read a i id cid σ W s hs $$ Hacc Hw
  ihave #Htt : (⌜True⌝ ∨ WalFs.walTornI a.dir i : IProp GF) $$ []
  · ileft; ipureintro; trivial
  ihave Hhd : (if false = true then WalFs.walDecStopI a.dir i else (True : IProp GF)) $$ []
  · isimp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
  wp_apply (hReadAll false a.R a.jr a.r a.dir go!"wal" w s qp (Qp.half 1)
      (fun d => iprop(⌜reopenFacts id cid σ d⌝ ∗ W)) i True hia hca)
    $$ [Hpath Hcp Hop Hau Hhd] as %mdp %hp %sl %err2 ⟨Hpath, Hcp, %d2, ⟨%hd2, Hw⟩, Hr⟩
  · iframe; iframe #
  try isimp only [Bool.false_eq_true, ↓reduceIte] at Hr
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
    ihave Hau := reopen_dir a i (reopenFacts id cid σ) W (fun x => x) WalDur.unl (fun _ => rfl) $$ Hacc Hw
    ihave Hhd : (if false = true then WalFs.walDecStopI a.dir i else (True : IProp GF)) $$ []
    · isimp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
    wp_apply (hRepair false cfg.Logger' a.R a.jr a.r a.dir go!"wal" qp (fun _ => W) i hia hnm hca hpf)
      $$ [Hpath Hres Hcp Htok Hau Hhd] as %brep ⟨Hpath, Hres, Hcp, Htok, ⟨%x, Hw⟩, -⟩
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
  -- ReadAll succeeded. A clean read means RecordSnapshotDrop preserves the disk.
  subst heq2
  wp_auto
  obtain ⟨H, hf, hcut, hpur, hc⟩ := hd2
  have hpd : walPendDrop (d2.H.map WalOpG.toM) = none := by
    rw [← walPendDrop_srvHist, hf.1]
    simp [walPendDrop, hc]
  rw [hpd]
  ihave Hau := reopen_drop a i id cid σ W $$ Hacc Hw
  wp_apply (hDrop a.R a.jr a.r w a.dir i none true (fun _ => W))
    $$ [Hwfd Hau] as %err3 Hdr
  · iframe; iframe #
  icases Hdr with (⟨%he3, Hwfi, %d3, Hw, -⟩ | ⟨%hne3, #Hrd3, -⟩)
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
  imod WalFs.walOpenWS_alloc a.Sio walSrvP walSrvMr w a.dir ⊤ i $$ [Hwfi] with ⟨%γ, Hws, %hγ⟩
  · iunfold WalFs.walHdl
    iright; iframe Hwfi
    ipureintro; exact a.satM
  ihave Hlen0 := WalFs.walLenLb_mono (W := a.W) w a.dir i d2.H.length 0 (Nat.zero_le _) $$ Hlen
  have hmd : d2.metadata = walMetaEnc id cid := hf.2.2.2.2.2.1
  rw [hmd]
  wp_apply (hUnm mdp DFrac.discard id cid) $$ [Hmd] as -
  · iframe; iframe #
  try wp_auto
  wp_for_post
  try wp_auto
  have hr := walReopenRead_eq hf hrd
  ihave Hst : hsOpt hp σ.hs $$ [Hhs]
  · rw [← hr.1]
    iapply walHsIn_hsOptC
    iexact Hhs
  ihave Hez := entsPtsZ_of_walEntsIn sl esL d2.H d2.cut s σr σ hf.2.2.2.2.2.2.2.1 hrd hr.2 $$ [Hsl Hents]
  · iframe Hsl Hents
  iapply HΦ
  isplitr
  · ipureintro; rfl
  iframe Hsnap Hst Hez Hw «$r0»
  isplitl [Hpath Hres Hcp]
  · iunfold walAreaHeld
    iframe Harea Hpath Hres Hcp
    ipureintro; exact ⟨hia, hca, hpf⟩
  iexists γ
  iframe Hws Hpurge Hlen0
  ipureintro; exact hγ

end owner
end Perennial.EtcdGrove.etcd_dist.Skel.X04
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk
section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
open WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

open Perennial.EtcdGrove.Robust (walAbsOfHist)
variable (L : GooseLocalGS etcdDistGF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)

/-- I-W, I-CU. Reopen the same owner at a new file handle. The read,
incarnation, metadata, history name, synced mark and code halves agree. -/
theorem restart_reopen [HasExt reflectExt] :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    cu.reopen.law (hG := ⟨G, atCtx L⟩)
      (catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)) cfg := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γw w S σ sp dq so mp id cid hnf hlast hmeta hs
  subst σ
  iintro %Φ ⟨#Hpkg, #Hzap, Hsnap, Hc, -⟩ HΦ
  isimp only [catchUpStore, seamCatch, seamClosed] at Hc
  icases Hc with ⟨Hp, %h, %B, %hclean, Howner, Hfh⟩
  iunfold seamOwner at Howner
  icases Howner with ⟨%γf, %γs, %g, %γb, %xc, %Hs0, %q, %hf, #Hi, #Hhist, #Hgs, #Hsd, #Hbind,
    #Hinv, #Hlb, Hw, Hpin, #Hkeep, Harea, #Hsy, Hstart⟩
  have hdir := hf.1
  have hread := hf.2.2.1
  have hw := hf.2.2.2.1
  obtain ⟨B', hb⟩ := hmeta
  have hmd : h.md = walMetaEnc id cid := (WalAbs.made.inj (hb.symm.trans hw)).1.symm
  let sd := bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf
  haveI : ∀ x, Timeless (sd x) := by
    intro x; unfold sd bkImage.srvSnapSd snapSaved; infer_instance
  ihave #Hacc := reopen_owner h γs γw c.γ.cl (memberIdD d i) sd B id cid (walLastRead w) hmd hread hclean
    $$ Hi Hgs Hinv Hlb
  iapply wp_fupd
  wp_apply (etcdserver.openWALFromSnapshot.wp_proofReopenBody config.ServerConfig.wp_WALDir zap.Logger.wp_Fatal zap.Logger.wp_Info zap.wp_Error
      raftpb.SnapshotMetadata.wp_GetIndexCC raftpb.SnapshotMetadata.wp_GetTermCC srvWalOpen_linked
      srvWalReadAll_linked srvWalClose_linked srvWalRepair_linked srvWalRepairHeld_linked srvWalDrop_linked
      wp_unmarshalWALMetadata (inj := h.inj) h.toWalA h.γ.inc id cid (walLastRead w)
      (reopenWt γw h B) cfg sp dq so q hnf hdir hs)
    $$ [Hsnap Hfh Hp Hpin Hw Harea]
    as %wl %hp %esl %sp' %mp' ⟨%hsp, Hsnap, Hmeta, Hhs, Hents, Hw, Harea, %γ, %hγ, Hopen, Hpur, Hlen⟩
  · iframe Hzap Hsnap Hacc Harea
    isplitl [Hfh]
    · iunfold walFilesH; iexact Hfh
    iunfold reopenWt
    iframe Hp Hpin
    rw [← hw]; iexact Hw
  ipersist Hmeta
  imodintro
  iunfold reopenWt at Hw
  icases Hw with ⟨Hp, Hpin, Hw⟩
  iapply HΦ
  iframe Hsnap Hmeta
  isplitr
  · ipureintro; exact hsp
  iexists w
  iframe Hhs Hents
  isplitl
  · iapply seam_open_wrap c d bl i L cfg γw wl w S (walLastRead w)
    iframe Hp
    iunfold seamOpen
    iexists { h with w := wl, γ := γ }, B, B.length
    isplitr
    · ipureintro; exact ⟨rfl, hclean⟩
    iunfold walAreaHeld at Harea
    icases Harea with ⟨#Hao, Hpath, Hres, Hcp, %ha⟩
    isplitr [Hopen Hpur Hlen]
    · iunfold seamOwner
      iexists γf, γs, g, γb, xc, Hs0, q
      isplitr
      · ipureintro; exact hf
      isimp only [hγ]
      iframe Hi Hhist Hgs Hsd Hbind Hlb Hpin Hkeep Hsy Hstart
      isplitr [Hw Hpath Hres Hcp]
      · unfold walHistInvK walHistH
        simp only [hγ]
        iexact Hinv
      isplitl [Hw]
      · rw [hw]; iexact Hw
      iunfold walAreaHeld
      iframe Hao Hpath Hres Hcp
      ipureintro; exact ha
    isplitl [Hopen Hlen]
    · iunfold storage.walOpen
      isimp only [hγ]
      iframe Hopen Hao Hlen
    isplitl [Hpur]
    · iunfold walPurgeRight; iexact Hpur
    iintro %hlt
    exact (Nat.lt_irrefl _ hlt).elim
  ipureintro; exact Or.inl rfl

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
