/- Lean-first (no Rocq counterpart).

(4(b) steps 5-6, A1, run 15) **`bootstrapWALFromSnapshot(cfg, be)` over `bootRestartG.lensA`**: the backend may be
ahead of the WAL's commit, so `catchUpWithBackend` is `catchUpWithBackend.spec` itself (not `spec_le`): its three
posts map, through the lens, to the WAL at a continuation point `σ'`/`Hs'` (`PostWA`), or, on catch-up's error, the WAL
closed (`hclose`, `WAL.Close` at `.shared`, `bootstrap.go:706-708`) and the error returned.

Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.CatchUpStore

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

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
variable [MemStorReg GF]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable [walpb_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [raftpb_sem : go_etcd_io.raft.v3.raftpb.Assumptions]

/-- (copy of `walEntsIn_persistent`, `WAL__ReadAll.lean`, a proof module) The entries' read-only pointers are
persistent. -/
instance walEntsIn_persistentA (P : WalFs.WalPbIn GF) (esL : List Loc) (es : List EntryM) :
    Persistent (WalFs.walEntsIn P esL es) := by
  unfold WalFs.walEntsIn; infer_instance

open go_etcd_io.etcd.server.v3.etcdserver.cindex in
include walpb_sem raftpb_sem in
/-- (4(b) A1, d2; P8/P10-1/P12-1/P13-1, coordinator-E #84) **`bootstrapWALFromSnapshot(cfg, be)` over the ahead
lens** (`bootstrapWALFromSnapshot.wp_filesLentG` with `catchUpWithBackend.spec` itself): the backend's meta view
`View` with its raft-term reads `ViewR`, the caller's fact `CIf` of the pairs `ReadConsistentIndex` can return
(`readCIAU`), the `DataDir` bound when ahead, the caller's `Kr` and the backend's resources `KrB be` (the lens's), and
the `SetRaftTerm` raise at the final hard state's term (`HPm`, over `PostWA` and the read's disjunct, P17-2). Post: catch-up's error, with the WAL
closed and the backend's resources back; or `nil` at a continuation point `σ'`/`Hs'`: the not-ahead pair (`CIf m`,
`m.1 ≤` the commit, nothing moved) or the read's pair (`CIf (ci, ciTerm)`, `catchUpRes`), the WAL record with its
snapshot pointer `sp'` (the old one at the old base, R16-3, or the reopen's, `snapCCcs`), the entries, the area frame, `PostWA w σ' Hs'` and
`KrB be`. -/
theorem bootstrapWALFromSnapshot.wp_filesLentA (hC : bootRestartG.callees (GF := GF) (hG := hG))
    [inj : go.BasicIntoValInj] {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace)
    (Wt RowsT RowsP : Ph → IProp GF) (Sl : IProp GF) [Persistent Sl] (a : WalA GF) (id cid : w64) (iw : Nat)
    (σ : StorContents) (Hs : WalHist) (o0 o1 : Ph) (PostW : Loc → IProp GF) (Kr : IProp GF)
    (KrB : GoInterface → IProp GF) (ViewR : Option (w64 × w64) → IProp GF) (CIf : MetaCI → IProp GF)
    (hL : bootRestartG.lensA (GF := GF) (hG := hG) Nk Wt RowsT RowsP Sl a id cid iw σ Hs o0 o1 PostW Kr KrB ViewR CIf)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bp : Loc) (bdq : DFrac)
    (bb : bootstrappedBackend) (sdq : DFrac) (so : Option SnapC) (qp : Qp) (E : CoPset) (View : MetaCI → IProp GF)
    (RT BL : IProp GF) (ci : Loc) (γ : CINames) (P : w64 → w64 → w64 → IProp GF) (rt : w64) (R : IProp GF)
    (hF : cfg.ForceNewCluster' = false) (hU : cfg.UnsafeNoFsync' = false) (hD : a.dir = cfg.DedicatedWALDir')
    (hN : a.dir ≠ []) (hA : WalFs.InArea a.r a.dir go!"wal") (hCl : cleanAbsPath a.r)
    (hP : Fs.PathFits a.dir)
    (hci : bb.ci' = interface.mkOk (go.GoType.PointerType consistentIndex.ty) #ci)
    (hso : snapPairOf (so.map SnapC.model) = basePair σ) (hrf : walReadFacts σ) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        bp ↦{bdq} bb ∗ snapOptCC bb.snapshot' sdq so ∗ walFilesH a ∗ Wt o0 ∗ Sl ∗ walAreaHeld a qp ∗
        isMetaBackend bb.be' E View RT BL ViewR ∗ RT ∗
        □ readCIAU E View (fun m => iprop(□ CIf m)) ∗
        □ (∀ m : MetaCI, □ CIf m -∗ ⌜uint.nat σ.hs.Commit' < uint.nat m.1⌝ -∗ ⌜cfg.DataDir'.length < 2 ^ 60⌝) ∗
        Kr ∗ KrB bb.be' ∗ isCI ci γ P ∗ ciRaftTerm γ rt ∗
        (∀ (w : Loc) (σ' : StorContents) (Hs' : WalHist), hL.PostWA w σ' Hs' -∗
          -- (P17-2, coordinator-E #84 7604878009) the read's disjunct, as the post's
          ((∃ m : MetaCI, □ CIf m ∗ ⌜uint.nat m.1 ≤ uint.nat σ.hs.Commit' ∧ σ' = σ ∧ Hs' = Hs⌝) ∨
           (∃ ci' ciTerm rt' : w64, □ CIf (ci', ciTerm) ∗ ⌜uint.nat σ.hs.Commit' < uint.nat ci' ∧ ciTerm ≠ W64 0 ∧
             ∃ (cs : ConfStateM) (al : Bool), (σ', Hs') = catchUpRes σ Hs ci' ciTerm rt' cs al⌝)) -∗
          ∀ k : w64, ∀ t : w64, RT -∗ (⌜k = W64 0⌝ ∨ □ P k t rt) -∗
            |={⊤}=> ((⌜k = W64 0⌝ ∨ □ P k t (rtMax rt σ'.hs.Term')) ∗ RT ∗ R ∗ hL.PostWA w σ' Hs')) }}
      (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bp))
    {{ (bwl : Loc) (err : GoInterface), RET (PairV #bwl #err);
        (⌜err ≠ GoInterface.nil⌝ ∗ bp ↦{bdq} bb ∗ snapOptCC bb.snapshot' sdq so ∗ RT ∗ ciRaftTerm γ rt ∗
          KrB bb.be') ∨
        (⌜err = GoInterface.nil⌝ ∗ ∃ (σ' : StorContents) (Hs' : WalHist) (w hp : Loc) (esl : GoSlice) (sp' mp : Loc)
            (esL : List Loc) (ents : List EntryM),
          ⌜ents.map walEntUnwrap = σ'.ents ∧
            -- (P18-1, coordinator-E #84 7605097202) the entries well-formed and sized
            (∀ e ∈ ents, ∃ c : EntryC, e = walEntW c ∧ ufWire entrySchema c.uf ∧ entSizeOk c) ∧
            ∃ d' : WalDur, walFilesFactsC id cid σ' Hs' d' ∧ d'.cut = 0 ∧ d'.pur = 0⌝ ∗
          ((∃ m : MetaCI, □ CIf m ∗ ⌜uint.nat m.1 ≤ uint.nat σ.hs.Commit' ∧ σ' = σ ∧ Hs' = Hs⌝) ∨
           (∃ ci' ciTerm rt' : w64, □ CIf (ci', ciTerm) ∗ ⌜uint.nat σ.hs.Commit' < uint.nat ci' ∧ ciTerm ≠ W64 0 ∧
             ∃ (cs : ConfStateM) (al : Bool), (σ', Hs') = catchUpRes σ Hs ci' ciTerm rt' cs al⌝)) ∗
          bwl ↦ bootstrappedWAL.mk cfg.Logger' true w hp esl sp' mp ∗ bp ↦{bdq} bb ∗
          snapOptCC bb.snapshot' sdq so ∗
          (⌜sp' = bb.snapshot' ∧ σ'.base = σ.base⌝ ∨
            ∃ co' : Option CSC, snapCCcs sp' ⟨co', some σ'.base.index', some σ'.base.term', []⟩) ∗
          RT ∗ ciRaftTerm γ (rtMax rt σ'.hs.Term') ∗ R ∗
          (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
           iprop(Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
             WalFs.walAreaRes a.jr)) ∗
          mp ↦ snapshotMetadata.mk id cid ∗ hsOpt hp σ'.hs ∗ esl ↦*□ esL ∗ WalFs.walEntsIn walSrvP esL ents ∗
          hL.PostWA w σ' Hs' ∗ KrB bb.be') }} := by
  wp_start as ⟨#Hlg, Hbp, Hsnap, Hfh, Hw, #HSl, Hheld, #Hbe, HRT, #Hrd, #Hdd, HKr, HKrB, #HisCI, Hrt, HPm⟩
  icases walAreaHeld_facts a qp $$ Hheld with ⟨Hheld, %har⟩
  ihave #Hor : (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(□ (⌜∀ d : WalDur, (walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0) →
        some (snapPairOf (so.map SnapC.model)) = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨
        WalFs.walTornI a.dir iw))) $$ []
  · iintro !>; ileft; ipureintro; intro d hd; rw [hso]; exact hL.hnp d hd
  ihave #Hrpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Htpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  wp_auto_lc 2
  icases typedPointsto_not_null_dup _ _ _ $$ Hbp with ⟨Hbp, %Hbpnn⟩
  iStructNamedPrefix Hbp "B"
  (try wp_auto)
  wp_apply (openWALFromSnapshot.wp_filesLentG hC.hWALDir hC.hFatal hC.hInfo hC.hErr hC.hGI hC.hGT hC.hOpen
      hC.hReadAll hC.hWClose hC.hRepair hC.hRepairH hC.hDrop hC.hUnm Nk Wt RowsT RowsP Sl a id cid iw σ Hs o0 o1
      PostW True hL.hlent (walTornTrue_of Sl a iw) hL.hrow hL.ho hL.hdrop hL.hPd (fun w qp _ => hL.hstep w qp)
      cfg bb.snapshot' sdq so qp hL.hNk hU hD hN hA hCl hP)
    $$ [Hsnap Hfh Hw Hheld]
    as %w %hp %esl %sp' %mp ⟨%Hsp, Hsnap, Harea, Hmp, %σr, %esL, #Hhs, #Hesl, #Hents, %hrd0, Hh⟩
  · iframe Hlg Hsnap Hfh Hw Hheld Hor HSl
  subst Hsp
  have hrd : σr.hs = σ.hs ∧ σr.ents.map walEntUnwrap = σ.ents := by
    obtain ⟨d, hd, hra⟩ := hrd0
    exact walReopenRead_eq hd.1 hra
  have hsz0 : ∀ e ∈ σr.ents, ∃ c : EntryC, e = walEntW c ∧ ufWire entrySchema c.uf ∧ entSizeOk c := by
    obtain ⟨d, hd, hra⟩ := hrd0
    exact walReadAllOk_entsSized hd.1.2.2.2.2.2.2.2 hra
  ihave #Hst : hsOpt hp σ.hs $$ []
  · rw [← hrd.1]
    iapply walHsIn_hsOptG
    iexact Hhs
  have hidx := Robust.catchUp_entsIdx hrf hso hrd.2
  ihave Hh := hL.hγ w $$ Hh
  icases Hh with ⟨%γs, Hg⟩
  icases Harea with ⟨Hcp, Hpath, Hres⟩
  wp_apply (hC.hCU cfg «$r0_ptr» (bootstrappedWAL.mk cfg.Logger' true w hp esl bb.snapshot' mp) σ.hs bb.be' E View
      RT BL ViewR CIf a inj γs sdq so esL σr.ents
      iprop(hL.PostWg w γs ∗ Kr ∗ KrB bb.be' ∗ £ 2 ∗ snapOptCC bb.snapshot' sdq so ∗ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
             iprop(Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
               WalFs.walAreaRes a.jr)))
      (hL.Qsv w γs bb.be' qp) (hL.Qsn w γs bb.be' qp) (hL.Qcl w γs bb.be' qp) (hL.KB w γs bb.be' qp))
    $$ [«$r0» HRT Hg HKr HKrB Hlc1 Hlc2 Hsnap Hcp Hpath Hres]
    as %err ⟨HRT, Hp⟩
  · iframe «$r0» HRT Hst Hbe Hrd Hdd
    isplitl [Hg HKr HKrB Hlc1 Hlc2 Hsnap Hcp Hpath Hres]
    · iframe Hg HKr HKrB Hsnap Hcp Hpath Hres
      isplitl [Hlc1]
      · iexact Hlc1
      · iexact Hlc2
    iintro ⟨Hg, HKr, HKrB, Hlc, Hsnap, Hcp, Hpath, Hres⟩ %ci' %ciTerm %rt' #HCI HV %hcc
    iapply (hL.hkit inj w γs cfg (bootstrappedWAL.mk cfg.Logger' true w hp esl bb.snapshot' mp) bb.be' sdq so esL
      σr.ents ci' ciTerm rt' qp rfl hcc.1 hcc.2 hso hrd.2 hU hD)
    iframe Hg HKr HKrB HCI HV Hlc Hlg Hsnap Hesl Hents Hcp Hpath Hres
  -- the three posts, the two `nil` ones to a common continuation point
  ihave Hcm : |={⊤}=> ((⌜err ≠ GoInterface.nil⌝ ∗
      «$r0_ptr» ↦ bootstrappedWAL.mk cfg.Logger' true w hp esl bb.snapshot' mp ∗ hL.PostWg w γs ∗ Kr ∗ KrB bb.be' ∗
        snapOptCC bb.snapshot' sdq so) ∨
      (⌜err = GoInterface.nil⌝ ∗ ∃ (σ' : StorContents) (Hs' : WalHist) (w' hp' : Loc) (esl' : GoSlice) (sp' mp' : Loc)
          (esL' : List Loc) (ents' : List EntryM),
        ⌜ents'.map walEntUnwrap = σ'.ents ∧
          (∀ e ∈ ents', ∃ c : EntryC, e = walEntW c ∧ ufWire entrySchema c.uf ∧ entSizeOk c) ∧
          ∃ d' : WalDur, walFilesFactsC id cid σ' Hs' d' ∧ d'.cut = 0 ∧ d'.pur = 0⌝ ∗
        ((∃ m : MetaCI, □ CIf m ∗ ⌜uint.nat m.1 ≤ uint.nat σ.hs.Commit' ∧ σ' = σ ∧ Hs' = Hs⌝) ∨
         (∃ ci' ciTerm rt' : w64, □ CIf (ci', ciTerm) ∗ ⌜uint.nat σ.hs.Commit' < uint.nat ci' ∧ ciTerm ≠ W64 0 ∧
           ∃ (cs : ConfStateM) (al : Bool), (σ', Hs') = catchUpRes σ Hs ci' ciTerm rt' cs al⌝)) ∗
        «$r0_ptr» ↦ bootstrappedWAL.mk cfg.Logger' true w' hp' esl' sp' mp' ∗ snapOptCC bb.snapshot' sdq so ∗
        (⌜sp' = bb.snapshot' ∧ σ'.base = σ.base⌝ ∨
          ∃ co' : Option CSC, snapCCcs sp' ⟨co', some σ'.base.index', some σ'.base.term', []⟩) ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
             iprop(Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
               WalFs.walAreaRes a.jr)) ∗
        (⌜mp' = mp⌝ ∨ mp' ↦ snapshotMetadata.mk id cid) ∗ hsOpt hp' σ'.hs ∗ esl' ↦*□ esL' ∗
        WalFs.walEntsIn walSrvP esL' ents' ∗ hL.PostWA w' σ' Hs' ∗ KrB bb.be')) $$ [Hp]
  · icases Hp with (⟨%herr, Hbw, -, ⟨Hg, HKr, HKrB, -, Hsnap, Hcp, Hpath, Hres⟩, %m, #Hm, %hm⟩ |
      ⟨%herr, Hbw, -, ⟨Hg, HKr, HKrB, -, Hsnap, -⟩, -⟩ |
      ⟨%herr, %ci', %ciTerm, %rt', #HCI, %hcc, Hsnap, Hp3⟩)
    · -- not ahead: nothing written
      ihave HPA := hL.hsame w γs $$ [Hg HKr]
      · iframe Hg HKr
      imodintro
      iright
      isplitr
      · ipureintro; exact herr
      iexists σ, Hs, w, hp, esl, bb.snapshot', mp, esL, σr.ents
      isplitr
      · ipureintro
        obtain ⟨d, hd, -⟩ := hrd0
        exact ⟨hrd.2, hsz0, d, hd⟩
      isplitr
      · ileft; iexists m; iframe Hm; ipureintro; exact ⟨hm, rfl, rfl⟩
      iframe Hbw Hsnap Hcp Hpath Hres Hst Hesl Hents HPA HKrB
      isplitr
      · ileft; ipureintro; exact ⟨rfl, rfl⟩
      ileft; ipureintro; rfl
    · -- catch-up's error
      imodintro
      ileft
      iframe Hbw Hg HKr HKrB Hsnap
      ipureintro; exact herr
    · icases Hp3 with (⟨%hin, %hp', %d, Hbw, #Hst', HQ, Hsh, Hlen, Hsy⟩ |
        ⟨%hnin, %w', %hp', %esl', %sp', %mp', Hbw, HKB⟩)
      · -- case (A)
        imod (hL.hA inj w γs (bootstrappedWAL.mk cfg.Logger' true w hp esl bb.snapshot' mp) bb.be' so σr.ents ci'
          ciTerm rt' qp d rfl hcc.1 hcc.2 hso hrd.2 hin) $$ [HCI HQ Hsh Hlen Hsy]
          with ⟨%σ', %Hs', %hpure, HPA, HKrB, Hfr⟩
        · iframe HCI HQ Hsh Hlen Hsy
        have hinσ := Robust.catchUpInLog_σ hso hrd.2 hidx hin
        obtain ⟨⟨cs, al, hres⟩, hfc⟩ := hpure
        have hσ' : σ' = { σ with hs := catchUpHS σ.hs ci' ciTerm rt' } := by
          have h := congrArg Prod.fst hres
          unfold catchUpRes at h
          simp only [hinσ, ↓reduceIte] at h
          exact h
        imodintro
        iright
        isplitr
        · ipureintro; exact herr
        iexists σ', Hs', w, hp', esl, bb.snapshot', mp, esL, σr.ents
        isplitr
        · ipureintro
          refine ⟨?_, hsz0, hfc⟩
          rw [hσ']; exact hrd.2
        isplitr
        · iright; iexists ci', ciTerm, rt'; iframe HCI; ipureintro; exact ⟨hcc.1, hcc.2, cs, al, hres⟩
        isplitl [Hbw]
        · iExactEq Hbw; rfl
        iframe Hsnap Hfr Hesl Hents HPA HKrB
        isplitr
        · ileft; ipureintro; exact ⟨rfl, by rw [hσ']⟩
        isplitr
        · ileft; ipureintro; rfl
        rw [hσ']; iexact Hst'
      · -- case (B)
        imod (hL.hB w γs bb.be' qp w' hp' esl' sp' mp') $$ HKB
          with ⟨%ci2, %ciTerm2, %rt2, %σ', %Hs', %hpure, #HCI2, HPA, HKrB, Hsn, Hfr, Hmp', %σr', %esL', #Hhs', #Hesl',
            #Hents', %hσr'⟩
        imodintro
        iright
        isplitr
        · ipureintro; exact herr
        iexists σ', Hs', w', hp', esl', sp', mp', esL', σr'.ents
        isplitr
        · ipureintro; exact ⟨hσr'.2.1, hσr'.2.2, hpure.2.2.2⟩
        isplitr
        · iright; iexists ci2, ciTerm2, rt2; iframe HCI2; ipureintro; exact ⟨hpure.1, hpure.2.1, hpure.2.2.1⟩
        isplitl [Hbw]
        · iExactEq Hbw; rfl
        iframe Hsnap Hfr Hesl' Hents' HPA HKrB
        isplitl [Hsn]
        · iright; iexact Hsn
        isplitl [Hmp']
        · iright; iexact Hmp'
        rw [← hσr'.1]
        iapply walHsIn_hsOptG
        iExactEq Hhs'
        rfl
  imod Hcm with (⟨%herr, Hbw, Hg, HKr, HKrB, Hsnap⟩ | ⟨%herr, %σ', %Hs', %w', %hp', %esl', %sp', %mp', %esL', %ents',
    %hpure, #HCIr, Hbw, Hsnap, Hsn, Hfr, Hmpn, #Hst', #Hesl', #Hents', HPA, HKrB⟩)
  · -- catch-up's error: `bwal.w.Close()`, then `nil, err`
    cases err with
    | nil => exact absurd rfl herr
    | ok ei =>
    imod (hL.hclose inj w γs) $$ [Hg HKr] with ⟨Hws, Hpw, #Hao, HAU⟩
    · iframe Hg HKr
    icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
    iStructNamedPrefix Hbw "W"
    wp_auto
    have hCl : (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; letI := a.sat
        go_etcd_io.etcd.server.v3.storage.wal.WAL.Close.spec (GF := GF) (Sio := a.Sio) walSrvP walSrvMr) := by
      letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; letI := a.sat
      exact hC.hWClose a.Sio
    have hCl := hCl a.R a.jr a.r w a.dir (.shared γs) (fun _ => iprop(True))
    wp_apply hCl $$ [Hws Hpw HAU] as %err3 -
    · dsimp only
      iframe Hao Hws Hpw HAU
    ihave Hbp : (bp ↦{bdq} bb : IProp GF) $$ [BbeHooks Bbe Bci BbeExist Bsnapshot]
    · iapply typedPointsto_combine _ _ _ Hbpnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iapply HΦ
    ileft
    iframe Hbp Hsnap HRT Hrt HKrB
    ipureintro; exact herr
  subst herr
  (try wp_auto)
  -- not forcing a new cluster: the log line
  rw [hF]
  (try wp_auto)
  icases typedPointsto_not_null_dup _ _ _ $$ Hmp with ⟨Hmp, %Hmpnn⟩
  iStructNamedPrefix Hmp "M"
  icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
  iStructNamedPrefix Hbw "W"
  (try wp_auto)
  wp_apply (hC.hIDStrP _ (DFrac.own 1) cid) $$ [MclusterID] as %s1 ⟨MclusterID, -⟩
  · iframe MclusterID
  wp_apply hC.hStr as %f1 -
  try (· iframe #)
  try wp_auto
  wp_apply (hC.hIDStrP _ (DFrac.own 1) id) $$ [MnodeID] as %s2 ⟨MnodeID, -⟩
  · iframe MnodeID
  wp_apply hC.hStr as %f2 -
  try (· iframe #)
  try wp_auto
  wp_apply (getCommit_hsOptG hC.hGCh hp' σ'.hs) $$ []
  · iexact Hst'
  try wp_auto
  wp_apply hC.hUint64 as %f3 -
  try (· iframe #)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  try wp_auto
  wp_apply hC.hInfo
  try (· iframe #)
  try wp_auto
  -- `be.ci.SetRaftTerm(bwal.st.GetTerm())`, at the continuation point's term
  wp_apply (getTerm_hsOptG hC.hGTh hp' σ'.hs) $$ []
  · iexact Hst'
  try wp_auto
  rw [hci]
  try wp_auto
  ihave HPm := HPm $$ %w' %σ' %Hs' HPA HCIr
  wp_apply (hC.hSRT ci γ P rt σ'.hs.Term' iprop(RT ∗ R ∗ hL.PostWA w' σ' Hs')) $$ [Hrt HPm HRT]
    as ⟨Hrt, HRT, HR, HPA⟩
  · iframe HisCI Hrt
    iintro %k %t HP
    imod HPm $$ %k %t HRT HP with ⟨HP', HRT, HR, HPA⟩
    imodintro
    iframe HP' HRT HR HPA
  try wp_auto
  -- the records back
  ihave Hbw : («$r0_ptr» ↦ bootstrappedWAL.mk cfg.Logger' true w' hp' esl' sp' mp' : IProp GF)
      $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
  · iapply typedPointsto_combine _ _ _ Hbwnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hmp : (mp ↦ snapshotMetadata.mk id cid : IProp GF) $$ [MnodeID MclusterID]
  · iapply typedPointsto_combine _ _ _ Hmpnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hmp : (mp' ↦ snapshotMetadata.mk id cid : IProp GF) $$ [Hmp Hmpn]
  · icases Hmpn with (%hmp | Hmpn)
    · subst hmp; iexact Hmp
    · iexact Hmpn
  ihave Hbp : (bp ↦{bdq} bb : IProp GF) $$ [BbeHooks Bbe Bci BbeExist Bsnapshot]
  · iapply typedPointsto_combine _ _ _ Hbpnn
    simp only [TypedPointsto.typedPointstoDef, hci]
    iframe
  iapply HΦ
  iright
  isplitr
  · ipureintro; rfl
  iexists σ', Hs', w', hp', esl', sp', mp', esL', ents'
  iframe Hbw Hbp Hsnap Hsn HRT Hrt HR Hfr Hmp Hst' Hesl' Hents' HPA HKrB HCIr
  ipureintro; exact hpure

open Robust in
/-- (4(b) A6, sweep19 Table 5; #92 (C) route (ii)) **The restart's open-WAL post at catch-up's continuation point**
(`PostH` of `bootstrap.wp_restartKeptCore` in the store's ahead instance): either case (A)'s handle (`walRestartPostRA`
at the new history `Hs'`: code's view `Qa h Hs'` and its synced mark; settled by `walHistLaws`' (settle)), or case
(B)'s reopened handle, already settled (`walRestartPostH2` at the closed phase of `Hs'`), with code's view of `Hs'` and
its synced mark. -/
def catchUpPostH (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) (o : WalRPh)
    (md : WalMeta) (Qa : WalH GF → WalHist → IProp GF) (σ' : StorContents) (Hs' : WalHist) (h : WalH GF) :
    IProp GF :=
  iprop(Robust.walRestartPostRA a X γw γk γhw γhw2 γnm γds tok Qa o Hs' md h ∨
     (∃ (c2 : StorContents) (H2 : List StorContents), ⌜c2 :: H2 = walReadsOf Hs' ∧ walRead Hs' = some σ'⌝ ∗
       walRestartPostH2 X γw γhw γhw2 tok (o.closedAt md Hs' c2 H2) md h ∗ Qa h Hs' ∗
       Robust.walHSyncedLb h Hs'.length))

open Robust in
/-- (4(b) A4, G7) **What catch-up's `PostWA` says when the continuation point moved** (read without consuming it):
the ahead arm's raft term `rt`, nonzero and certified at `i`, its conf state of `D` and `catchUpRes`. -/
theorem catchUpPostWA_facts (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF)
    (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) (o : WalRPh) (σ : StorContents)
    (md : WalMeta) (cl : Cluster) (i t : w64) (D : backend.Data) (Qa : WalH GF → WalHist → IProp GF) (w : Loc)
    (σ' : StorContents) (Hs' : WalHist) (hne : σ' ≠ σ) :
    Robust.catchUpPostWA cfg a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D Qa w σ' Hs' ⊢
      (∃ (rt : w64) (cs : ConfStateM) (al : Bool),
        ⌜rt ≠ W64 0 ∧ v3ConfStateIs D cs ∧ (σ', Hs') = catchUpRes σ o.Hs i t rt cs al⌝ ∗ □ srvRtCert cl i rt) ∗
      Robust.catchUpPostWA cfg a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D Qa w σ' Hs' := by
  iintro HP
  iunfold Robust.catchUpPostWA at HP
  icases HP with (⟨%he, -⟩ | ⟨%rt, %cs, %al, %hp, #Hc, Har⟩)
  · exact absurd he.1 hne
  isplitr
  · iexists rt, cs, al; iframe Hc; ipureintro; exact hp
  iunfold Robust.catchUpPostWA
  iright
  iexists rt, cs, al
  iframe Hc Har
  ipureintro; exact hp

open Robust in
/-- (4(b) A4, G7) **Catch-up's `PostWA` as the restart's open-WAL post** (`hPostWA`, at `catchUpPostH`), when the
continuation point moved: case (A)'s handle as it is, case (B)'s reopen settled (`walOpenPost2`'s read is `σ'`'s,
and the reopen's history needs no drop, `catchUpRes_restartHist`). -/
theorem catchUpPostWA_post (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF)
    (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) (o : WalRPh) (σ : StorContents)
    (md : WalMeta) (cl : Cluster) (i t : w64) (D : backend.Data) (Qa : WalH GF → WalHist → IProp GF) (w : Loc)
    (σ' : StorContents) (Hs' : WalHist) (hne : σ' ≠ σ) (hσ : walRead o.Hs = some σ) (hc : σ.commit < uint.nat i)
    (hrd : walRead Hs' = some σ') :
    Robust.catchUpPostWA cfg a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D Qa w σ' Hs' ⊢
      bootWalPostG cfg a o.ic.1 o.ic.2 σ' Hs' (catchUpPostH a X γw γk γhw γhw2 γnm γds tok o md Qa σ' Hs') w := by
  iintro HP
  iunfold Robust.catchUpPostWA at HP
  icases HP with (⟨%he, -⟩ | ⟨%rt, %cs, %al, %hp, -, Har⟩)
  · exact absurd he.1 hne
  obtain ⟨-, -, hres⟩ := hp
  have hnd : walRestartHist Hs' = Hs' := by
    have h := catchUpRes_restartHist (t := t) (rt := rt) (cs := cs) (al := al) hσ hc
    rw [← hres] at h; exact h
  unfold bootWalPostG catchUpPostH
  iunfold walOpenPost2 at Har
  icases Har with (⟨%h, %ha, Hok, HRA⟩ | ⟨%c2, %H2, %hc2, %h, %σ0, Hsh, %hh, Hst, Hg, HQ, Hsy, Hok⟩)
  · iexists h
    iframe Hok
    isplitr
    · ipureintro; exact ha
    ileft; iframe HRA
  · obtain ⟨ha, hinc, hmd, hmd', hσ0⟩ := hh
    have he : σ0 = σ' := Option.some.inj (hσ0.symm.trans hrd)
    subst he
    iexists h
    iframe Hok
    isplitr
    · ipureintro; exact ha
    iright
    iexists c2, H2
    isplitr
    · ipureintro; exact ⟨hc2, hrd⟩
    have hnd' : walRestartHist (o.closedAt md Hs' c2 H2).Hs = Hs' := hnd
    isplitl [Hsh Hst Hg]
    rotate_left
    · iapply (show Qa h (walRestartHist (o.closedAt md Hs' c2 H2).Hs) ∗
          Robust.walHSyncedLb h (walRestartHist (o.closedAt md Hs' c2 H2).Hs).length ⊢
          Qa h Hs' ∗ Robust.walHSyncedLb h Hs'.length by rw [hnd'] <;> exact BIBase.Entails.rfl)
      iframe HQ Hsy
    unfold walRestartPostH2
    have hdw : (o.closedAt md Hs' c2 H2).drop.w = (o.closedAt md Hs' c2 H2).w :=
      walAbsDrop_of_restartHist hnd (o.closedAt md Hs' c2 H2).w
    rw [hdw]
    iframe Hst Hg
    isplitl [Hsh]
    · iright; iexact Hsh
    ipureintro; exact ⟨hinc, hmd, hmd'⟩

/-- (4(b) A4, G1 (iii)) **The kept backend lent to catch-up's case (B) read, and given back pooled**: from the
constructor's idle post (`bootBackendNewMIn`) and the thread's token, the members buckets' idle part, the reader
pool (`bootRdToks_split` + `bkRPool_intro`) and the members buckets' `rbNoClaim` (`rbClaimToks_noClaim`, given up for
good) as catch-up's `catchUpBkAt` (what `buildConfStateFromV3store` takes), the spare slot with an open share as the
meta reader's `metaSlot`; both back give the pooled post (`bootBackendPoolM`, what `bootRestartG.walMid` returns) and
the thread's token. `bootRestartG.confState_wp`'s steps up to the pool, and back. -/
theorem bootBackendNewMIn_lend (hT : threadBound GF ≤ backend.rdPoolN) (E : CoPset) (cl : Cluster) (N : Nat)
    (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data) (tg : Option Fs.Ino) (Ir : backend.BNames → IProp GF)
    (be : GoInterface)
    (hpure : be = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
      membership.membersDecode (backend.rbData d.P D) ∧
      (membership.membersOfBk (backend.rbData d.P D)).1 ≠ ∅ ∧ d.P.has mvcc.membersBI ∧
      d.P.has mvcc.membersRemovedBI ∧
      (D.lookup go!"members").getD ∅ = ((backend.rbData d.P D).lookup go!"members").getD ∅) :
    bootBackendNewMIn (GF := GF) cl N γA d D tg Ir ∗ threadTok ⊢ |={E}=>
      Robust.catchUpBkAt D d (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR cl γA.ph d.γB d.P (Ir d.γB)))
        (backend.rbData d.P D) be ∗ metaSlot d.γB d.P d.be ∗
      (Robust.catchUpBkAt D d (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR cl γA.ph d.γB d.P (Ir d.γB)))
          (backend.rbData d.P D) be -∗ metaSlot d.γB d.P d.be -∗
        bootBackendPoolM cl N γA d D tg Ir ∗ threadTok) := by
  iintro ⟨Hn, Htok⟩
  iunfold bootBackendNewMIn at Hn
  iunfold backend.newPostKMIn at Hn
  icases Hn with ⟨#HB, HSC, HK, HV, HH, HRB, HRd, HDl, HFk, HSr, HCl⟩
  icases (backend.rbOwnIn_split_compl d.γB membership.memberBkts (backend.rbData d.P D)).1 $$ HRB
    with ⟨HRm, HRo⟩
  imod bootRdToks_split hT E d.γB d.P d.be $$ HRd with ⟨#HPool, HrT, HrA, HrS⟩
  iunfold bootLeft at HK
  icases HK with ⟨Hwb, HO⟩
  icases (backend.bOpen_one_pool d.γB).1 $$ HO with ⟨HOh, HOp, HOs⟩
  icases backend.bkRPool_intro d.γB d.P d.be $$ [HOp] with ⟨HkP, HO1, HO2⟩
  · iframe HOp; iexact HPool
  ihave HCl := (backend.rbClaimToks_set d.γB d.P (fun _ => True)
    (fun n => membership.memberBkts n ∨ ¬ membership.memberBkts n)
    (fun n => ⟨fun _ => Classical.em _, fun _ => trivial⟩)).1 $$ HCl
  icases (backend.rbClaimToks_split d.γB d.P membership.memberBkts (fun n => ¬ membership.memberBkts n)
    (fun _ h1 h2 => h2 h1)).1 $$ HCl with ⟨HClM, HCl⟩
  imod backend.rbClaimToks_noClaim d.γB d.P membership.memberBkts E $$ HClM with #HnNC
  imodintro
  isplitl [HkP Htok HRm]
  · iunfold Robust.catchUpBkAt
    iframe HB HkP Htok HnNC HRm
    ipureintro; exact hpure
  isplitl [HrT HO1]
  · iunfold metaSlot; iframe HrT HO1
  iintro Hbk Hm
  iunfold Robust.catchUpBkAt at Hbk
  icases Hbk with ⟨-, -, HkP, Htok, -, HRm⟩
  iunfold metaSlot at Hm
  icases Hm with ⟨HrT, HO1⟩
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
  iframe Htok
  iunfold bootBackendPoolM
  iunfold bootNewPoolM
  iframe HB HSC HV HH HRB HPool HrT HrA HrS HDl HFk HSr HCl HnNC
  iunfold bootLeft
  iframe Hwb HO

end spec

section ahead
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable [walpb_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [raftpb_sem : go_etcd_io.raft.v3.raftpb.Assumptions]

/-- (4(b) A4, G7) **Catch-up's final hard state's term certifies the backend's index**: `catchUpHS`'s term is the
ahead raft term `rt` (certified, `□ srvRtCert cl i rt`), the backend's entry term `t` (then `t = rt`: a committed
entry's term is at most a certified raft term, `srvCIPair_rtCert_termLe`), or the files' term `σ.hs.Term' ≥ rt` (the
certificate moves up with the files' own, `srvRtCert_mono_term`; `0 < σ.commit` rules out its zero case). -/
theorem catchUp_termCert (cl : Cluster) (σ : StorContents) (i t rt : w64) (hc : 0 < σ.commit)
    (hrt : rt ≠ W64 0) :
    isCluster (GF := GF) cl srvClusterN ∗ srvCIPair cl i t ∗ □ srvRtCert cl i rt ∗
      (⌜σ.hs.Commit' = W64 0⌝ ∨ □ srvRtCert cl σ.hs.Commit' σ.hs.Term') ⊢
      |={⊤}=> □ srvRtCert cl i (catchUpHS σ.hs i t rt).Term' := by
  iintro ⟨#Hcl, #Hp, #Hc, #HrtC⟩
  ihave #Hσ : (□ (⌜uint.nat rt ≤ uint.nat σ.hs.Term'⌝ -∗ srvRtCert (GF := GF) cl i σ.hs.Term')) $$ []
  · iintro !> %hle
    icases HrtC with (%h0 | #HrtC)
    · exfalso
      have h0' : σ.commit = 0 := by unfold StorContents.commit; rw [h0]; rfl
      omega
    iunfold srvRtCert at HrtC
    icases HrtC with ⟨%c', #Hct, -⟩
    iapply srvRtCert_mono_term cl i rt σ.hs.Term' c' (by word) $$ Hc Hct
  by_cases h1 : uint.nat t < uint.nat rt
  · by_cases h2 : uint.nat σ.hs.Term' < uint.nat rt
    · rw [show (catchUpHS σ.hs i t rt).Term' = rt by unfold catchUpHS; simp [h1, h2]]
      imodintro; iexact Hc
    · rw [show (catchUpHS σ.hs i t rt).Term' = σ.hs.Term' by unfold catchUpHS; simp [h1, h2]]
      imodintro; iintro !>; iapply Hσ; ipureintro; omega
  · by_cases h2 : uint.nat σ.hs.Term' < uint.nat t
    · rw [show (catchUpHS σ.hs i t rt).Term' = t by unfold catchUpHS; simp [h1, h2]]
      imod srvCIPair_rtCert_termLe cl i t rt ⊤ CoPset.subseteq_top hrt $$ [] with %hle
      · iframe Hcl Hp Hc
      have ht : t = rt := by word
      subst ht
      imodintro; iexact Hc
    · rw [show (catchUpHS σ.hs i t rt).Term' = σ.hs.Term' by unfold catchUpHS; simp [h1, h2]]
      imodintro; iintro !>; iapply Hσ; ipureintro; omega

/-- `catchUpRes`'s hard state is `catchUpHS`'s. -/
theorem catchUpRes_hs (σ : StorContents) (Hs : WalHist) (ci t rt : w64) (cs : ConfStateM) (al : Bool) :
    (catchUpRes σ Hs ci t rt cs al).1.hs = catchUpHS σ.hs ci t rt := by
  unfold catchUpRes; split <;> rfl

open Robust in
include wal_sem os_sem ioutil_sem walpb_sem raftpb_sem in
/-- (4(b) A4, sweep19 G8) **The ahead instance of `bootRestartG.walMid`** (the store's, `σ.commit < i`): A1's
`bootstrapWALFromSnapshot.wp_filesLentA` over the store's lens (`bootRestartG.lensA_storeR` at the kept backend's names
`(γA, d)`), the backend lent to catch-up's read and given back pooled (`bootBackendNewMIn_lend`), the meta view
through the boot window (`bootLend`) with its raft-term reads certified (`metaRkOk_rkCert`), the read pinned to the
contract's `(i, t)` (`pureMeta_readCIAU_eq`), and `SetRaftTerm`'s raise certified at catch-up's final term
(`catchUp_termCert`). Code's witness carries the caller's `Kw`: its state at the restart history, the hook, the
slot's quarter of `γhw2`, the cluster and the backend's pair. -/
theorem bootRestartG.walMid_ahead (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG))
    (hC : bootRestartG.callees (GF := GF) (hG := hG)) [inj : go.BasicIntoValInj]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF)
    (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (hX : walDropStable X) (γw γk γhw γhw2 γnm γds : GName)
    (tok : IProp GF) [Timeless tok]
    (o : WalRPh) (σ : StorContents) (md : WalMeta) (c : StorContents) (H : List StorContents) (m : Nat)
    (ho : o.w = .made md (c :: H) m) (hdr : o.dr = false) (hσ : walRead o.Hs = some σ) (hc : 0 < σ.commit)
    (hrf : walReadFacts σ) (hdir : a.dir = cfg.DedicatedWALDir') (hdne : a.dir ≠ [])
    (cl : Cluster) (N : Nat) (i : w64) (D : backend.Data) (Qa : WalH GF → WalHist → IProp GF)
    (Ns : Namespace) (Pc : IProp GF) (Pshut : WalHist → IProp GF) (hNs : (↑walStoreN : CoPset) ⊆ ⊤ \ ↑Ns)
    (hHf : ∃ d, walFilesFactsC o.ic.1 o.ic.2 σ o.Hs d) (hi : uint.nat i ≤ 2 ^ 61 - 1)
    (hX2 : ∀ (Hs2 : WalHist) (c2 : StorContents) (H2 : List StorContents),
      (∃ (rt : w64) (cs : ConfStateM) (al : Bool), Hs2 = (catchUpRes σ o.Hs i (metaTermOf D) rt cs al).2) →
      ¬ catchUpInLogσ σ (uint.nat i) (metaTermOf D) → c2 :: H2 = walReadsOf Hs2 →
      X o.drop.w ⊢ X (o.closedAt md Hs2 c2 H2).w)
    (hDm : ∀ (bk : GMap GoString backend.BktData) (keys : List w64), membership.membersDecode bk →
      (D.lookup go!"members").getD ∅ = (bk.lookup go!"members").getD ∅ →
      (∀ k, k ∈ keys ↔ ((membership.membersOfBk bk).1 !! k).isSome) → keys.Nodup → keys.length < 2 ^ 32)
    (hbkF : ∀ d : mvcc.KBReal, membership.membersDecode (backend.rbData d.P D) ∧
      (membership.membersOfBk (backend.rbData d.P D)).1 ≠ ∅)
    (i0 : Fs.Ino) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (hF : cfg.ForceNewCluster' = false) (hU : cfg.UnsafeNoFsync' = false) (hDD : cfg.DataDir'.length < 2 ^ 60)
    (hb0 : σ.b = 0 → σ.base.term' = W64 0) (hahead : σ.commit < uint.nat i)
    (hT : threadBound GF ≤ backend.rdPoolN) :
    bootRestartG.walMid (GF := GF) (hG := hG) cfg cl N i D σ o.Hs
      iprop(walRWB γw γk γhw γhw2 iprop(Pc ∗ walHistLaws Ns a γhw γhw2 o.Hs cl σ i (metaTermOf D) D Pc Pshut Qa) o ∗
        (walHistLaws Ns a γhw γhw2 o.Hs cl σ i (metaTermOf D) D Pc Pshut Qa ∗
          isCluster cl srvClusterN ∗ srvCIPair cl i (metaTermOf D)))
      iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗
        walAreaInv a) a o.ic.1 o.ic.2 i0 Lk Ir
      (catchUpRel σ o.Hs i (metaTermOf D) D) (catchUpPostH a X γw γk γhw γhw2 γnm γds tok o md Qa) := by
  intro bkl bk co qp γA cil d hm0 hbD
  iintro %Φ ⟨#Hpkg, #Hzlg, #HrtC, Hbk, Hsnap, ⟨Hw, #HHL, #HisC, #Hpair⟩, #HSl, Hfh, Harea, Hrows,
    #HmR, Hnew, Htok⟩ HΦ
  icases HSl with ⟨#Hst, #Hai⟩
  icases walAreaHeld_facts a qp $$ Harea with ⟨Harea, %har⟩
  obtain ⟨hia, hca, hpf⟩ := har
  have hi0 : γA.m0.1 ≠ W64 0 := by
    rw [hm0]; intro h; simp only at h; subst h; simp at hahead
  iunfold bootBackendRowsRX at Hrows
  iNamed Hrows
  icases Hthr with ⟨%k, Hat, %hk, #Hsup⟩
  have hs : bootWinSt γA ⟨k, γA.m0.1, W64 0, false⟩ := ⟨rfl, hk.symm⟩
  obtain ⟨hbe, -, -, -, -, -, -, -, -, -, -, hmb, hmrb, -⟩ := id Hbe
  -- the meta view: the boot window's, its raft-term reads certified
  iunfold bootMetaAtR at HmR
  icases HmR with ⟨-, #HmbR⟩
  ihave #HL := bootLend (Lk := Lk) γA ⟨k, γA.m0.1, W64 0, false⟩ hs $$ Hcons
  ihave #Hmb := isMetaBackend_gate bk.be' (⊤ \ ↑applyN) (pureMeta γA.m0) (bootView γA)
    (metaSlot d.γB d.P d.be) iprop(token γA.pend ∗ metaSlot d.γB d.P d.be)
    (applyThread γA ⟨k, γA.m0.1, W64 0, false⟩) $$ HL HmbR
  ihave #Hmb2 := isMetaBackend_monoR bk.be' (⊤ \ ↑applyN) (pureMeta γA.m0)
    iprop(metaSlot d.γB d.P d.be ∗ applyThread γA ⟨k, γA.m0.1, W64 0, false⟩)
    iprop(iprop(token γA.pend ∗ metaSlot d.γB d.P d.be) ∗ applyThread γA ⟨k, γA.m0.1, W64 0, false⟩)
    (rkBootView cl γA) (rkCert cl) $$ [] Hmb
  · iintro !> %x Hx
    iunfold rkBootView at Hx
    iapply metaRkOk_rkCert $$ Hx
  ihave #Hrd := pureMeta_readCIAU_eq (GF := GF) γA.m0 hi0 (⊤ \ ↑applyN)
  -- the backend lent to catch-up's read
  imod bootBackendNewMIn_lend hT ⊤ cl N γA d D (some i0) Ir bk.be'
    ⟨hbe, (hbkF d).1, (hbkF d).2, hmb, hmrb, rbData_members d D⟩ $$ [Hnew Htok] with ⟨HKrB, Hslot, Hback⟩
  · iframe Hnew Htok
  -- the store's lens at the kept backend's names
  obtain ⟨hL, hLP⟩ : ∃ hL : bootRestartG.lensA (GF := GF) (hG := hG) walStoreN
      (walRWB γw γk γhw γhw2 iprop(Pc ∗ walHistLaws Ns a γhw γhw2 o.Hs cl σ i (metaTermOf D) D Pc Pshut Qa))
      (walClosedRowsX a X) (fun _ => iprop(True))
      iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗
        walAreaInv a) a o.ic.1 o.ic.2 o.iw σ o.Hs o o.drop
      (bootWalPostG cfg a o.ic.1 o.ic.2 σ o.Hs (walRestartPostR a X γw γk γhw γhw2 γnm γds tok Qa o md))
      iprop(walHistLaws Ns a γhw γhw2 o.Hs cl σ i (metaTermOf D) D Pc Pshut Qa ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ walAreaInv a)
      (catchUpBkAt D d (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR cl γA.ph d.γB d.P (Ir d.γB)))
        (backend.rbData d.P D))
      (rkCert cl) (fun m => iprop(⌜m = γA.m0⌝)),
      hL.PostWA = catchUpPostWA cfg a X γw γk γhw γhw2 γnm γds tok o σ md cl i (metaTermOf D) D Qa := ⟨bootRestartG.lensA_storeR hStep hC cfg a X hX γw γk γhw γhw2 γnm γds tok o σ md c H m ho hdr hσ hc hrf
    hdir cl i (metaTermOf D) D d (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR cl γA.ph d.γB d.P (Ir d.γB)))
    (backend.rbData d.P D) Qa (fun m => iprop(⌜m = γA.m0⌝)) (rkCert cl) Ns Pc Pshut hNs
    (fun m => by iintro %h; ipureintro; rw [h, hm0])
    (fun ci rt => by
      change iprop(⌜rt ≠ W64 0⌝ ∗ srvRtCert cl ci rt) ⊢ _
      iintro ⟨%h, #Hc⟩; imodintro; iframe Hc; ipureintro; exact h)
    hHf hi ⟨hia, hca, hpf⟩ hdne hX2 hDm, rfl⟩
  iapply wp_fupd
  wp_apply (bootstrapWALFromSnapshot.wp_filesLentA hC walStoreN
      (walRWB γw γk γhw γhw2 iprop(Pc ∗ walHistLaws Ns a γhw γhw2 o.Hs cl σ i (metaTermOf D) D Pc Pshut Qa)) (walClosedRowsX a X)
      (fun _ => iprop(True))
      iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗
        walAreaInv a) a o.ic.1 o.ic.2 o.iw σ o.Hs o o.drop
      (bootWalPostG cfg a o.ic.1 o.ic.2 σ o.Hs (walRestartPostR a X γw γk γhw γhw2 γnm γds tok Qa o md))
      iprop(walHistLaws Ns a γhw γhw2 o.Hs cl σ i (metaTermOf D) D Pc Pshut Qa ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ walAreaInv a)
      (catchUpBkAt D d (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR cl γA.ph d.γB d.P (Ir d.γB)))
        (backend.rbData d.P D))
      (rkCert cl) (fun m => iprop(⌜m = γA.m0⌝)) hL cfg bkl (DFrac.own 1) bk (DFrac.own 1)
      (some ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩) qp (⊤ \ ↑applyN)
      (pureMeta γA.m0) iprop(metaSlot d.γB d.P d.be ∗ applyThread γA ⟨k, γA.m0.1, W64 0, false⟩)
      iprop(iprop(token γA.pend ∗ metaSlot d.γB d.P d.be) ∗ applyThread γA ⟨k, γA.m0.1, W64 0, false⟩)
      cil γA.ci (srvCIP cl γA.reg γA.dn) (W64 0) iprop(True) hF hU hdir hdne hia hca hpf Hci rfl hrf)
    $$ [Hbk Hsnap Hfh Hw Harea Hslot Hat Hrt HKrB]
    as %bwl %err Hp
  · simp only [snapOptCC]
    iframe Hbk Hsnap Hfh Hw Harea Hzlg HisCI Hrt HKrB
    isplitr
    · iframe Hst Hai
    isplitr
    · iexact Hmb2
    isplitl [Hslot Hat]
    · iframe Hslot Hat
    isplitr
    · iintro !>; iexact Hrd
    isplitr
    · iintro !> %_ _ _; ipureintro; exact hDD
    isplitr
    · iframe HHL Hpkg Hai
    -- `SetRaftTerm`'s raise, at catch-up's final term
    iintro %w %σ' %Hs' HPA HCIr %kk %tt HRT HP
    icases HCIr with (⟨%mm, %hmm, %hle⟩ | ⟨%ci', %ciT, %rt', %hcf, %hcc⟩)
    · exfalso
      rw [hmm, hm0] at hle
      simp only at hle
      have : σ.commit = uint.nat σ.hs.Commit' := rfl
      omega
    obtain ⟨hci', -, cs0, al0, hres0⟩ := hcc
    have hσ'c : σ'.hs.Commit' = i := by
      rw [show σ' = (catchUpRes σ o.Hs ci' ciT rt' cs0 al0).1 from congrArg Prod.fst hres0, catchUpRes_hs,
        catchUpHS_commit]
      have := congrArg Prod.fst hcf; rw [hm0] at this; exact this
    have hne : σ' ≠ σ := by
      intro he; rw [he] at hσ'c
      have : σ.commit = uint.nat σ.hs.Commit' := rfl
      rw [hσ'c] at this; omega
    rw [hLP]
    icases catchUpPostWA_facts cfg a X γw γk γhw γhw2 γnm γds tok o σ md cl i (metaTermOf D) D Qa w σ' Hs' hne
      $$ HPA with ⟨⟨%rt, %cs, %al, %hp, #Hc⟩, HPA⟩
    obtain ⟨hrt, -, hres⟩ := hp
    have hσ'hs : σ'.hs = catchUpHS σ.hs i (metaTermOf D) rt := by
      rw [show σ' = (catchUpRes σ o.Hs i (metaTermOf D) rt cs al).1 from congrArg Prod.fst hres, catchUpRes_hs]
    imod catchUp_termCert cl σ i (metaTermOf D) rt hc hrt $$ [] with #Hcert
    · iframe HisC Hpair Hc HrtC
    have hle0 : uint.nat γA.m0.1 ≤ uint.nat i := by rw [hm0]; exact Nat.le_refl _
    ihave Hrs := srvCIP_raiseBoot (Lk := Lk) cl γA i σ'.hs.Term' hle0 (metaSlot d.γB d.P d.be)
      ⟨k, γA.m0.1, W64 0, false⟩ $$ Hcons [Hcert]
    · iright; rw [hσ'hs]; iexact Hcert
    imod Hrs $$ %kk %tt HRT HP with ⟨HP', HRT, HR⟩
    imodintro
    iframe HP' HRT HR HPA
  icases Hp with (⟨%herr, Hbk, -, ⟨Hslot, -⟩, -, HKrB⟩ |
    ⟨%herr, %σ', %Hs', %w, %hp, %esl, %sp', %mp, %esL, %ents, %hpure, #HCIr, Hbw, Hbk, Hsnap, Hsn, ⟨Hslot, Hat⟩,
      Hrt, -, Hfr, Hmp, #Hhs, #Hesl, #Hents, HPA, HKrB⟩)
  · -- catch-up's error: the backend back, pooled
    ihave Hb := Hback $$ HKrB Hslot
    icases Hb with ⟨Hpool, Htok⟩
    imodintro
    iapply HΦ
    iframe Htok
    ileft
    iframe Hbk Hpool
    ipureintro; exact herr
  -- `nil`: the read is the contract's `(i, t)`, so the continuation point moved
  icases HCIr with (⟨%mm, %hmm, %hle⟩ | ⟨%ci', %ciT, %rt', %hcf, %hcc⟩)
  · exfalso
    rw [hmm, hm0] at hle
    simp only at hle
    have : σ.commit = uint.nat σ.hs.Commit' := rfl
    omega
  obtain ⟨hents, hsz, d', hfc, -, -⟩ := hpure
  obtain ⟨-, -, cs0, al0, hres0⟩ := hcc
  have hσ'c : σ'.hs.Commit' = i := by
    rw [show σ' = (catchUpRes σ o.Hs ci' ciT rt' cs0 al0).1 from congrArg Prod.fst hres0, catchUpRes_hs,
      catchUpHS_commit]
    have := congrArg Prod.fst hcf; rw [hm0] at this; exact this
  have hne : σ' ≠ σ := by
    intro he; rw [he] at hσ'c
    have : σ.commit = uint.nat σ.hs.Commit' := rfl
    rw [hσ'c] at this; omega
  rw [hLP]
  icases catchUpPostWA_facts cfg a X γw γk γhw γhw2 γnm γds tok o σ md cl i (metaTermOf D) D Qa w σ' Hs' hne
    $$ HPA with ⟨⟨%rt, %cs, %al, %hp, #Hc⟩, HPA⟩
  obtain ⟨hrt, hv3, hres⟩ := hp
  have hσ'e : σ' = (catchUpRes σ o.Hs i (metaTermOf D) rt cs al).1 := congrArg Prod.fst hres
  have hσ'hs : σ'.hs = catchUpHS σ.hs i (metaTermOf D) rt := by rw [hσ'e, catchUpRes_hs]
  imod catchUp_termCert cl σ i (metaTermOf D) rt hc hrt $$ [] with #Hcert
  · iframe HisC Hpair Hc HrtC
  have hrd : walRead Hs' = some σ' := hfc.2.1
  have hrf' : walReadFacts σ' := by rw [hσ'e]; exact (catchUpRes_facts hrf hahead hi).1
  have hb0' : σ'.b = 0 → σ'.base.term' = W64 0 := by
    have h1 := hσ'e
    unfold catchUpRes at h1
    split at h1
    · subst h1; exact hb0
    · subst h1
      intro hb
      exfalso
      simp [StorContents.b] at hb
      rw [hb] at hahead; simp at hahead
  ihave HPW := catchUpPostWA_post cfg a X γw γk γhw γhw2 γnm γds tok o σ md cl i (metaTermOf D) D Qa w σ' Hs' hne
    hσ hahead hrd $$ HPA
  ihave Hb := Hback $$ HKrB Hslot
  icases Hb with ⟨Hpool, Htok⟩
  ihave Hez : entsPtsZ true esl DFrac.discard σ'.ents $$ [Hents]
  · iunfold entsPtsZ
    iexists esL
    isplitr
    · iexact Hesl
    rw [← hents]
    iapply walEntsIn_entRZ esL ents hsz $$ Hents
  ihave Hrt : ciRaftTerm γA.ci σ'.hs.Term' $$ [Hrt]
  · rw [rtMax_zero_left]; iexact Hrt
  ihave #Hcert' : (□ srvRtCert cl σ'.hs.Commit' σ'.hs.Term') $$ []
  · rw [hσ'c, hσ'hs]; iexact Hcert
  ihave Hsn' : (|==> ∃ co' : Option CSC, snapCCcs sp' ⟨co', some σ'.base.index', some σ'.base.term', []⟩)
    $$ [Hsnap Hsn]
  · icases Hsn with (⟨%hsp, %hbase⟩ | Hsn)
    · subst hsp
      simp only [snapOptCC]
      imod ownSnapCC_snapCCcs bk.snapshot' _ $$ Hsnap with Hsnap
      imodintro
      iexists co
      rw [hbase]
      iexact Hsnap
    · imodintro; iexact Hsn
  imod Hsn' with ⟨%co', Hsn'⟩
  imodintro
  iapply HΦ
  iframe Htok
  iright
  isplitr
  · ipureintro; exact herr
  iexists σ', Hs', w, hp, esl, mp, sp', co'
  isplitr
  · ipureintro; exact ⟨Or.inr ⟨hahead, rt, cs, al, hrt, hv3, hres⟩, hrf', hb0'⟩
  iframe Hbw Hbk Hsn' Hpool Hfr Hmp Hhs Hez HPW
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
  iright; iexact Hcert'

end ahead

end EtcdGrove
end Perennial
