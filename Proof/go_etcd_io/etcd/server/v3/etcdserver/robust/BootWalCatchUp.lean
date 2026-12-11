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
/-- (4(b) A6, sweep19 Table 5) **The restart's open-WAL post at catch-up's continuation point** (`PostH` of
`bootstrap.wp_restartKeptCore` in the store's ahead instance): the caller's state at the new history `Hs'`, and either
case (A)'s handle (`walRestartPostRA` at `Hs'`, with the slot's quarter of `γhw2` to settle it), or case (B)'s reopened
handle, already settled (`walRestartPostH2` at the closed phase of `Hs'`). -/
def catchUpPostH (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) (o : WalRPh)
    (md : WalMeta) (Qa : WalHist → IProp GF) (σ' : StorContents) (Hs' : WalHist) (h : WalH GF) : IProp GF :=
  iprop(Qa Hs' ∗
    ((Robust.walRestartPostRA a X γw γk γhw γhw2 γnm γds tok o Hs' md h ∗ walHdlQ γhw2) ∨
     (∃ (c2 : StorContents) (H2 : List StorContents), ⌜c2 :: H2 = walReadsOf Hs' ∧ walRead Hs' = some σ'⌝ ∗
       walRestartPostH2 X γw γhw γhw2 tok (o.closedAt md Hs' c2 H2) md h)))

open Robust in
/-- (4(b) A4, G7) **What catch-up's `PostWA` says when the continuation point moved** (read without consuming it):
the ahead arm's raft term `rt`, nonzero and certified at `i`, its conf state of `D` and `catchUpRes`. -/
theorem catchUpPostWA_facts (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF)
    (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) (o : WalRPh) (σ : StorContents)
    (md : WalMeta) (cl : Cluster) (i t : w64) (D : backend.Data) (Qa : WalHist → IProp GF) (w : Loc)
    (σ' : StorContents) (Hs' : WalHist) (hne : σ' ≠ σ) :
    Robust.catchUpPostWA cfg a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D Qa w σ' Hs' ⊢
      (∃ (rt : w64) (cs : ConfStateM) (al : Bool),
        ⌜rt ≠ W64 0 ∧ v3ConfStateIs D cs ∧ (σ', Hs') = catchUpRes σ o.Hs i t rt cs al⌝ ∗ □ srvRtCert cl i rt) ∗
      Robust.catchUpPostWA cfg a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D Qa w σ' Hs' := by
  iintro HP
  iunfold Robust.catchUpPostWA at HP
  icases HP with (⟨%he, -⟩ | ⟨%rt, %cs, %al, %hp, #Hc, HQ, Har⟩)
  · exact absurd he.1 hne
  isplitr
  · iexists rt, cs, al; iframe Hc; ipureintro; exact hp
  iunfold Robust.catchUpPostWA
  iright
  iexists rt, cs, al
  iframe Hc HQ Har
  ipureintro; exact hp

open Robust in
/-- (4(b) A4, G7) **Catch-up's `PostWA` as the restart's open-WAL post** (`hPostWA`, at `catchUpPostH`), when the
continuation point moved: case (A)'s handle as it is, case (B)'s reopen settled (`walOpenPost2`'s read is `σ'`'s,
and the reopen's history needs no drop, `catchUpRes_restartHist`). -/
theorem catchUpPostWA_post (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF)
    (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) (o : WalRPh) (σ : StorContents)
    (md : WalMeta) (cl : Cluster) (i t : w64) (D : backend.Data) (Qa : WalHist → IProp GF) (w : Loc)
    (σ' : StorContents) (Hs' : WalHist) (hne : σ' ≠ σ) (hσ : walRead o.Hs = some σ) (hc : σ.commit < uint.nat i)
    (hrd : walRead Hs' = some σ') :
    Robust.catchUpPostWA cfg a X γw γk γhw γhw2 γnm γds tok o σ md cl i t D Qa w σ' Hs' ⊢
      bootWalPostG cfg a o.ic.1 o.ic.2 σ' Hs' (catchUpPostH a X γw γk γhw γhw2 γnm γds tok o md Qa σ' Hs') w := by
  iintro HP
  iunfold Robust.catchUpPostWA at HP
  icases HP with (⟨%he, -⟩ | ⟨%rt, %cs, %al, %hp, -, HQ, Har⟩)
  · exact absurd he.1 hne
  obtain ⟨-, -, hres⟩ := hp
  have hnd : walRestartHist Hs' = Hs' := by
    have h := catchUpRes_restartHist (t := t) (rt := rt) (cs := cs) (al := al) hσ hc
    rw [← hres] at h; exact h
  unfold bootWalPostG catchUpPostH
  iunfold walOpenPost2 at Har
  icases Har with (⟨⟨%h, %ha, Hok, HRA⟩, Hq2⟩ | ⟨%c2, %H2, %hc2, %h, %σ0, Hsh, %hh, Hst, Hg, HH, Hk, Hok⟩)
  · iexists h
    iframe Hok
    isplitr
    · ipureintro; exact ha
    iframe HQ
    ileft; iframe HRA Hq2
  · obtain ⟨ha, hinc, hmd, hmd', hσ0⟩ := hh
    have he : σ0 = σ' := Option.some.inj (hσ0.symm.trans hrd)
    subst he
    iexists h
    iframe Hok
    isplitr
    · ipureintro; exact ha
    iframe HQ
    iright
    iexists c2, H2
    isplitr
    · ipureintro; exact ⟨hc2, hrd⟩
    unfold walRestartPostH2
    have hdw : (o.closedAt md Hs' c2 H2).drop.w = (o.closedAt md Hs' c2 H2).w :=
      walAbsDrop_of_restartHist hnd (o.closedAt md Hs' c2 H2).w
    rw [hdw]
    iframe Hst Hg HH Hk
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

end ahead

end EtcdGrove
end Perennial
