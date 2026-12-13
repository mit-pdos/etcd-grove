/- W54. Read ValidSnapshotEntries through the pinned restart store.
The clean result is certified at the selected index. A torn read may
return records from outside the surviving prefix. Keep their provenance. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepRReceipt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartVse

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR

open Iris Iris.BI Iris.ProofMode Fs go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walNz walReadsOf walAbsOfHist SDK)
open WalU (auxOf HandV)

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- I-W, I-S. The pin and the abstract half let code read the store's
certificates at the very same closed history, before inspecting the files. -/
theorem storeR_snapshotCert (a : WalA GF) (γw : GName) (cl : Cluster) (nid : w64)
    (sd : w64 → IProp GF) [∀ x, Timeless (sd x)] (i : Nat) (md : Robust.WalMeta) (Hs0 : WalHist) :
    storeInvR a γw cl nid sd -∗ histAtR γw Hs0 -∗ storeWtR γw i md Hs0 false -∗
    notCrashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ storeWtR γw i md Hs0 false ∗
      ⌜walNz Hs0 ≠ []⌝ ∗ storeCertR cl sd (walAbsOfHist md Hs0 Hs0.length) := by
  iintro #Hsi #Hh Hw Hnc
  have hE : (↑walStoreRN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  iunfold storeWtR at Hw
  icases Hw with ⟨Hpin, Hwc⟩
  iunfold storeInvR at Hsi
  imod inv_acc hE $$ Hsi with ⟨Hi, Hclose⟩
  imod (storeBody_elim a γw cl nid sd) $$ Hi with (Hb | Hl | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso
    iunfold storeLentR at Hl
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    icases Hl with ⟨%h, %m, -, -, Hs, -⟩
    icases ghostVar_agree (auxOf γw).2.1 _ _ _ _ $$ Hpin Hs with %he
    simp at he
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  icases Hb with ⟨%w, %p, %Hs1, %S0, Hb, HR⟩
  iunfold storeCoreTR at Hb
  icases Hb with ⟨Hws, Hrep, #Hh1, Hct, Hs, #Hcert⟩
  icases ghostVar_agree (auxOf γw).2.1 _ _ _ _ $$ Hpin Hs with %he
  subst he
  ihave #Hh1' := histSR_histAtR γw Hs1 S0 $$ Hh1
  icases histAtR_agree γw _ _ $$ Hh Hh1' with %hh
  subst hh
  icases walAbsU_agree γw _ _ _ _ $$ Hwc Hws with %hw
  subst hw
  icases walRepRS_toRows a cl S0 i md Hs0 false $$ Hrep with ⟨%hnz, #Ht, HT⟩
  ihave Hrep := walRepRS_ofRows a cl S0 i md Hs0 false hnz $$ [HT]
  · iframe Ht HT
  imod Hclose $$ [Hws Hrep Hct Hs HR] with -
  · inext; ileft
    iunfold storeCoreR
    iexists (wOfR md Hs0 false), ((i, none) : PinR), Hs0, S0
    iframe HR
    iunfold storeCoreTR
    iframe Hws Hrep Hct Hs Hh1 Hcert
  imodintro
  iframe Hnc
  isplitl [Hpin Hwc]
  · iunfold storeWtR; iframe Hpin Hwc
  isplitr
  · ipureintro; exact hnz
  have hw0 : wOfR md Hs0 false = walAbsOfHist md Hs0 Hs0.length := by unfold wOfR; simp
  rw [← hw0]
  iexact Hcert

/-- I-S. WOk covers the last normalized read's base. The exact list
returned by a clean scan has that base as its newest pair. -/
theorem storeCertR_newest (cl : Cluster) (sd : w64 → IProp GF) (md : Robust.WalMeta)
    (H : WalHist) (σ : StorContents) (p : w64 × w64) (hnz : walNz H ≠ [])
    (hr : walRead H = some σ) (hp : walNewestPair (walValidSnaps H 0) = some p) :
    storeCertR cl sd (walAbsOfHist md H H.length) ⊢ SDK sd (uint.nat p.1) := by
  iintro Hcert
  iunfold storeCertR at Hcert
  icases Hcert with ⟨%C, %A, -, %hok, #Hsd⟩
  have hb := walReadCut_base (by rw [walReadCut_zero]; exact hr : walReadCut H 0 = some σ) hp.symm
  have hm := List.mem_of_getLast? (Robust.walReadsOf_getLast? hnz hr)
  have hmem : rsOf σ ∈ Perennial.EtcdGrove.Skel.Model.hist (walOf (walAbsOfHist md H H.length)) :=
    List.mem_map_of_mem hm
  have hj : uint.nat p.1 ∈ A := by
    apply (hok.2 _ hmem).2
    change uint.nat p.1 ∈ [uint.nat σ.base.index']
    simp [hb]
  iapply Hsd $$ %(uint.nat p.1) %hj


open WalEnc WalFs

/-- I-W. A positive pair selected from a torn read with a changed newest
pair comes from a physical snapshot in the pre-crash history. This
includes records already in the kept prefix, newly exposed by a torn Save. -/
theorem torn_newest_origin {H H0 : List (WalOpG WalEnt)} {os : WalHist} {p : w64 × w64}
    (hp : (os = [] ∨ walNzH H <+: walNzH H0) ∧
      ∀ o ∈ os, TornOp o ∧ ∃ o' ∈ (walNzH H0).drop (walNzH H).length, ∃ q,
        walOpVse o = walOpVse (normOp q o'.toM))
    (hz : uint.nat p.1 ≠ 0)
    (hnew : walNewestPair (walValidSnaps (H.map WalOpG.toM ++ os) 0) = some p)
    (hold : walNewestPair (walValidSnaps (H.map WalOpG.toM) 0) ≠ some p) :
    ∃ m al, WalOpG.snap m al ∈ H0 ∧ (m.Index', m.Term') = p := by
  have hpre : walNzH H <+: walNzH H0 := hp.1.resolve_left (by
    rintro rfl
    rw [List.append_nil] at hnew
    exact hold hnew)
  have hmem := walNewestPair_mem hnew
  rw [walValidSnaps, List.mem_append] at hmem
  rcases hmem with h0 | hmem
  · simp at h0
    subst p
    exact absurd rfl hz
  obtain ⟨o,ho,he⟩ := List.mem_filterMap.mp hmem
  have h := List.mem_of_mem_drop (walLive_mem ho)
  cases o with
  | save _ _ => cases he
  | drop _ => cases he
  | snap m al =>
    simp only at he
    split at he
    case isFalse => cases he
    refine ⟨m, al, ?_, Option.some.inj he⟩
    suffices hm : WalOpG.snap m al ∈ walNzH H0 from (List.mem_filter.mp hm).1
    rcases List.mem_append.mp h with h | h
    · apply hpre.subset
      obtain ⟨raw,hraw,e⟩ := List.mem_map.mp h
      cases raw with
      | save _ _ | drop _ => cases e
      | snap m' al' =>
        have heq : m' = m ∧ al' = al := by simpa [WalOpG.toM] using e
        rw [← heq.1, ← heq.2]
        exact List.mem_filter.mpr ⟨hraw,rfl⟩
    · obtain ⟨-,o,hraw,q,e⟩ := hp.2 _ h
      have heq : o = WalOpG.snap m al := by
        cases o with
        | save hs es =>
          simp only [WalOpG.toM, normOp] at e
          by_cases hh : es.map WalEnt.toM ≠ [] ∧ hsEmptyP hs
          · rw [ite_eq_left hh] at e; cases e
          · rw [ite_eq_right hh] at e; cases e
        | drop _ => cases e
        | snap m' al' =>
          have he : m = m' ∧ al = al' := by simpa [WalOpG.toM, normOp, walOpVse] using e
          rw [he.1, he.2]
      rw [← heq]
      exact List.mem_of_mem_drop hraw

/-- I-W. The torn scanner saw records from a pre-crash suffix. Retain the
original history and file facts for the data-side proof at a changed index. -/
def tornScanR (γw : GName) (l : List (w64 × w64)) (s : w64 × w64) : IProp GF :=
  iprop(tornRR γw ∗ ∃ (a : WalA GF) (i : Nat) (Hs : WalHist) (d : WalDur)
      (H0 : List (WalOpG WalEnt)) (os : WalHist),
    tornAtR γw a i ∗ histAtR γw Hs ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     WalFs.walPreH a.dir H0) ∗
    ⌜(∃ m al, WalOpG.snap m al ∈ H0 ∧ (m.Index', m.Term') = s) ∧
      walSrvHist d.H = Hs ∧ d.cut = 0 ∧
      l = walValidSnaps (d.H.map WalOpG.toM ++ os) d.cut ∧
      (os = [] ∨ walNzH d.H <+: walNzH H0) ∧
      ∀ o ∈ os, TornOp o ∧ ∃ o' ∈ (walNzH H0).drop (walNzH d.H).length, ∃ p,
        walOpVse o = walOpVse (normOp p o'.toM)⌝)

/-- I-W and I-S. Expose both the exact record list and the selected
certificate on the clean path. A torn result retains its suffix witness. -/
def scanResultR (γw : GName) (sd : w64 → IProp GF) (sl : GoSlice) (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil⌝ ∨
    ⌜err = GoInterface.nil⌝ ∗ ∃ ps : List Loc, sl ↦*□ ps ∗
      ∃ l : List (w64 × w64), □ (snapsRR γw l ∨ tornRR γw) ∗
        ([∗list] p; it ∈ ps; l, recRR γw p it.1 it.2) ∗
        (⌜walNewestPair l = none⌝ ∨
          ∃ s : w64 × w64, ⌜walNewestPair l = some s⌝ ∗
            (SDK sd (uint.nat s.1) ∨ tornScanR γw l s)))


/-- I-W and I-S. The exact closed code rows of walCodeRC, with a
persistent fact of the same area. No resource moves into the store. -/
def walScanWithR (ℓ : WalU.WalLoc) (cl : Cluster) (nid : w64) (sd : w64 → IProp GF) (γw : GName)
    (P : WalA GF → IProp GF) : IProp GF :=
  iprop(∃ (i : Nat) (a : WalA GF), □ P a ∗ storeInvR a γw cl nid sd ∗ WalU.walAreaKeepU ℓ a ∗ walAreaFreshAK a ℓ.dir ∗
    ghostVar (GF := GF) (auxOf γw).2.1 (1 : Qp).half ((i, none) : PinR) ∗
    (∃ (Hs0 : WalHist) (md : Robust.WalMeta), walAbsU (GF := GF) γw (1 : Qp).half (walAbsOfHist md Hs0 Hs0.length) ∗
      □ histAtR γw Hs0) ∗
    □ tornAtR γw a i)

/-- I-S. The data receipt at the WAL generation and directory that
the scan actually uses. -/
def areaReceiptsR (sd : w64 → IProp GF) (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has
  preReceiptsR a.W a.dir sd

/-- I-W and I-S. The pinned handle with its prehistory receipt. -/
def walScanCodeR (ℓ : WalU.WalLoc) (cl : Cluster) (nid : w64) (sd : w64 → IProp GF) (γw : GName) :
    IProp GF := walScanWithR ℓ cl nid sd γw (areaReceiptsR sd)

theorem walScanWithR_forget (ℓ : WalU.WalLoc) (cl : Cluster) (nid : w64) (sd : w64 → IProp GF)
    (γw : GName) (P : WalA GF → IProp GF) :
    walScanWithR ℓ cl nid sd γw P ⊢ walCodeR ℓ cl nid sd γw := by
  unfold walScanWithR walCodeR walCodeRC
  iintro ⟨%i,%a,-,H⟩
  iexists i,a; iexact H

theorem walScanCodeR_forget (ℓ : WalU.WalLoc) (cl : Cluster) (nid : w64) (sd : w64 → IProp GF)
    (γw : GName) : walScanCodeR ℓ cl nid sd γw ⊢ walCodeR ℓ cl nid sd γw :=
  walScanWithR_forget ℓ cl nid sd γw (areaReceiptsR sd)

/-- I-S. The exact newest pair is certified on either successful
scan, including a changed pair from the old tail. -/
def scanCertifiedR (γw : GName) (sd : w64 → IProp GF) (sl : GoSlice) (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil⌝ ∨
    ⌜err = GoInterface.nil⌝ ∗ ∃ ps : List Loc, sl ↦*□ ps ∗
      ∃ l : List (w64 × w64), □ (snapsRR γw l ∨ tornRR γw) ∗
        ([∗list] p; it ∈ ps; l, recRR γw p it.1 it.2) ∗
        (⌜walNewestPair l = none⌝ ∨
          ∃ s : w64 × w64, ⌜walNewestPair l = some s⌝ ∗
            SDK sd (uint.nat s.1)))


/-- I-W and I-S. Keep the physical origin of a changed pair at the
area where the read took place. -/
def scanOriginR (γw : GName) (P : WalA GF → IProp GF) (l : List (w64 × w64)) (s : w64 × w64) : IProp GF :=
  iprop(tornScanR γw l s ∗ ∃ (a : WalA GF) (H0 : List (WalOpG WalEnt)),
    □ P a ∗ (letI := a.ext; letI := a.semOk; letI := a.has
             WalFs.walPreH (W := a.W) a.dir H0) ∗
    ⌜∃ m al, WalOpG.snap m al ∈ H0 ∧ (m.Index',m.Term') = s⌝)

/-- I-W. The scan returns its records and the area's facts at any
changed physical origin. -/
def scanWithR (P : WalA GF → IProp GF) (γw : GName) (sd : w64 → IProp GF) (sl : GoSlice) (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil⌝ ∨
    ⌜err = GoInterface.nil⌝ ∗ ∃ ps : List Loc, sl ↦*□ ps ∗
      ∃ l : List (w64 × w64), □ (snapsRR γw l ∨ tornRR γw) ∗
        ([∗list] p; it ∈ ps; l, recRR γw p it.1 it.2) ∗
        (⌜walNewestPair l = none⌝ ∨
          ∃ s : w64 × w64, ⌜walNewestPair l = some s⌝ ∗
            (SDK sd (uint.nat s.1) ∨ scanOriginR γw P l s)))

/-- I-W. The actual ValidSnapshotEntries call over the restart store,
using the same incarnation, closed pin, history and abstract half as Open. -/
theorem walKeepR_vse_row (P : WalA GF → IProp GF)
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] (ℓ : WalU.WalLoc) (cl : Cluster) (nid : w64)
    (sd : w64 → IProp GF) [∀ x, Timeless (sd x)] (lg : Loc) (γw : GName) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walScanWithR ℓ cl nid sd γw P }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #(ℓ.dir)))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        walScanWithR ℓ cl nid sd γw P ∗ scanWithR P γw sd sl err }} := by
  iintro %Φ ⟨#Hpkg, #Hzap, Hc⟩ HΦ
  iunfold walScanWithR at Hc
  icases Hc with ⟨%i, %a, #HP, #Hsi, #Hak, Haf, Hpin, ⟨%Hs0, %md, Hwc, #Hh⟩, #Htr⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iunfold walAreaFreshAK at Haf
  icases Haf with ⟨%hpa, #Hao, #Hdd, Hpath, Hres, Hcp, Htok⟩
  obtain ⟨hdℓ, hia, hca, hsp⟩ := hpa
  have hpf : Fs.PathFits a.dir := ⟨by have := a.fits.1; omega, a.fits.2⟩
  rw [← hdℓ]
  have hw0 : wOfR md Hs0 false = walAbsOfHist md Hs0 Hs0.length := by unfold wOfR; simp
  ihave Hw : storeWtR γw i md Hs0 false $$ [Hpin Hwc]
  · iunfold storeWtR; rw [hw0]; iframe Hpin Hwc
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod storeR_snapshotCert a γw cl nid sd i md Hs0 $$ Hsi Hh Hw Hnc with ⟨Hnc, Hw, %hnz, #Hcert⟩
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  ihave #Hlent := storeR_filesLent a γw cl nid sd i md Hs0 $$ Hsi Hh
  icases Fs.osPathS_callKey a.R a.r _ a.jr $$ Hpath with ⟨Hpath, %hkc⟩
  have hkw : Fs.callKey a.R a.dir = Fs.callKey a.R a.r := by
    obtain ⟨-, hd⟩ := hia
    have := hkc go!"wal"
    unfold Fs.child at this
    rw [hd]; simpa [slashB, List.append_assoc] using this
  icases WalFs.osCallPerm_halfSplit _ 1 $$ Hcp with ⟨Hcp1, Hcp2⟩
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw.symm $$ Hcp1
  wp_apply (Robust.wal.ValidSnapshotEntries.wp_filesLent hVSE walStoreRN
      (storeWtR γw i md Hs0) (storeRowsTR a i md Hs0) (fun _ => iprop(True))
      lg a i (storeFactsR md Hs0 false) 1 false hia hca hpf walStoreRN_sub_walAuMask
      (storeRowsTR_unl a i md Hs0 false))
    $$ [Htok Hcp1 Hpath Hres Hcp2 Hw] as %sl %err ⟨Hfh, Hare, Hw, %x, %hx, Hr⟩
  · iframe Hzap Hlent Hw
    isplitl [Htok Hcp1]
    · iunfold walFilesH; iframe Htok Hcp1
    iunfold walAreaHeld
    iframe Hao Hpath Hres Hcp2
    ipureintro; exact ⟨hia, hca, hpf⟩
  iapply HΦ
  isplitl [Hfh Hare Hw]
  · iunfold walFilesH at Hfh
    icases Hfh with ⟨Htok, Hcp1⟩
    iunfold walAreaHeld at Hare
    icases Hare with ⟨-, Hpath, Hres, Hcp2, -⟩
    ihave Hcp1 := Fs.osCallPerm_congr _ hkw $$ Hcp1
    ihave Hcp := WalFs.osCallPerm_halfJoin _ 1 $$ Hcp1 Hcp2
    iunfold storeWtR at Hw
    icases Hw with ⟨Hpin, Hwc⟩
    iunfold walScanWithR
    iexists i,a
    iframe HP Hsi Hak Hpin Htr
    isplitr [Hwc]
    · iunfold walAreaFreshAK
      iframe Hpath Hres Hcp Htok Hao Hdd
      ipureintro; exact ⟨hdℓ, hia, hca, hsp⟩
    iexists Hs0, md
    rw [← hw0]; iframe Hwc Hh
  iunfold scanWithR
  by_cases herr : err = GoInterface.nil
  case neg => ileft; ipureintro; exact herr
  iright
  isplitr
  · ipureintro; exact herr
  obtain ⟨d,rfl,σ,id,cid,_,hf,hcut,_⟩ := hx
  have hmap : walSrvHist d.H = Hs0 := by simpa using hf.1
  have hread : walRead Hs0 = some σ := by simpa using hf.2.1
  have hel : walValidSnaps (d.H.map WalOpG.toM) d.cut = walValidSnaps Hs0 0 := by
    rw [hcut, ← hmap]
    unfold walSrvHist
    rw [walValidSnaps_map]
  iunfold Robust.vseOutL at Hr
  icases Hr with (%hne | ⟨%d', %ps, %hd', #Hsl, Hr⟩)
  · exact absurd herr hne
  cases hd'
  iexists ps
  iframe Hsl
  icases Hr with (Hs | ⟨#Ht, %H0, %os, #Hpre, %hp, Hs⟩)
  · iexists (walValidSnaps Hs0 0)
    isplitr
    · imodintro; ileft; iunfold snapsRR; iexists Hs0; iframe Hh; ipureintro; rfl
    isplitl [Hs]
    · rw [← hel]; iunfold walSnapsAt at Hs; iunfold recRR; iexact Hs
    cases hs : walNewestPair (walValidSnaps Hs0 0) with
    | none => ileft; ipureintro; rfl
    | some p =>
      iright; iexists p
      isplitr
      · ipureintro; rfl
      ileft
      iapply storeCertR_newest cl sd md Hs0 σ p hnz hread hs $$ Hcert
  · ihave #HtR := tornRR_intro γw a i $$ Htr Ht
    let l := walValidSnaps (d.H.map WalOpG.toM ++ os) d.cut
    iexists l
    isplitr
    · imodintro; iright; iexact HtR
    isplitl [Hs]
    · iunfold walSnapsAt at Hs; iunfold recRR; iexact Hs
    cases hs : walNewestPair l with
    | none => ileft; ipureintro; rfl
    | some p =>
      iright; iexists p
      isplitr
      · ipureintro; rfl
      by_cases he : walNewestPair (walValidSnaps Hs0 0) = some p
      · ileft
        iapply storeCertR_newest cl sd md Hs0 σ p hnz hread he $$ Hcert
      by_cases hz : uint.nat p.1 = 0
      · ileft; iunfold SDK; ileft; ipureintro; exact hz
      have hnew : walNewestPair (walValidSnaps (d.H.map WalOpG.toM ++ os) 0) = some p := by
        simpa [l, hcut] using hs
      have hold : walNewestPair (walValidSnaps (d.H.map WalOpG.toM) 0) ≠ some p := by
        rw [hcut] at hel
        rw [hel]
        exact he
      have hsrc := torn_newest_origin hp hz hnew hold
      iright
      iunfold scanOriginR
      isplitr
      rotate_left
      · iexists a,H0; iframe HP Hpre; ipureintro; exact hsrc
      iunfold tornScanR
      iframe HtR
      iexists a, i, Hs0, d, H0, os
      iframe Htr Hh Hpre
      ipureintro; exact ⟨hsrc,hmap,hcut,rfl,hp⟩

/-- I-W. The actual ValidSnapshotEntries call over the restart store,
using the same incarnation, closed pin, history and abstract half as Open. -/
theorem walKeepR_vse
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] (ℓ : WalU.WalLoc) (cl : Cluster) (nid : w64)
    (sd : w64 → IProp GF) [∀ x, Timeless (sd x)] (lg : Loc) (γw : GName) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walCodeR ℓ cl nid sd γw }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #(ℓ.dir)))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        walCodeR ℓ cl nid sd γw ∗ scanResultR γw sd sl err }} := by
  iintro %Φ ⟨#Hpkg,#Hzap,Hc⟩ HΦ
  wp_apply (walKeepR_vse_row (fun _ => iprop(True)) hVSE ℓ cl nid sd lg γw)
    $$ [Hc] as %sl %err ⟨Hc,Hr⟩
  · iframe Hzap
    unfold walCodeR walCodeRC walScanWithR
    icases Hc with ⟨%i,%a,Hc⟩
    iexists i,a; iframe Hc; iintro !>; ipureintro; trivial
  iapply HΦ
  isplitl [Hc]
  · iapply walScanWithR_forget ℓ cl nid sd γw _ $$ Hc
  iunfold scanWithR at Hr
  iunfold scanResultR
  icases Hr with (%he | ⟨%he,%ps,#Hsl,%l,#Hst,Hrec,Hlast⟩)
  · ileft; ipureintro; exact he
  iright
  isplitr
  · ipureintro; exact he
  iexists ps; iframe Hsl; iexists l; iframe Hst Hrec
  icases Hlast with (%hn | ⟨%s,%hs,Hs⟩)
  · ileft; ipureintro; exact hn
  iright; iexists s
  isplitr
  · ipureintro; exact hs
  icases Hs with (Hsd | Ho)
  · ileft; iexact Hsd
  iright
  iunfold scanOriginR at Ho
  icases Ho with ⟨Ht,-⟩
  iexact Ht

/-- I-W. The actual ValidSnapshotEntries call over the restart store,
using the same incarnation, closed pin, history and abstract half as Open. -/
theorem walKeepR_vse_certified
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] (ℓ : WalU.WalLoc) (cl : Cluster) (nid : w64)
    (sd : w64 → IProp GF) [∀ x, Timeless (sd x)] (lg : Loc) (γw : GName) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walScanCodeR ℓ cl nid sd γw }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #(ℓ.dir)))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        walScanCodeR ℓ cl nid sd γw ∗ scanCertifiedR γw sd sl err }} := by
  iintro %Φ ⟨#Hpkg,#Hzap,Hc⟩ HΦ
  iunfold walScanCodeR at Hc
  wp_apply (walKeepR_vse_row (areaReceiptsR sd) hVSE ℓ cl nid sd lg γw)
    $$ [Hc] as %sl %err ⟨Hc,Hr⟩
  · iframe Hzap Hc
  iapply HΦ
  iunfold walScanCodeR
  iframe Hc
  iunfold scanWithR at Hr
  iunfold scanCertifiedR
  icases Hr with (%he | ⟨%he,%ps,#Hsl,%l,#Hst,Hrec,Hlast⟩)
  · ileft; ipureintro; exact he
  iright
  isplitr
  · ipureintro; exact he
  iexists ps; iframe Hsl; iexists l; iframe Hst Hrec
  icases Hlast with (%hn | ⟨%s,%hs,Hs⟩)
  · ileft; ipureintro; exact hn
  iright; iexists s
  isplitr
  · ipureintro; exact hs
  icases Hs with (Hsd | Ho)
  · iexact Hsd
  iunfold scanOriginR at Ho
  icases Ho with ⟨-,%a,%H0,#Hp,#H0,%hsrc⟩
  letI := a.ext; letI := a.semOk; letI := a.has
  iunfold areaReceiptsR at Hp
  iapply preReceiptsR_lookup a.W a.dir sd H0 s hsrc $$ [$Hp $H0]

#print axioms walKeepR_vse_certified
#print axioms walKeepR_vse
end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
