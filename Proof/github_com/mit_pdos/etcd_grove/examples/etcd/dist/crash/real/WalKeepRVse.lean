/- W54. Read ValidSnapshotEntries through the pinned restart store.
The clean result is certified at the selected index. A torn read may
return records from outside the surviving prefix. Keep their provenance. -/
module

public import Spec.errors.ErrOf
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepROpenR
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
    storeInvR a γw cl nid sd sloc -∗ histAtR γw Hs0 -∗ storeWtR γw i md Hs0 false -∗
    notCrashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ storeWtR γw i md Hs0 false ∗
      ⌜walNz Hs0 ≠ []⌝ ∗ storeCertR cl sd (walAbsOfHist md Hs0 Hs0.length) := by
  iintro #Hsi #Hh Hw Hnc
  have hE : (↑walStoreRN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  iunfold storeWtR at Hw
  icases Hw with ⟨Hpin, Hwc⟩
  iunfold storeInvR at Hsi
  imod inv_acc hE $$ Hsi with ⟨Hi, Hclose⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  imod (storeRest_elim a γw cl nid sd i) $$ Hpin Hi with ⟨Hpin, (Hb | #Hcr)⟩
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases Hb with ⟨%w, %Hs1, %S0, %γsh, %Hcur, Hws, Hrep, #Hh1, Hct, Hs, #Hcert, #Hgs, H1, H2, HR, Hpend⟩
  ihave #Hh1' := histSR_histAtR γw Hs1 S0 $$ Hh1
  icases histAtR_agree γw _ _ $$ Hh Hh1' with %hh
  subst hh
  icases walAbsU_agree γw _ _ _ _ $$ Hwc Hws with %hw
  subst hw
  icases walRepRS_toRows a cl S0 i md Hs0 false Hcur $$ Hrep with ⟨%heq, %hnz, #Ht, HT⟩
  ihave Hrep := walRepRS_ofRows a cl S0 i md Hs0 false hnz $$ [HT]
  · iframe Ht HT
  subst Hcur
  imod Hclose $$ [Hws Hrep Hct Hs H1 H2 HR Hpend] with -
  · inext; ileft
    iapply storeRest_intro a γw cl nid sd i (wOfR md Hs0 false) Hs0 S0 γsh (if false = true then walRestartHist Hs0 else Hs0)
    iframe Hws Hrep Hct Hs Hh1 Hcert Hgs H1 H2 HR Hpend
  imodintro
  iframe Hnc
  isplitl [Hpin Hwc]
  · iunfold storeWtR; iframe Hpin Hwc
  isplitr
  · ipureintro; exact hnz
  have hw0 : wOfR md Hs0 false = walAbsOfHist md Hs0 Hs0.length := by unfold wOfR; simp
  rw [← hw0]
  iexact Hcert

/-- (I-W, I-S; WAL lead 78) **The mint at the store** (`walKeepR_vse`'s torn arm): with the code's witness at the closed
phase (the files at rest, no drop record) and the permit, a torn incarnation sets the member's flag in the store; the
permit goes into the store and the code gets the lower bound. -/
theorem storeR_mint (a : WalA GF) (γw : GName) (cl : Cluster) (nid : w64) (sd : w64 → IProp GF) [∀ x, Timeless (sd x)]
    (i : Nat) (md : Robust.WalMeta) (Hs0 : WalHist) (γT γm : GName) :
    storeInvR a γw cl nid sd sloc -∗ histAtR γw Hs0 -∗ storeWtR γw i md Hs0 false -∗ tornNmR γw γT γm -∗ token γm -∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i) -∗
    notCrashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ storeWtR γw i md Hs0 false ∗ monoNatLbOwn γT 1 := by
  iintro #Hsi #Hh Hw #Hnm Htk #Ht Hnc
  have hE : (↑walStoreRN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  iunfold storeWtR at Hw
  icases Hw with ⟨Hpin, Hwc⟩
  iunfold storeInvR at Hsi
  imod inv_acc hE $$ Hsi with ⟨Hi, Hclose⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  imod (storeRest_elim a γw cl nid sd i) $$ Hpin Hi with ⟨Hpin, (Hb | #Hcr)⟩
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases Hb with ⟨%w, %Hs1, %S0, %γsh, %Hcur, Hws, Hrep, #Hh1, Hct, Hs, #Hcert, #Hgs, H1, H2, HR, Hpend⟩
  ihave #Hh1' := histSR_histAtR γw Hs1 S0 $$ Hh1
  icases histAtR_agree γw _ _ $$ Hh Hh1' with %hh
  subst hh
  icases walAbsU_agree γw _ _ _ _ $$ Hwc Hws with %hw
  subst hw
  icases walRepRS_toRows a cl S0 i md Hs0 false Hcur $$ Hrep with ⟨%heq, %hnz, #Htie, HT⟩
  ihave Hrep := walRepRS_ofRows a cl S0 i md Hs0 false hnz $$ [HT]
  · iframe Htie HT
  subst Hcur
  iunfold storeCtR at Hct
  icases Hct with ⟨Hct, Hf⟩
  imod storeFlagR_mint a γw γT γm ((i, none) : PinR) Hs0 _ ⟨rfl, by simp, hnz⟩ $$ Hf Hnm Htk Ht with ⟨Hf, #Hlb⟩
  imod Hclose $$ [Hws Hrep Hct Hf Hs H1 H2 HR Hpend] with -
  · inext; ileft
    iapply storeRest_intro a γw cl nid sd i (wOfR md Hs0 false) Hs0 S0 γsh (if false = true then walRestartHist Hs0 else Hs0)
    iframe Hws Hrep Hs Hh1 Hcert Hgs H1 H2 HR Hpend
    iunfold storeCtR; iframe Hct Hf
  imodintro
  iframe Hnc Hlb
  iunfold storeWtR; iframe Hpin Hwc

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
      ∀ o ∈ os, TornOp o ∧ ∃ q ∈ (walNzH H0).drop (walNzH H).length, ∃ A B, H0 = A ++ q :: B ∧
        walNzH H <+: walNzH A ∧ walOpVse o = walOpVse (normOp (walLastHS (A.map WalOpG.toM)) q.toM))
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
    · obtain ⟨-,o,hraw,A,B,_,_,e⟩ := hp.2 _ h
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

/-- (I-W) codex-1's pinned torn row (#92 7673269864): a torn record `o` is a record `q` of the pre-crash history
`H0` past a prefix `A` that covers the scan's non-empty records, normalized at `A`'s last hard state. -/
def tornRowPin (H : List (WalOpG WalEnt)) (H0 : List (WalOpG WalEnt)) (o : WalOp) : Prop :=
  TornOp o ∧ ∃ A q B, H0 = A ++ q :: B ∧ walNzH H <+: walNzH A ∧
    walOpVse o = walOpVse (normOp (walLastHS (A.map WalOpG.toM)) q.toM)

/-- (I-W) The torn rows of `ValidSnapshotEntries`' post, pinned (`VseTorn.tornPin_rows`), give the scan's history as
a prefix of the pre-crash history unconditionally, once the newest pair changed (`os = []` would keep it), and each
record's `tornRowPin`. -/
theorem tornRows_pin {H H0 : List (WalOpG WalEnt)} {os : WalHist} {p : w64 × w64}
    (hp : (os = [] ∨ walNzH H <+: walNzH H0) ∧
      ∀ o ∈ os, TornOp o ∧ ∃ q ∈ (walNzH H0).drop (walNzH H).length, ∃ A B, H0 = A ++ q :: B ∧
        walNzH H <+: walNzH A ∧ walOpVse o = walOpVse (normOp (walLastHS (A.map WalOpG.toM)) q.toM))
    (hnew : walNewestPair (walValidSnaps (H.map WalOpG.toM ++ os) 0) = some p)
    (hold : walNewestPair (walValidSnaps (H.map WalOpG.toM) 0) ≠ some p) :
    walNzH H <+: walNzH H0 ∧ ∀ o ∈ os, tornRowPin H H0 o := by
  refine ⟨hp.1.resolve_left ?_, fun o ho => ?_⟩
  · rintro rfl
    rw [List.append_nil] at hnew
    exact hold hnew
  · obtain ⟨hto, q, -, A, B, e, hpA, hv⟩ := hp.2 o ho
    exact ⟨hto, A, q, B, e, hpA, hv⟩

/-- I-W. The torn scanner saw records from a pre-crash suffix. Retain the
original history and file facts for the data-side proof at a changed index: the scan's history a prefix of the
pre-crash history `H0` and each record pinned at its own prefix of `H0` (`tornRowPin`; ledger 2026-12-13, W06 torn
arm), at the area and incarnation of the store's torn record (`tornAtR`), and (WAL lead 72) the store's record at
that area and history (`walPreRecR a cl QF Hs`, `walCodeRC`'s `storeRecR`), which `tornScanRP` reads; (WAL lead 78) and the
member's torn flag's lower bound (the non-return witness `NR`, minted here), at the store's names. -/
def tornScanR (γw : GName) (l : List (w64 × w64)) (s : w64 × w64) (cl : Cluster) (QF : GName → w64 → IProp GF) :
    IProp GF :=
  iprop(tornRR γw ∗ ∃ (a : WalA GF) (i : Nat) (Hs : WalHist) (d : WalDur)
      (H0 : List (WalOpG WalEnt)) (os : WalHist),
    tornAtR γw a i ∗ histAtR γw Hs ∗ walPreRecR a cl QF Hs ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     WalFs.walPreH a.dir H0) ∗
    ⌜(∃ m al, WalOpG.snap m al ∈ H0 ∧ (m.Index', m.Term') = s) ∧
      walSrvHist d.H = Hs ∧ d.cut = 0 ∧
      l = walValidSnaps (d.H.map WalOpG.toM ++ os) d.cut ∧
      walNzH d.H <+: walNzH H0 ∧ ∀ o ∈ os, tornRowPin d.H H0 o⌝ ∗
    ∃ γT γm : GName, tornNmR γw γT γm ∗ monoNatLbOwn γT 1)

/-- (I-W, I-S; WAL lead 85) The torn scan's witness gives the restart's torn result (`tornLbR`: the saved torn fact and
the flag's lower bound it carries). -/
theorem tornScanR_lb (γw : GName) (l : List (w64 × w64)) (s : w64 × w64) (cl : Cluster)
    (QF : GName → w64 → IProp GF) : tornScanR γw l s cl QF ⊢ tornScanR γw l s cl QF ∗ tornLbR γw := by
  iintro Ht
  iunfold tornScanR at Ht
  icases Ht with ⟨#Htr, %a, %i, %Hs, %d, %H0, %os, Ha, Hh, Hpr, Hp, %hf, #Hlb⟩
  isplitl
  · iunfold tornScanR
    iframe Htr
    iexists a, i, Hs, d, H0, os
    iframe Ha Hh Hpr Hp Hlb
    ipureintro; exact hf
  iunfold tornLbR
  iframe Htr Hlb

/-- I-W and I-S. Expose both the exact record list and the selected
certificate on the clean path. A torn result retains its suffix witness. The list is never empty (its zero pair,
`walValidSnaps_zero_ne_nil`, clean or torn), so the newest pair is always `some`. -/
def scanResultR (γw : GName) (sd : w64 → IProp GF) (cl : Cluster) (QF : GName → w64 → IProp GF) (sl : GoSlice)
    (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil⌝ ∨
    ⌜err = GoInterface.nil⌝ ∗ ∃ ps : List Loc, sl ↦*□ ps ∗
      ∃ l : List (w64 × w64), □ (snapsRR γw l ∨ tornLbR γw) ∗
        ([∗list] p; it ∈ ps; l, recRR γw p it.1 it.2) ∗
        ∃ s : w64 × w64, ⌜walNewestPair l = some s⌝ ∗
          (SDK sd (uint.nat s.1) ∨ tornScanR γw l s cl QF))

/-- `scanResultR` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`): at `errNe` it is that text (p2-su-err). -/
def scanResultRErr (Er : GoInterface → IProp GF) (γw : GName) (sd : w64 → IProp GF) (cl : Cluster) (QF : GName → w64 → IProp GF) (sl : GoSlice)
    (err : GoInterface) : IProp GF :=
  iprop(Er err ∨
    ⌜err = GoInterface.nil⌝ ∗ ∃ ps : List Loc, sl ↦*□ ps ∗
      ∃ l : List (w64 × w64), □ (snapsRR γw l ∨ tornLbR γw) ∗
        ([∗list] p; it ∈ ps; l, recRR γw p it.1 it.2) ∗
        ∃ s : w64 × w64, ⌜walNewestPair l = some s⌝ ∗
          (SDK sd (uint.nat s.1) ∨ tornScanR γw l s cl QF))

/-- `walKeepR_vse` for any predicate of the error (p2-su-err). -/
theorem walKeepR_vseErr (Er : GoInterface → IProp GF)
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.specErr Er (GF := GF) walSrvMr)
    [go.BasicIntoValInj] (ℓ : WalU.WalLoc) (cl : Cluster) (nid : w64)
    (sd : w64 → IProp GF) [∀ x, Timeless (sd x)] (lg : Loc) (γw : GName) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walCodeR ℓ cl nid sd sloc QF γw }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #(ℓ.dir)))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        walCodeR ℓ cl nid sd sloc QF γw ∗ scanResultRErr Er γw sd cl QF sl err }} := by
  iintro %Φ ⟨#Hpkg, #Hzap, Hc⟩ HΦ
  iapply wp_ncfupd_post _ _ rfl
  iunfold walCodeR at Hc
  icases Hc with ⟨%i, Hc⟩
  iunfold walCodeRC at Hc
  icases Hc with ⟨%a, #Hsi, #Hak, Haf, Hpin, ⟨%Hs0, %md, Hwc, #Hh⟩, #Htr, #Hsrec, Hcf⟩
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
  ihave #Hlent := storeR_filesLentU a γw cl nid sd i md Hs0 $$ Hsi Hh
  icases Fs.osPathS_callKey a.R a.r _ a.jr $$ Hpath with ⟨Hpath, %hkc⟩
  have hkw : Fs.callKey a.R a.dir = Fs.callKey a.R a.r := by
    obtain ⟨-, hd⟩ := hia
    have := hkc go!"wal"
    unfold Fs.child at this
    rw [hd]; simpa [slashB, List.append_assoc] using this
  icases WalFs.osCallPerm_halfSplit _ 1 $$ Hcp with ⟨Hcp1, Hcp2⟩
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw.symm $$ Hcp1
  wp_apply (Robust.wal.ValidSnapshotEntries.wp_filesLentErr Er hVSE walStoreRN
      (fun _ : Unit => storeWtR γw i md Hs0 false) (fun _ : Unit => storeRowsTR a i md Hs0 false) (fun _ => iprop(True))
      lg a i (storeFactsR md Hs0 false) 1 () hia hca hpf walStoreRN_sub_walAuMask
      (storeRowsTR_unl a i md Hs0 false))
    $$ [Htok Hcp1 Hpath Hres Hcp2 Hw] as %sl %err ⟨Hfh, Hare, Hw, %x, %hx, Hr⟩
  · iframe Hzap Hlent Hw
    isplitl [Htok Hcp1]
    · iunfold walFilesH; iframe Htok Hcp1
    iunfold walAreaHeld
    iframe Hao Hpath Hres Hcp2
    ipureintro; exact ⟨hia, hca, hpf⟩
  -- the code's handle, given its witness and its side of the flag
  ihave Hmk : storeWtR γw i md Hs0 false -∗ codeFlagR γw -∗ walCodeR ℓ cl nid sd sloc QF γw $$ [Hfh Hare]
  · iintro Hw Hcf
    iunfold walFilesH at Hfh
    icases Hfh with ⟨Htok, Hcp1⟩
    iunfold walAreaHeld at Hare
    icases Hare with ⟨-, Hpath, Hres, Hcp2, -⟩
    ihave Hcp1 := Fs.osCallPerm_congr _ hkw $$ Hcp1
    ihave Hcp := WalFs.osCallPerm_halfJoin _ 1 $$ Hcp1 Hcp2
    iunfold storeWtR at Hw
    icases Hw with ⟨Hpin, Hwc⟩
    iunfold walCodeR
    iexists i
    iunfold walCodeRC
    iexists a
    iframe Hsi Hak Hpin Htr Hsrec Hcf
    isplitr [Hwc]
    · iunfold walAreaFreshAK
      iframe Hpath Hres Hcp Htok Hao Hdd
      ipureintro; exact ⟨hdℓ, hia, hca, hsp⟩
    iexists Hs0, md
    rw [← hw0]; iframe Hwc Hh
  obtain ⟨d,rfl,σ,id,cid,_,hf,hcut,_⟩ := hx
  have hmap : walSrvHist d.H = Hs0 := by simpa using hf.1
  have hread : walRead Hs0 = some σ := by simpa using hf.2.1
  have hel : walValidSnaps (d.H.map WalOpG.toM) d.cut = walValidSnaps Hs0 0 := by
    rw [hcut, ← hmap]
    unfold walSrvHist
    rw [walValidSnaps_map]
  iunfold Robust.vseOutLErr at Hr
  icases Hr with (He | ⟨%herr, %d', %ps, %hd', #Hsl, Hr⟩)
  · iapply ncfupd_ret
    iapply HΦ
    isplitl [Hmk Hw Hcf]
    · iapply Hmk $$ Hw Hcf
    iunfold scanResultRErr
    ileft; iexact He
  cases hd'
  icases Hr with (Hs | ⟨#Ht, %H0, %os, #Hpre, %hp, Hs⟩)
  · iapply ncfupd_ret
    iapply HΦ
    isplitl [Hmk Hw Hcf]
    · iapply Hmk $$ Hw Hcf
    iunfold scanResultRErr
    iright
    isplitr
    · ipureintro; exact herr
    iexists ps
    iframe Hsl
    iexists (walValidSnaps Hs0 0)
    isplitr
    · imodintro; ileft; iunfold snapsRR; iexists Hs0; iframe Hh; ipureintro; rfl
    isplitl [Hs]
    · rw [← hel]; iunfold walSnapsAt at Hs; iunfold recRR; iexact Hs
    cases hs : walNewestPair (walValidSnaps Hs0 0) with
    | none => exact absurd (walNewestPair_none.1 hs) (walValidSnaps_zero_ne_nil Hs0)
    | some p =>
      iexists p
      isplitr
      · ipureintro; rfl
      ileft
      iapply storeCertR_newest cl sd md Hs0 σ p hnz hread hs $$ Hcert
  -- (WAL lead 78) the torn arm: the mint (the permit into the store, the lower bound to the code), or the lower bound
  iintro Hnc
  ihave Hm : |={⊤}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ storeWtR γw i md Hs0 false ∗ codeFlagR γw ∗
      (∃ γT γm : GName, tornNmR γw γT γm ∗ monoNatLbOwn γT 1) $$ [Hnc Hw Hcf]
  · iunfold codeFlagR at Hcf
    icases Hcf with ⟨%γT, %γm, #Hnm, (Htk | #Hlb)⟩
    · imod storeR_mint a γw cl nid sd i md Hs0 γT γm $$ Hsi Hh Hw Hnm Htk Ht Hnc with ⟨Hnc, Hw, #Hlb⟩
      imodintro
      iframe Hnc Hw
      isplitr
      · iunfold codeFlagR; iexists γT, γm; iframe Hnm; iright; iexact Hlb
      iexists γT, γm; iframe Hnm Hlb
    · imodintro
      iframe Hnc Hw
      isplitr
      · iunfold codeFlagR; iexists γT, γm; iframe Hnm; iright; iexact Hlb
      iexists γT, γm; iframe Hnm Hlb
  imod Hm with ⟨Hnc, Hw, Hcf, #Hlbn⟩
  imodintro
  iframe Hnc
  iapply HΦ
  isplitl [Hmk Hw Hcf]
  · iapply Hmk $$ Hw Hcf
  iunfold scanResultRErr
  iright
  isplitr
  · ipureintro; exact herr
  iexists ps
  iframe Hsl
  ihave #HtR := tornRR_intro γw a i $$ Htr Ht
  let l := walValidSnaps (d.H.map WalOpG.toM ++ os) d.cut
  iexists l
  isplitr
  · imodintro; iright; iunfold tornLbR; iframe HtR; iexact Hlbn
  isplitl [Hs]
  · iunfold walSnapsAt at Hs; iunfold recRR; iexact Hs
  cases hs : walNewestPair l with
  | none =>
    have hl : l ≠ [] := by
      show walValidSnaps _ d.cut ≠ []
      rw [hcut]; exact walValidSnaps_zero_ne_nil _
    exact absurd (walNewestPair_none.1 hs) hl
  | some p =>
    iexists p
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
    have hpin := tornRows_pin hp hnew hold
    iright
    iunfold storeRecR at Hsrec
    icases Hsrec with ⟨%Hs1, #Hh1, #Hpr, -⟩
    icases histAtR_agree γw _ _ $$ Hh Hh1 with %he1
    subst he1
    iunfold tornScanR
    iframe HtR
    iexists a, i, Hs0, d, H0, os
    iframe Htr Hh Hpr Hpre
    isplitr
    · ipureintro; exact ⟨hsrc,hmap,hcut,rfl,hpin⟩
    iexact Hlbn

/-- I-W. The actual ValidSnapshotEntries call over the restart store,
using the same incarnation, closed pin, history and abstract half as Open. -/
theorem walKeepR_vse
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] (ℓ : WalU.WalLoc) (cl : Cluster) (nid : w64)
    (sd : w64 → IProp GF) [∀ x, Timeless (sd x)] (lg : Loc) (γw : GName) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walCodeR ℓ cl nid sd sloc QF γw }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #(ℓ.dir)))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        walCodeR ℓ cl nid sd sloc QF γw ∗ scanResultR γw sd cl QF sl err }} :=
  walKeepR_vseErr errNe (by intros; exact wal.ValidSnapshotEntries.specErr_errNe hVSE) ℓ cl nid sd lg γw

#print axioms walKeepR_vse
end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
