/- I-S, I-B, I-F. Live install at the rename operation. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornMemberInstall
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornPermit
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornRemove
import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentPending

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel

section arms
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD)
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

private theorem member_run_mask : (↑memberUN : CoPset) ⊆ osAuMask ∖ ↑dataBN := by
  have hm : (↑memberUN : CoPset) ## ↑dataBN := by
    unfold memberUN dataBN; exact ndot_ne_disjoint nroot (by decide)
  intro q hq
  have hs := LawfulSet.mem_diff.1 (LawfulSet.mem_diff.1 (memberUN_sub_dataMU q hq)).1
  exact LawfulSet.mem_diff.2 ⟨hs.1, fun hn => hm q ⟨hq, hn⟩⟩

set_option maxHeartbeats 3000000 in
/-- I-S, I-B, I-F. Once the name claims are joined, register the actual
taken image and open the member update while we still have notCrashed.
Keep that update open across the filesystem operation. An abort can
use the no-effect result with the original claims. Only a logged move
sets d.ren. The floor and the old backend's ceiling remain unchanged. -/
theorem bornInstall_log (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (γd γf γcap : GName)
    (WLb : Nat → IProp GF) (R : Roots) (j : w64) (J i0 i : Ino)
    (h hd : NamesH) (l1 l2 : Qp) (u n : Nat) (D : Data) (d : DA)
    (hg : gnAtB g γf) (hfs : ∃ cf, theFs GF = some cf) (hlive : Robust.dbLive D)
    (hs : h.cur !! snap.snapDBName j = some (.file i))
    (hdur : CrashLeaves hd J go!"db" (durNamed i0) n)
    (hu : u < uint.nat j) (hp : d.pend = none) (hr : d.ren = none) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    let b := snap.snapDBName j;
    let dr := daRecv (uint.nat j) D d;
    let M := osAuMask ∖ ↑dataBN;
    ⊢ bornMember c L γd -∗ srvImageM c.γ j D -∗ snapSaved c.γsd j -∗
      imgPinB g j D -∗ ghostMapElem g.γT j DFrac.discard D -∗
      dbCertS c.γ (some (uint.nat j)) D -∗ □ WLb (uint.nat j) -∗
      osPathS (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard J -∗
      commitLbOr L n -∗ nameCrash h J b (durNamed i) -∗ bbolt.fileHoldsMDurS i D -∗
      floorCeilB γf γcap u -∗
      □ (∀ D0 : Data, ⌜d.db = some D0⌝ → monoNatLbOwn γf (uint.nat (metaIdx D0))) -∗
      dataAbsU γd (1 : Qp).half d -∗ recRowB g.γrc γf WLb d -∗
      notCrashed ={M, ∅}=∗ notCrashed ∗
        ∀ o : Option (Nat × Nat),
        let dx := if o.isSome then daRenStart (uint.nat j) dr else dr;
        iprop(renFileOut J J i (.only [b]) (.only [go!"db"]) b go!"db" h hd
          (.own (l1 + (1 : Qp).half)) (.own (l2 + (1 : Qp).half)) o ={∅, M}=∗
        renFileOut J J i (.only [b]) (.only [go!"db"]) b go!"db" h hd (.own l1) (.own l2) o ∗
        dataAbsU γd (1 : Qp).half dx ∗ recRowB g.γrc γf WLb dx ∗ floorCeilB γf γcap u ∗
        optLb WLb dx.ren ∗ ⌜runRenOk (some j) dx.ren (renImageB dx.ren dx.snaps)⌝ ∗
        runDbB c L g R WLb J i0 hd (some j) dx.ren (renImageB dx.ren dx.snaps) ∗
        runLendB c L g R (some j) dx.ren ∗
        (∃ (RH WH RU FU : IProp GF) (id : w64) (γw γc γt γa : GName),
          memberInvU (skelK c.γ.cl) RH WH RU FU c.γ.cl id γw γd γc γt γa ∗ snapAvailR γa (uint.nat j))) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro b dr M
  iintro #Hmem #Himg #Hsaved #Hpin #Hlit #Hcert #Hw #Hpath #Hlb #Hname Hfile Hf #Hdb Hd Hrow Hnc
  iunfold bornMember at Hmem
  icases Hmem with ⟨%RH, %WH, %RU, %FU, %id, %γw, %γc, %γt, %γa, #Hmi, #Hav⟩
  icases bornInstall_below γf γcap d u j hu $$ [$Hf $Hdb] with ⟨Hf, %hdb⟩
  imod recv_member_record c.γ RH WH RU FU id γw γd γc γt γa c.γsd γf g hg WLb 0 j D d M member_run_mask
    $$ Hmi Hav Himg Hsaved Hd Hrow Hnc with ⟨Hnc, Hd, Hrow, #Hav', -⟩
  icases recv_image_lb c.γ j D $$ Himg with ⟨%C, #Hclb, %hv⟩
  ihave Hau := serve_renStart (skelK c.γ.cl) (skelK_Clb_cmp c.γ.cl) RH WH RU FU c.γ.cl id
    γw γd γc γt γa (uint.nat j) (uint.nat j) C M member_run_mask $$ Hmi Hav' Hclb
  ihave Hacc := osAUncX_unfold (L := atCtxD L) _ _ _ M $$ Hau
  unfold osAUncXPre
  imod Hacc $$ Hnc with ⟨%a, Hα, Hnc, Hcl⟩
  icases dataAbsU_agree γd _ _ _ _ $$ Hα Hd with %ha
  subst a
  imodintro
  iframe Hnc
  iintro %o
  rcases o with _ | ⟨x, s⟩
  · iintro Hout
    icases Hcl with ⟨Hab, -⟩
    imod Hab $$ Hα with -
    isimp only [renFileOut, Fs.logOut, Fs.claimOut] at Hout
    icases Hout with ⟨-, H1, H2⟩
    icases bornInstall_restore c L g R J i j D h hd l1 l2 hs $$ [$Hpath $Hpin $Hlit $Hname $Hfile $H1 $H2]
      with ⟨Hlend, Hdbn, H1, H2⟩
    imodintro
    have hrr : dr.ren = none := hr
    isimp only [Option.isSome, Bool.false_eq_true, ↓reduceIte, hrr, runDbB, runLendB, optLb,
      renFileOut, Fs.logOut, Fs.claimOut]
    iframe Hd Hrow Hf
    iframe H1 H2 Hdbn Hlend
    isplitr; · ipureintro; exact Or.inl rfl
    iexists RH, WH, RU, FU, id, γw, γc, γt, γa
    iframe Hmi Hav'
  · iintro Hout
    iunfold dataAbsU at Hα Hd
    imod ghostVar_update_halves (daRenStart (uint.nat j) dr) γd _ _ $$ Hα Hd with ⟨Hα, Hd⟩
    icases Hcl with ⟨-, Hco⟩
    imod Hco $$ %() [Hα] with #Hav''
    · isplitr
      · ipureintro
        refine renStartPre_of_da c.γ.cl _ D dr ?_ hdb hp
        simp [dr, daRecv, GMap.lookup_insert_eq_iff]
      iunfold dataAbsU; iexact Hα
    ihave Hrow := recRowB_daRenStart g.γrc γf WLb (uint.nat j) dr $$ Hrow
    imod bornInstall_moved c L j J i0 i h hd l1 l2 x s n D hfs hlive hs hdur
      $$ [$Hlb $Hname $Hfile $Hout] with ⟨Hout, Hren, Hsrc, Hfile⟩
    have he : renImageB (some (uint.nat j)) dr.snaps = some D := by
      simp [dr, daRecv, renImageB, GMap.lookup_insert_eq_iff]
    imodintro
    isimp only [Option.isSome, ↓reduceIte]
    iunfold dataAbsU
    iframe Hout Hd Hrow Hf
    isimp only [daRenStart, optLb, runDbB, runLendB, he]
    isplitr; · imodintro; iexact Hw
    isplitr; · ipureintro; exact Or.inr ⟨rfl, by simp⟩
    isplitl [Hren Hsrc Hfile]
    · iexists D, i, x, renFileEnt J b J go!"db" i hd s
      iframe Hsrc Hren Hpath Hpin Hlit Hcert Hfile
      isplitr
      · ipureintro; exact ⟨rfl, by rw [hv.2]⟩
      imodintro; iexact Hw
    isplitr; · iempintro
    iexists RH, WH, RU, FU, id, γw, γc, γt, γa
    iframe Hmi Hav''

/-- I-S. The member receipt to be used at the directory sync. -/
def bornInstallReceipt (c : DataNU) (L : GooseLocalGS GF) (γd : GName) (j : w64) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (RH WH RU FU : IProp GF) (id : w64) (γw γc γt γa : GName),
    memberInvU (skelK c.γ.cl) RH WH RU FU c.γ.cl id γw γd γc γt γa ∗ snapAvailR γa (uint.nat j))

instance bornInstallReceipt_persistent (c : DataNU) (L : GooseLocalGS GF) (γd : GName) (j : w64) :
    Persistent (bornInstallReceipt c L γd j) := by
  unfold bornInstallReceipt
  infer_instance

set_option maxHeartbeats 4000000 in
/-- I-S, I-B, I-F. Lend the two names from the actual running store.
The code still owns a present source, so no rename is pending. Close
the store with the exact image on both outcomes, including retries. -/
theorem bornInstall_rep (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (eqD : Data → Data → Prop) (WLb : Nat → IProp GF) (R : Roots) (j : w64) (J i0 i : Ino)
    (h hd : NamesH) (l1 l2 : Qp) (u : Nat) (r : GName × Ino × Option Nat × GName) (D : Data) (owner : Option GName)
    (hg : gnAtB g γf) (hfs : ∃ cf, theFs GF = some cf) (hlive : Robust.dbLive D)
    (hs : h.cur !! snap.snapDBName j = some (.file i))
    (ht : hd.cur !! go!"db" = some (.file i0)) (hok : RootsOk R) (hu : u < uint.nat j) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    let b := snap.snapDBName j;
    let M := osAuMask ∖ ↑dataBN;
    let V := ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u r false owner);
    ⊢ bornMember c L γd -∗ srvImageM c.γ j D -∗ snapSaved c.γsd j -∗
      imgPinB g j D -∗ ghostMapElem g.γT j DFrac.discard D -∗
      dbCertS c.γ (some (uint.nat j)) D -∗ □ WLb (uint.nat j) -∗
      Robust.dataPin g.γR R -∗ osRoots (L := atCtxD L) R -∗
      osPathS (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard J -∗
      V -∗ dataRepB c eqD L g γd γf WLb (live := false) -∗
      osNames (L := atCtxD L) J (.only [b]) (.own l1) h -∗
      osNames (L := atCtxD L) J (.only [go!"db"]) (.own l2) hd -∗
      notCrashed ={M, ∅}=∗
        (osNames (L := atCtxD L) J (.only [b]) (.own (l1 + (1 : Qp).half)) h ∗
          osNames (L := atCtxD L) J (.only [go!"db"]) (.own (l2 + (1 : Qp).half)) hd) ∗
        notCrashed ∗ ∀ o : Option (Nat × Nat),
        renFileOut J J i (.only [b]) (.only [go!"db"]) b go!"db" h hd
          (.own (l1 + (1 : Qp).half)) (.own (l2 + (1 : Qp).half)) o ={∅, M}=∗
        renFileOut J J i (.only [b]) (.only [go!"db"]) b go!"db" h hd (.own l1) (.own l2) o ∗
        dataRepB c eqD L g γd γf WLb (live := false) ∗
          ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u r o.isSome owner) ∗
          bornInstallReceipt c L γd j := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro b M V
  unfold V b
  iintro #Hmem #Himg #Hsaved #Hpin #Hlit #Hcert #Hw #HpR #HR #Hpath Hv Hrep Hsrc Hdst Hnc
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, -, Hprov, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst] at Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨%hpr, ⟨%R0, %jd, %jm, %js, %old, %hd0, %hm, %hs0, %γt, %γk, %γl, %γh, %γc, %nl, %hf, #HpR0, #Hcpy, #H1, #H2, #H3,
    Hcd, Htd, Hcm, Hmr, Hsc, Hdbn, #Hnl, Hpk, #Hps, Htok, Htk, Hc1, Hc2, Hc3, Hlend, Hfr, Hroot⟩, #Hsn, #Hfl⟩
  ihave %eR := dataPin_agreeB g.γR R R0 $$ HpR HpR0
  subst R0
  ihave %he := bornInstall_directory c L R jd js J J hok hf.1 $$ []
  · iframe HR Hpath H3
  have hj := he.1
  subst js
  rcases hpr.2.1 with hr | ⟨hr, _⟩
  case inr =>
    isimp only [hr, runDbB] at Hdbn
    icases Hdbn with ⟨%Ds, %is, %xr, %er, -, Hren, -⟩
    ihave %hz := bornInstall_source_deleted c L j J is xr er l1 h $$ [$Hren $Hsrc]
    exact absurd (hz.symm.trans hs) (by simp)
  isimp only [hr, runDbB] at Hdbn
  isimp only [hr, runLendB] at Hlend
  icases bornInstall_join c L g γf WLb R jd J J j D h hd hs0 l1 l2 i i0 old hok hf.1 hs ht hf.2.2.2.1
    $$ [$Htr $Hlit $HR $Hpath $H3 $Hlend $Hdbn $Hsrc $Hdst]
    with ⟨Htr, ⟨-, %eh, %ei⟩, #Hname, Hfile, Hsrc, Hdst⟩
  subst hs0; subst old
  imod bornInstall_log c L g γd γf γc WLb R j J i0 i h hd l1 l2 u nl D d hg hfs hlive hs hf.2.2.1 hu hpr.1 hr
    $$ Hmem Himg Hsaved Hpin Hlit Hcert Hw Hpath Hnl Hname Hfile Hfr Hfl Hd Hrow Hnc with ⟨Hnc, Hmove⟩
  imodintro
  iframe Hsrc Hdst Hnc
  iintro %o Hout
  imod Hmove $$ %o Hout with ⟨Hout, Hd, Hrow, Hfr, Hren, %hok', Hdbn, Hlend, Hav⟩
  let dr := daRecv (uint.nat j) D d
  let dx := if o.isSome then daRenStart (uint.nat j) dr else dr
  have hx : dx.pend = none ∧ dx.db = d.db ∧ dx.prov = d.prov ∧ dx.snaps = dr.snaps := by
    cases o <;> simp [dx, dr, daRecv, daRenStart, hpr.1]
  have hz : o.isSome = dx.ren.isSome := by
    cases o <;> simp [dx, dr, daRecv, daRenStart, hr]
  imod ghostVar_update_halves (BornPh.running (some j) none u r o.isSome owner) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imodintro
  iframe Hout
  isplitr [Hv Hav]
  rotate_left
  · iframe Hv; iunfold bornInstallReceipt; iexact Hav
  iunfold dataRepB
  iexists dx
  ihave Hren := optLb_orInl WLb iprop(False) dx.ren $$ Hren
  iframe Hd Hren Hrow
  isimp only [hx.2.1, hx.2.2.1]
  iframe Hprov Hpv
  iexists n
  iframe Hn Hpf
  iexists (BornPh.running (some j) none u r o.isSome owner)
  iframe Hv'
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst, dataBodyB]
  iframe Htr
  isplitr; · ipureintro; exact ⟨hx.1, hok', hpr.2.2.1, hz⟩
  isplitl [Hcd Htd Hcm Hmr Hsc Hdbn Hpk Htok Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot]
  · iexists R, jd, jm, J, i0, hd0, hm, hd, γt, γk, γl, γh, γc, nl
    isimp only [hx.2.2.1]
    iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hdbn Hnl Hpk Hps Htok Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot
    ipureintro; exact hf
  isimp only [hx.2.1, hx.2.2.2, dr, daRecv]
  iframe Hfl
  iapply BigSepM.bigSepM_insert_delete.2
  isplitr
  · iexists j, D; iframe Hsaved Hpin; ipureintro; exact ⟨rfl, fun _ h => h⟩
  cases hj : d.snaps !! uint.nat j with
  | none =>
    have he : GMap.delete (uint.nat j) d.snaps = d.snaps := by
      apply GMap.ext_iff'.2
      intro t
      by_cases ht : t = uint.nat j
      · subst t; rw [GMap.lookup_delete, hj]
      · rw [GMap.lookup_delete_ne _ (Ne.symm ht)]
    have he2 : Iris.Std.delete d.snaps (uint.nat j) = d.snaps := he
    rw [he2]
    iexact Hsn
  | some Dold =>
    icases (BigSepM.bigSepM_delete (Φ := fun t D => iprop(∃ (k : w64) (V : backend.Data),
      ⌜uint.nat k = t ∧ ∀ D0, eqD D0 V → eqD D0 D⌝ ∗ snapSaved c.γsd k ∗ imgPinB g k V)) hj).1 $$ Hsn with ⟨-, Hrest⟩
    iexact Hrest

/-- I-S. Lend the member's database name to snapshot installation
using the free cell's permission. Return the permission also on retry. -/
theorem bornInstall_rep_window (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (γd γf key : GName)
    (eqD : Data → Data → Prop) (WLb : Nat → IProp GF) (R : Roots) (j : w64) (J i0 i : Ino)
    (h hd : NamesH) (l1 l2 : Qp) (u : Nat) (r : GName × Ino × Option Nat × GName) (D : Data) (owner : Option GName)
    (hg : gnAtB g γf) (hfs : ∃ cf, theFs GF = some cf) (hlive : Robust.dbLive D)
    (hs : h.cur !! snap.snapDBName j = some (.file i))
    (ht : hd.cur !! go!"db" = some (.file i0)) (hok : RootsOk R) (hu : u < uint.nat j) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    let b := snap.snapDBName j;
    let M := osAuMask ∖ ↑dataBN;
    let V := ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u r false owner);
    ⊢ bornMember c L γd -∗ srvImageM c.γ j D -∗ snapSaved c.γsd j -∗
      imgPinB g j D -∗ ghostMapElem g.γT j DFrac.discard D -∗
      dbCertS c.γ (some (uint.nat j)) D -∗ □ WLb (uint.nat j) -∗
      Robust.dataPin g.γR R -∗ osRoots (L := atCtxD L) R -∗
      osPathS (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard J -∗
      V -∗ runKeyB key (BornPh.running (some j) none u r false owner) -∗
      runIdleB γf -∗ dataRepB c eqD L g γd γf WLb (defrag := some key) (live := false) -∗
      osNames (L := atCtxD L) J (.only [b]) (.own l1) h -∗
      osNames (L := atCtxD L) J (.only [go!"db"]) (.own l2) hd -∗
      notCrashed ={M, ∅}=∗
        (osNames (L := atCtxD L) J (.only [b]) (.own (l1 + (1 : Qp).half)) h ∗
          osNames (L := atCtxD L) J (.only [go!"db"]) (.own (l2 + (1 : Qp).half)) hd) ∗
        notCrashed ∗ ∀ o : Option (Nat × Nat),
        renFileOut J J i (.only [b]) (.only [go!"db"]) b go!"db" h hd
          (.own (l1 + (1 : Qp).half)) (.own (l2 + (1 : Qp).half)) o ={∅, M}=∗
        renFileOut J J i (.only [b]) (.only [go!"db"]) b go!"db" h hd (.own l1) (.own l2) o ∗
        runKeyB key (BornPh.running (some j) none u r o.isSome owner) ∗
        runIdleB γf ∗ dataRepB c eqD L g γd γf WLb (defrag := some key) (live := false) ∗
          ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u r o.isSome owner) ∗
          bornInstallReceipt c L γd j := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro b M V
  unfold V b
  iintro #Hmem #Himg #Hsaved #Hpin #Hlit #Hcert #Hw #HpR #HR #Hpath Hv Hkey Hp Hrep Hsrc Hdst Hnc
  icases dataRepB_free c eqD L g γf WLb (some j) none u r false owner γd key
    $$ [$Hv $Hp $Hrep] with ⟨Hv, Hkey', Hp, Hrep⟩
  imod bornInstall_rep c L g γd γf eqD WLb R j J i0 i h hd l1 l2 u r D owner hg hfs hlive hs ht hok hu
    $$ Hmem Himg Hsaved Hpin Hlit Hcert Hw HpR HR Hpath Hv Hrep Hsrc Hdst Hnc with ⟨Hnames, Hnc, Hstep⟩
  imodintro; iframe Hnames Hnc
  iintro %o Hout
  imod Hstep $$ %o Hout with ⟨Hout, Hrep, Hv, Hrc⟩
  iunfold runKeyB at Hkey Hkey'
  imod ghostVar_update_halves (BornPh.running (some j) none u r o.isSome owner).writer key _ _ $$ Hkey Hkey' with ⟨Hkey, Hkey'⟩
  icases dataRepB_settle c eqD L g γf WLb (some j) none u r o.isSome owner γd key
    $$ [$Hv Hkey' $Hp $Hrep] with ⟨Hv, Hp, Hrep⟩
  · iExactEq Hkey'; rfl
  imodintro; iframe Hout Hp Hrep Hv Hrc
  iExactEq Hkey; rfl

set_option maxHeartbeats 4000000 in
/-- I-S, I-F. Serve the live backend's rename with the ticket obtained
at take. On a retry return the same ticket to the atomic update. On a
successful move give the caller its file resource and the receipt for
the exact snapshot alongside the running half. -/
theorem bornInstall_renStepAt [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (j : w64) (J old : Ino) (D : Data)
    (γo : VDB) (F : Ino → IProp GF) (dsn : GoString)
    (hdst : config.backendPathOf c.dd = child dsn go!"db") (hlive : Robust.dbLive D) (owner : Option GName)
    (writer : GName → (GName × Ino × Option Nat × GName) → BNames → IProp GF)
    [∀ γb r γB, Persistent (writer γb r γB)] (key : Option GName := none) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    let T := withBornWriteB γf key (bornTakenAt false c img eqD L γd γf WLb old J j D owner writer key);
    img L = srvImageM c.γ →
    T ∗ (∃ m : Membership, confAt c.γ.cl (uint.nat j) m ∗ confRowW c.γ.cl j D m) ∗ □ WLb (uint.nat j) ⊢
      renStep (snap.snapDBPath (config.snapDirOf c.dd) j) (config.backendPathOf c.dd)
        γo (some (1 : Qp).half) (some srvRowShare) J F
        (fun i => iprop(withBornWriteB γf key (bornTakenAt true c img eqD L γd γf WLb old J j D owner writer key) ∗ bornInstallReceipt c L γd j ∗ F i)) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro T hImg
  unfold T
  iintro ⟨Ht, Hconf, #Hw⟩
  icases (withBornWriteB_sep γf key _).1 $$ Ht with ⟨Ht, Hfree⟩
  iunfold bornTakenAt at Ht
  icases Ht with ⟨%g, %u, %r, %γB, %hg, #Hs, Hv, #Hmem, #Hrun, #Hpin, #Hlit, #Hi, #Hsaved,
    %R, #HpR, %hok, #HR, #Hpath⟩
  ihave #Himg : srvImageM c.γ j D $$ []
  · rw [← hImg]; iexact Hi
  icases recv_image_lb c.γ j D $$ Himg with ⟨%C, -, %hv⟩
  ihave #Hcert := bornInstall_certificate c j D (by rw [hv.2]) $$ [$Himg $Hconf]
  ihave #Hstore : dataStoreB c img eqD L g γd γf WLb (defrag := key) $$ []
  · iexact Hs
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, %hsto, -⟩
  obtain ⟨cf, hfs⟩ := hsto.2.1
  haveI : FsNoErrAll := by
    have hS : cf.S = Sf := cf.has.sem_eq.symm.trans Hf.sem_eq
    have h1 := cf.ne
    rw [hS] at h1
    exact h1
  iunfold renStep
  iright
  isimp only [onFs_eq, fracPlus, srvRowShare]
  iintro %R' %dd %bs %bt %i %i0 %h %hd %l1 %l2 %hp Hsrc Hdst HF
  obtain ⟨hsrc, hdst', hbs, hbt, hs, ht⟩ := hp
  rw [bootSnap.snapDBPath_child] at hsrc
  have eb := (snapCrash.child_inj (snap.snapDBName_nameOk j) hbs hsrc).2
  have et := (snapCrash.child_inj (show NameOk go!"db" by unfold NameOk; decide) hbt
    (hdst.symm.trans hdst')).2
  subst bs; subst bt
  iapply osAUnc_coiter (L := atCtxD L) _ _ _ iprop(
    osNames (L := atCtxD L) J (.only [snap.snapDBName j]) (.own l1) h ∗
    osNames (L := atCtxD L) J (.only [go!"db"]) (.own l2) hd ∗
    ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u r false owner key) ∗ bornWriteB γf key ∗ F i)
    $$ [] [Hsrc Hdst Hv Hfree HF]
  rotate_left
  · iframe Hv Hfree HF
    isplitl [Hsrc]; · iExactEq Hsrc; rfl
    iExactEq Hdst; rfl
  iintro !> ⟨Hsrc, Hdst, Hv, Hfree, HF⟩
  unfold osAUncPre
  iintro Hnc
  imod inv_acc dataBN_sub_osAu $$ Hinv with ⟨Hi', Hclose⟩
  imod Hi' with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod dataRepB_write c eqD L g γf WLb (some j) none u r false owner γd key
    $$ [$Hv $Hfree $Hrep] with ⟨Hv, Hrep, Hrestore⟩
  imod bornInstall_rep c L g γd γf eqD WLb R j J i0 i h hd l1 l2 u r D owner hg.1 hsto.2.1
      hlive hs ht hok hg.2.2
    $$ Hmem Himg Hsaved Hpin Hlit Hcert Hw HpR HR Hpath Hv Hrep Hsrc Hdst Hnc
    with ⟨Hnames, Hnc, Hmove⟩
  imodintro
  iframe Hnames Hnc
  isplit
  · iintro Hnames
    imod Hmove $$ %none [Hnames] with ⟨Hout, Hrep, Hv, -⟩
    · isimp only [renFileOut, Fs.logOut, Fs.claimOut]; iframe Hnames
    imod Hrestore $$ %(some j) %none %u %r %((none : Option (Nat × Nat)).isSome) %owner Hv Hrep with ⟨Hv, Hfree, Hrep⟩
    imod Hclose $$ [Hrep] with -
    · inext; ileft; iexact Hrep
    isimp only [renFileOut, Fs.logOut, Fs.claimOut] at Hout
    icases Hout with ⟨-, Hsrc, Hdst⟩
    imodintro
    isplitl [Hsrc]; · iExactEq Hsrc; rfl
    isplitl [Hdst]; · iExactEq Hdst; rfl
    isplitl [Hv]; · iExactEq Hv; rfl
    iframe Hfree HF
  iintro %o Hout
  imod Hmove $$ %o Hout with ⟨Hout, Hrep, Hv, Hav⟩
  imod Hrestore $$ %(some j) %none %u %r %o.isSome %owner Hv Hrep with ⟨Hv, Hfree, Hrep⟩
  imod Hclose $$ [Hrep] with -
  · inext; ileft; iexact Hrep
  imodintro
  isplitl [Hout]; · iExactEq Hout; rfl
  iintro %ho
  isimp only [ho] at Hv
  iframe Hav HF
  iapply (withBornWriteB_sep γf key _).2
  iframe Hfree
  iunfold bornTakenAt
  iexists g, u, r, γB
  iframe Hstore Hv Hmem Hrun Hpin Hlit Hsaved
  isplitr; · ipureintro; exact hg
  isplitr; · imodintro; iexact Hi
  iexists R
  iframe HpR HR Hpath
  ipureintro; exact hok

/-- I-S. Plain boot records use the same rename transition. -/
theorem bornInstall_renStep [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (j : w64) (J old : Ino) (D : Data)
    (γo : VDB) (F : Ino → IProp GF) (dsn : GoString)
    (hdst : config.backendPathOf c.dd = child dsn go!"db") (hlive : Robust.dbLive D) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    let T := bornTakenAt false c img eqD L γd γf WLb old J j D none;
    img L = srvImageM c.γ →
    T ∗ (∃ m : Membership, confAt c.γ.cl (uint.nat j) m ∗ confRowW c.γ.cl j D m) ∗ □ WLb (uint.nat j) ⊢
      renStep (snap.snapDBPath (config.snapDirOf c.dd) j) (config.backendPathOf c.dd)
        γo (some (1 : Qp).half) (some srvRowShare) J F
        (fun i => iprop(bornTakenAt true c img eqD L γd γf WLb old J j D ∗ bornInstallReceipt c L γd j ∗ F i)) :=
  bornInstall_renStepAt c img eqD L γd γf WLb j J old D γo F dsn hdst hlive none
    (fun γb r γB => runWriterB c L γf γb r γB none)

/-- I-S, I-B, I-F. At directory sync the taken index fixes the exact
payload, and agreement on the durable name fixes the inode. Join the
two shares for the open. The last wand restores the journal on retry. -/
theorem bornInstall_syncName (c : DataNU) (L : GooseLocalGS GF) (g : DataGB)
    (WLb : Nat → IProp GF) (R : Roots) (j : w64) (J old i : Ino) (hs h : NamesH)
    (d : DA) (D : Data) (q : Qp)
    (hok : runRenOk (some j) d.ren (renImageB d.ren d.snaps))
    (hz : true = d.ren.isSome) (hi : h.cur !! go!"db" = some (.file i)) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    let P := runDbB c L g R WLb J old hs (some j) d.ren (renImageB d.ren d.snaps);
    let N := fun q : Qp => osNames (L := atCtxD L) J (.only [go!"db"]) (.own q) h;
    P ∗ ghostMapElem g.γT j DFrac.discard D ∗ N q ∗ nameCrash h J go!"db" (durNamed i) ⊢
      ⌜d.ren = some (uint.nat j) ∧ d.snaps.lookup (uint.nat j) = some D ∧
        uint.nat (metaIdx D) = uint.nat j⌝ ∗
      nameCrash h J go!"db" (durNamed i) ∗ dbCertS c.γ (some (uint.nat j)) D ∗
      □ WLb (uint.nat j) ∗ N ((1 : Qp).half + q) ∗ bbolt.fileHoldsMDurC i D ∗
      (N ((1 : Qp).half + q) -∗ bbolt.fileHoldsMDurC i D -∗ P ∗ N q) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro P N
  have hr := (Or.resolve_left hok (by intro hr; simp [hr] at hz)).1
  unfold P N
  simp only [hr, runDbB]
  iintro ⟨⟨%V, %is, %xr, %er, %hv, Hsrc, Hren, #Hp, #Hpin, #Ht, #Hcert, #Hw, Hfile⟩, #Hlit, Hq, #Hdur⟩
  ihave %he := ghostMapElem_agree j g.γT _ _ V D $$ Ht Hlit
  subst V
  iunfold Robust.dataRenName at Hren
  icases Hren with ⟨%hfs, %hn, Hhalf, #Hboth, %h0, %cd, %hc, #Hprev⟩
  icases osNames_agree (L := atCtxD L) J (.only [go!"db"]) _ _ hn h $$ Hhalf Hq with %en
  subst hn
  have hi' : h.cur !! go!"db" = some (.file is) := by rw [hc.1]; exact hc.2.1
  have eq := hi'.symm.trans hi
  simp only [Option.some.injEq, Fs.Node.file.injEq] at eq
  subst is
  have hsplit := osNames_frac (GF := GF) (L := atCtxD L) J (.only [go!"db"]) (1 : Qp).half q h
  iframe Hdur Hcert Hfile
  isplitr; · ipureintro; exact ⟨trivial, hv.1, hv.2⟩
  isplitr; · imodintro; iexact Hw
  isplitl [Hhalf Hq]
  · iapply hsplit.2; iframe Hhalf Hq
  iintro HbothNames Hfile
  icases hsplit.1 $$ HbothNames with ⟨Hhalf, Hq⟩
  iframe Hq
  iexists D, i, xr, er
  iframe Hsrc Hp Hpin Ht Hcert Hfile
  isplitr; · ipureintro; exact hv
  isplitl [Hhalf]
  · iunfold Robust.dataRenName
    isplitr; · ipureintro; exact hfs
    iexists h
    iframe Hhalf Hboth
    iexists h0, cd
    iframe Hprev
    ipureintro; exact hc
  imodintro; iexact Hw

set_option maxHeartbeats 3500000 in
/-- I-S, I-B, I-F. The live open on an existing, durable name. Code
keeps a quarter outside the update. Hold the member open across the
filesystem step so that a retry restores its original half as well as
the file. Only a commit changes the member and the provenance halves. -/
theorem bornInstall_openStep (c : DataNU) (L : GooseLocalGS GF) (g : DataGB)
    (γd : GName) (WLb : Nat → IProp GF) (R : Roots) (j : w64) (J old i : Ino)
    (hs h : NamesH) (d : DA) (D : Data) (hlive : Robust.dbLive D)
    (hok : runRenOk (some j) d.ren (renImageB d.ren d.snaps))
    (hz : true = d.ren.isSome) (hi : h.cur !! go!"db" = some (.file i))
    (M : CoPset) (hN : (↑memberUN : CoPset) ⊆ M) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    let P := runDbB c L g R WLb J old hs (some j) d.ren (renImageB d.ren d.snaps);
    let N := fun q : Qp => osNames (L := atCtxD L) J (.only [go!"db"]) (.own q) h;
    let V := fun a : DA => iprop(dataAbsU γd (1 : Qp).half a ∗
      ghostVar g.γpv (1 : Qp).half (a.prov, a.db) ∗
      ∃ p : Option Nat × Option Data, ghostVar g.γpv (1 : Qp).half p);
    ⊢ bornInstallReceipt c L γd j -∗ srvImageM c.γ j D -∗
      ghostMapElem g.γT j DFrac.discard D -∗ nameCrash h J go!"db" (durNamed i) -∗
      V d -∗ P -∗ N Qp.quarter -∗ notCrashed ={M, ∅}=∗
      ⌜uint.nat (metaIdx D) = uint.nat j⌝ ∗ dbCertS c.γ (some (uint.nat j)) D ∗
      □ WLb (uint.nat j) ∗ N Qp.threeQuarters ∗ bbolt.openFileC h go!"db" D ∗ notCrashed ∗
      ((N Qp.threeQuarters -∗ bbolt.openFileC h go!"db" D ={∅, M}=∗ V d ∗ P ∗ N Qp.quarter) ∧
       (∀ (o : Option (Nat × Nat × Ino)) (i' : Ino), ⌜crIno go!"db" h o i'⌝ -∗
        crOut J (.only [go!"db"]) go!"db" h (.own Qp.threeQuarters) o ={∅, M}=∗
        ⌜o = none ∧ i' = i⌝ ∗ V (daRenDone (uint.nat j) D d) ∗
        N (1 : Qp).half ∗ N Qp.quarter)) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro P N V
  unfold P N V
  simp only [Robust.threeQuarters_half', bbolt.openFileC, hi, bbolt.fileHoldsMDurCI]
  iintro Hrec #Himg #Hlit #Hdur ⟨Hd, Hpv, %p, Hpv'⟩ Hdb Hq Hnc
  icases bornInstall_syncName c L g WLb R j J old i hs h d D Qp.quarter hok hz hi
    $$ [$Hdb $Hlit $Hq $Hdur] with ⟨%hd, -, #Hcert, #Hw, Hnames, Hfile, Hback⟩
  iunfold bornInstallReceipt at Hrec
  icases Hrec with ⟨%RH, %WH, %RU, %FU, %id, %γw, %γc, %γt, %γa, #Hmi, #Hav⟩
  icases recv_image_lb c.γ j D $$ Himg with ⟨%C, #Hlb, -⟩
  ihave Hau := serve_renDone (skelK c.γ.cl) (skelK_Clb_cmp c.γ.cl) RH WH RU FU c.γ.cl id
    γw γd γc γt γa (uint.nat j) (uint.nat j) D C M hN $$ Hmi Hav Hlb
  ihave Hacc := osAUncX_unfold (L := atCtxD L) _ _ _ M $$ Hau
  unfold osAUncXPre
  imod Hacc $$ Hnc with ⟨%x, Hα, Hnc, Hcl⟩
  icases dataAbsU_agree γd _ _ _ _ $$ Hα Hd with %hx
  subst x
  imodintro
  iframe Hcert Hnames Hnc
  isplitr; · ipureintro; exact hd.2.2
  isplitr; · imodintro; iexact Hw
  isplitl [Hfile]; · ileft; iexact Hfile
  isplit
  · iintro Hnames (Hfile | ⟨%he, -⟩)
    · icases Hcl with ⟨Hab, -⟩
      imod Hab $$ Hα with -
      ihave ⟨Hdb, Hq⟩ := Hback $$ Hnames Hfile
      imodintro
      iframe Hdb Hq Hd Hpv
      iexists p; iexact Hpv'
    · exact absurd he (Robust.dbLive_ne hlive)
  iintro %o %i' %hcr Hout
  rcases o with _ | ⟨x, s, k⟩
  case some =>
    isimp only [crOut] at Hout
    icases Hout with ⟨%hc, -⟩
    exact absurd (hi.symm.trans hc.1) (Option.some_ne_none _)
  have ei : i' = i := by
    simp only [crIno, hi, Option.some.injEq, Fs.Node.file.injEq] at hcr
    exact hcr.symm
  isimp only [crOut] at Hout
  icases (osNames_frac (L := atCtxD L) J (.only [go!"db"]) (1 : Qp).half Qp.quarter h).1
    $$ Hout with ⟨Hhalf, Hq⟩
  iunfold dataAbsU at Hα Hd
  imod ghostVar_update_halves (daRenDone (uint.nat j) D d) γd _ _ $$ Hα Hd with ⟨Hα, Hd⟩
  imod ghostVar_update_halves (some (uint.nat j), some D) g.γpv _ _ $$ Hpv Hpv' with ⟨Hpv, Hpv'⟩
  icases Hcl with ⟨-, Hco⟩
  imod Hco $$ %() [Hα] with _
  · isplitr
    · ipureintro; exact renDonePre_of_da c.γ.cl _ D d hd.1 hd.2.1
    iunfold dataAbsU; iexact Hα
  imodintro
  iframe Hhalf Hq
  isplitr; · ipureintro; exact ⟨rfl, ei⟩
  iunfold dataAbsU
  iframe Hd
  isplitl [Hpv]
  · isimp only [daRenDone]; iexact Hpv
  iexists (some (uint.nat j), some D); iexact Hpv'

private theorem live_open_masks (p : GoString) :
    let E := ((((⊤ : CoPset) ∖ ↑(dbNs p)) ∖ ↑osN) ∖ ↑osShN) ∖ ↑dataBN
    (↑cmtN : CoPset) ⊆ E ∧ (↑memberUN : CoPset) ⊆ E ∖ ↑cmtN := by
  intro E
  have hm : (↑memberUN : CoPset) ## ↑cmtN := by
    unfold memberUN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hd : (↑memberUN : CoPset) ## ↑(dbNs p) := by
    unfold memberUN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h1 : (↑bN : CoPset) ## ↑(dbNs p) := by
    unfold bN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h2 : (↑(dbNs p) : CoPset) ## ↑bN := fun q h => h1 q ⟨h.2, h.1⟩
  have hc : (↑(dbNs p) : CoPset) ## ↑cmtN := by
    unfold cmtN; exact ndot_preserve_disjoint_r _ h2
  have ins : ∀ q, q ∈ osAuMask ∖ ↑dataBN → q ∉ (↑(dbNs p) : CoPset) → q ∈ E := by
    intro q h hdb
    obtain ⟨h, hd⟩ := LawfulSet.mem_diff.1 h
    obtain ⟨h, hs⟩ := LawfulSet.mem_diff.1 h
    obtain ⟨h, ho⟩ := LawfulSet.mem_diff.1 h
    exact LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2
      ⟨LawfulSet.mem_diff.2 ⟨h, hdb⟩, ho⟩, hs⟩, hd⟩
  constructor
  · intro q hq
    exact ins q (writer_install_mask q hq) (fun h => hc q ⟨h, hq⟩)
  intro q hq
  exact LawfulSet.mem_diff.2 ⟨ins q (member_run_mask q hq) (fun h => hd q ⟨hq, h⟩), fun h => hm q ⟨hq, h⟩⟩

set_option maxHeartbeats 2800000 in
/-- I-S, I-B, I-L. The existing-file operation under the data store's
mask. Supply the new commit payload with the file. On retry restore both
owners. Only on success retire the old timer, advance the floor, clear
the taken row and record the installed image in the member. -/
theorem bornInstall_openCommit [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (γd γf γc ρ ρ' γc' : GName)
    (WLb : Nat → IProp GF) (hW : ∀ j k, j ≤ k → (WLb k ⊢ WLb j))
    (R : Roots) (j : w64) (J old i : Ino) (hs h : NamesH) (d : DA) (D : Data)
    (hlive : Robust.dbLive D) (hok : runRenOk (some j) d.ren (renImageB d.ren d.snaps))
    (hz : true = d.ren.isSome) (hi : h.cur !! go!"db" = some (.file i))
    (γB : BNames) (B : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF)
    (γt : GName) (Hk : Data → IProp GF)
    (A A' : IProp GF) [Timeless A] (u : Nat) (hu : u < uint.nat j) (path : GoString) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    let E := ((((⊤ : CoPset) ∖ ↑(dbNs path)) ∖ ↑osN) ∖ ↑osShN) ∖ ↑dataBN;
    let P := runDbB c L g R WLb J old hs (some j) d.ren (renImageB d.ren d.snaps);
    let N := fun q : Qp => osNames (L := atCtxD L) J (.only [go!"db"]) (.own q) h;
    let V := fun a : DA => iprop(dataAbsU γd (1 : Qp).half a ∗
      ghostVar g.γpv (1 : Qp).half (a.prov, a.db) ∗
      ∃ p : Option Nat × Option Data, ghostVar g.γpv (1 : Qp).half p);
    let K := fun Dl Dn => iprop(srvRetired ρ ∨ A ∗ kbStageB c γc g.γb d.prov Dl Dn);
    let K' := iprop(srvRetired ρ' ∨ A' ∗ kbStageB c γc' g.γb (some (uint.nat j)) D D);
    let T := iprop(srvLive ρ ∗ floorCeilB γf γc u ∗ srvLive ρ' ∗
      monoNatAuthOwn γc' 1 (uint.nat (metaIdx D)) ∗ A');
    let S := iprop(V d ∗ P ∗ N Qp.quarter ∗ token γt ∗ T ∗
      takeRowB g γf WLb (some j) ∗ recRowB g.γrc γf WLb d);
    ⊢ bornInstallReceipt c L γd j -∗ srvImageM c.γ j D -∗
      ghostMapElem g.γT j DFrac.discard D -∗ nameCrash h J go!"db" (durNamed i) -∗
      cmtInvLastR γB B W Pk Pkh Pr K γt Hk -∗ bootClosed g.γb -∗
      □ (⌜0 < uint.nat j⌝ → floorNz γf) -∗ S -∗ notCrashed ={E, ∅}=∗
      N Qp.threeQuarters ∗ bbolt.openFileC h go!"db" D ∗ K' ∗ notCrashed ∗
      ((N Qp.threeQuarters -∗ bbolt.openFileC h go!"db" D -∗ K' ={∅, E}=∗ S) ∧
       (∀ (o : Option (Nat × Nat × Ino)) (i' : Ino), ⌜crIno go!"db" h o i'⌝ -∗
        crOut J (.only [go!"db"]) go!"db" h (.own Qp.threeQuarters) o ={∅, E}=∗
        ⌜o = none ∧ i' = i⌝ ∗ V (daRenDone (uint.nat j) D d) ∗ N (1 : Qp).half ∗ N Qp.quarter ∗
        token γt ∗ srvRetired ρ ∗ A ∗ srvLive ρ' ∗ floorCeilB γf γc' (uint.nat j) ∗
        takeRowB g γf WLb none ∗ recRowB g.γrc γf WLb (daRenDone (uint.nat j) D d) ∗
        optLb WLb (some (uint.nat j)) ∗ monoNatLbOwn γf (uint.nat j) ∗ □ (∀ k : w64, ⌜uint.nat k ≤ uint.nat j⌝ -∗ rmTB γf WLb k))) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro E P N V K K' T S
  unfold S
  iintro Hrec Himg Hlit Hdur Hinv Hcl #Hnz ⟨HV, HP, Hq, Ht, HT, Htake, Hrow⟩ Hnc
  imod writer_install_open c γf γc g.γb ρ ρ' γc' d.prov γB B W Pk Pkh Pr old γt Hk
    A A' D u (uint.nat j) (Nat.le_of_lt hu) E (live_open_masks path).1
    $$ [$Hinv $Ht $Hnc $Hcl $Hnz $HT] with ⟨Hnc, Hprep⟩
  imod bornInstall_openStep c L g γd WLb R j J old i hs h d D hlive hok hz hi
    (E ∖ ↑cmtN) (live_open_masks path).2 $$ Hrec Himg Hlit Hdur HV HP Hq Hnc
    with ⟨%hj, #Hd, #Hw, Hnames, Hfile, Hnc, Hmember⟩
  icases Hprep $$ %hj Hd with ⟨HK, Htimer⟩
  imodintro
  iframe Hnames Hfile HK Hnc
  isplit
  · iintro Hnames Hfile HK
    icases Hmember with ⟨Hab, -⟩
    icases Htimer with ⟨Habort, -⟩
    imod Hab $$ Hnames Hfile with ⟨HV, HP, Hq⟩
    imod Habort $$ HK with ⟨Ht, HT⟩
    imodintro; iframe HV HP Hq HT Htake Hrow; iframe Ht
  iintro %o %i' %hcr Hout
  icases Hmember with ⟨-, Hco⟩
  icases Htimer with ⟨-, Hcommit⟩
  imod Hco $$ %o %i' %hcr Hout with ⟨%ho, HV, Hhalf, Hq⟩
  imod Hcommit with ⟨Ht, #Hret, HA, Hl', Hf, #Hlb⟩
  imodintro
  iframe HV Hhalf Hq Ht Hret HA Hl' Hf
  isplitr; · ipureintro; exact ho
  icases bornInstall_rows g γf WLb hW j (by omega) D d $$ [$Htake $Hrow $Hlb $Hw]
    with ⟨Ht', Hr', #Hopt, #Hrm⟩
  iframe Ht' Hr' Hopt Hlb Hrm

/-- I-S, I-L. Close the ticket from the actual post of the replacement
open. The commit handle, including the registered sync output, comes
from the opener at its fresh backend name. The store contributes its
matching half of the running phase through Qo. -/
theorem bornInstall_return (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (γd γf : GName)
    (WLb : Nat → IProp GF) (g : DataGB) (hg : gnAtB g γf)
    (j : w64) (J : Ino) (γt γc ρ gic gout : GName)
    (A : IProp GF) [Timeless A] (P : BParams) (W Pk : BNames → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    let path := config.backendPathOf c.dd;
    let K := fun (Dl Dn : Data) => iprop(srvRetired ρ ∨ A ∗ kbStageB c γc g.γb (some (uint.nat j)) Dl Dn);
    let Out := fun D : Data => iprop(srvRetired ρ ∨ monoNatLbOwn γc (uint.nat (metaIdx D)));
    let bm : BModeF .hasLC GF := .crash K (kbStageIC c g.γb) Out gic gout γt (gqOf γt) rfl
      (fun _ _ => by unfold K; infer_instance);
    let Qo := fun x : Option (Nat × Nat × Ino) × Ino =>
      iprop(ghostVar g.γv (1 : Qp).half
          (BornPh.running none none (uint.nat j) (γt, x.2, some (uint.nat j), γc) false (some ρ)) ∗
        onFs (nameAtFQJ path srvRowShare x.2 J) ∗
        □ (∀ k : w64, ⌜uint.nat k ≤ uint.nat j⌝ -∗ rmTB γf WLb k));
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ bornMember c L γd -∗
      ∀ (i : Ino) (γB : BNames), storage.openOutM path γB P W Pk false Qo i bm Pr Hk -∗
      £ 2 -∗ notCrashed ={⊤}=∗ notCrashed ∗ bornActive c img eqD L γd γf WLb γB i j ∗
        onFs (nameAtFQJ path srvRowShare i J) ∗ backend.inoCur γB.db (1 : Qp).half.half i ∗
        □ (∀ k : w64, ⌜uint.nat k ≤ uint.nat j⌝ -∗ rmTB γf WLb k) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro path K Out bm Qo
  simp only [bm, storage.openOutM, Qo]
  iintro #Hs #Hm %i %γB ⟨#Hci, ⟨%oc, Hv, Hp, #Hrm⟩, -, Hino, -⟩ - Hnc
  imodintro
  iframe Hnc Hp Hino Hrm
  iunfold bornActive
  iframe Hm
  iexists (some ρ)
  iunfold bornRunCode
  iexists g, (uint.nat j), (γt, i, some (uint.nat j), γc)
  iframe Hs Hv
  isplitr
  · ipureintro; exact ⟨hg, rfl, Nat.le_refl _⟩
  isimp only [runWriterB]
  iexists P, (W γB), (Pk γB), (Pk γB), A, (Pr γB), (kbStageIC c g.γb), (Hk γB), gic, gout
  isplitr
  · ipureintro; infer_instance
  iExactEq Hci; rfl

end arms
end Perennial.EtcdGrove.etcd_dist.Skel
