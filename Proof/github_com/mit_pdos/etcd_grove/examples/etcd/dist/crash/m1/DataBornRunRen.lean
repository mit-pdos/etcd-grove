/- I-S, I-B, I-F. Live install at the rename operation. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornMemberInstall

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
      iframe Hsrc Hren Hpath Hpin Hcert Hfile
      isplitr
      · ipureintro; exact ⟨rfl, by rw [hv.2]⟩
      imodintro; iexact Hw
    isplitr; · iempintro
    iexists RH, WH, RU, FU, id, γw, γc, γt, γa
    iframe Hmi Hav''

end arms
end Perennial.EtcdGrove.etcd_dist.Skel
