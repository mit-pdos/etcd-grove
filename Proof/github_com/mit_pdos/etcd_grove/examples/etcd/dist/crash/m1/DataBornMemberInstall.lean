/- I-S, I-F. Update the member and the live data store together at rename and at syncDir. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornInstall
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RecvRecord

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors}
set_option maxHeartbeats 2000000

section source
variable [lctx : GoLocalContext] [G : GooseGlobalGS .hasLC GF]
variable [sem : go.Semantics] [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

open Iris.Std
open Perennial.EtcdGrove.Robust (atCtxD)

/-- I-S, I-F. At rename, match the store's source to the ticket both
by directory and by the data actually taken. A second image at the
same abstract index need not have identical bytes. -/
theorem bornInstall_source (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (γf : GName)
    (WLb : Nat → IProp GF) (R : Roots) (jd js J : Ino) (j : w64) (D : Data)
    (hok : RootsOk R) (hd : (c.dd, jd) ∈ R) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    takeRowB g γf WLb (some j) ∗ ghostMapElem g.γT j DFrac.discard D ∗
      osRoots (L := atCtxD L) R ∗ osPathS (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard J ∗
      osSpineDur jd [go!"member", go!"snap"] js ∗ lendBB c L g R (some j) ⊢
      takeRowB g γf WLb (some j) ∗ ⌜J = js⌝ ∗
      ∃ (i : Ino) (h : NamesH), ⌜h.cur !! snap.snapDBName j = some (.file i)⌝ ∗
        osNames (L := atCtxD L) J (.only [snap.snapDBName j]) (DFrac.own (1 : Qp).half) h ∗
        nameCrash h J (snap.snapDBName j) (durNamed i) ∗ bbolt.fileHoldsMDurS i D := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  simp only [lendBB, takeRowB]
  iintro ⟨⟨%T, Ha, #Hrow⟩, #Hlit, #HR, #Hp, #Hsp, %V, %src, %i, %h, %hcur, #Hs, Hn, Hcr, Hfile, -, #Hv⟩
  ihave %ht := ghost_map_lookup $$ Ha Hlit
  ihave %hv := ghost_map_lookup $$ Ha Hv
  obtain rfl := Option.some.inj (ht.symm.trans hv)
  ihave %he := bornInstall_directory c L R jd js J src hok hd $$ [$HR $Hp $Hs $Hsp]
  obtain ⟨hj, rfl⟩ := he
  isplitl [Ha]
  · iexists T; iframe Ha Hrow
  isplitr; · ipureintro; exact hj
  iexists i, h
  iframe Hn Hcr Hfile
  ipureintro; exact hcur

end source

variable [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics] [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- I-S. The running database is below the incoming snapshot. The
running floor bounds the database even if its name has no image. -/
theorem bornInstall_below (γf γc : GName) (d : DA) (u : Nat) (j : w64) (hj : u < uint.nat j) :
    floorCeilB (GF := GF) γf γc u ∗
      □ (∀ V : backend.Data, ⌜d.db = some V⌝ → monoNatLbOwn γf (uint.nat (metaIdx V))) ⊢
      floorCeilB γf γc u ∗ ⌜∀ V, d.db = some V → uint.nat (metaIdx V) < uint.nat j⌝ := by
  iintro ⟨Hf, #Hdb⟩
  cases d.db with
  | none =>
    iframe Hf
    ipureintro
    simp
  | some V =>
    ihave #Hlb := Hdb $$ %V %rfl
    icases floorCeilB_lb γf γc u (uint.nat (metaIdx V)) $$ Hf Hlb with ⟨Hf, %hle⟩
    iframe Hf
    ipureintro
    intro V' hv
    cases hv
    exact Nat.lt_of_le_of_lt hle hj

/-- I-S, I-F. Register the actual taken image at the member before
starting the rename. A directory pin alone does not establish membership
in the abstract snapshot map. The receipt is valid at this generation. -/
theorem bornInstall_member_start (γ : SrvRaft) (RH WH RU FU : IProp GF) (id : w64)
    (γw γd γc γt γa γsd γf γcap : GName) (g : DataGB) (hg : gnAtB g γf)
    (WLb : Nat → IProp GF) (k u : Nat) (j : w64) (V : backend.Data) (d : DA)
    (hj : u < uint.nat j) (hp : d.pend = none) (M : CoPset) (hN : (↑memberUN : CoPset) ⊆ M) :
    let dx := daRenStart (uint.nat j) (daRecv (uint.nat j) V d);
    ⊢ memberInvU (GF := GF) (skelK γ.cl) RH WH RU FU γ.cl id γw γd γc γt γa -∗
      snapAvailR γa k -∗ srvImageM γ j V -∗ snapSaved γsd j -∗
      floorCeilB γf γcap u -∗
      □ (∀ D : backend.Data, ⌜d.db = some D⌝ → monoNatLbOwn γf (uint.nat (metaIdx D))) -∗
      dataAbsU γd (1 : Qp).half d -∗ recRowB g.γrc γf WLb d -∗
      |NC={M}=> (dataAbsU γd (1 : Qp).half dx ∗ recRowB g.γrc γf WLb dx ∗
        floorCeilB γf γcap u ∗ snapAvailR γa (uint.nat j) ∗ □ bkImage.srvSnapSd γsd γf j) := by
  intro dx
  iintro #Hmi #Hav #Himg #Hsaved Hf #Hdb Hd Hrow Hnc
  icases bornInstall_below γf γcap d u j hj $$ [$Hf $Hdb] with ⟨Hf, %hdb⟩
  imod recv_member_record γ RH WH RU FU id γw γd γc γt γa γsd γf g hg WLb k j V d M hN
    $$ Hmi Hav Himg Hsaved Hd Hrow Hnc with ⟨Hnc, Hd, Hrow, #Hav', #Hsd⟩
  icases recv_image_lb γ j V $$ Himg with ⟨%C, #Hlb, -⟩
  ihave Hau := serve_renStart (skelK γ.cl) (skelK_Clb_cmp γ.cl) RH WH RU FU γ.cl id
    γw γd γc γt γa (uint.nat j) (uint.nat j) C M hN $$ Hmi Hav' Hlb
  ihave Hacc := osAUncX_unfold _ _ _ M $$ Hau
  unfold osAUncXPre
  imod Hacc $$ Hnc with ⟨%x, Hα, Hnc, Hcl⟩
  icases dataAbsU_agree γd _ _ _ _ $$ Hα Hd with %hx
  subst x
  iunfold dataAbsU at Hα Hd
  imod ghostVar_update_halves dx γd _ _ $$ Hα Hd with ⟨Hα, Hd⟩
  icases Hcl with ⟨-, Hco⟩
  imod Hco $$ %() [Hα] with _
  · isplitr
    · ipureintro
      refine renStartPre_of_da γ.cl _ V (daRecv (uint.nat j) V d) ?_ hdb hp
      simp [daRecv, GMap.lookup_insert_eq_iff]
    iunfold dataAbsU; iexact Hα
  ihave Hrow' := recRowB_daRenStart g.γrc γf WLb (uint.nat j) (daRecv (uint.nat j) V d) $$ Hrow
  imodintro
  iunfold dataAbsU
  iframe Hnc Hd Hrow' Hf Hav' Hsd

/-- I-S, I-B. At directory sync, commit the rename to the member and
advance both halves of the backend view to the installed image. -/
theorem bornInstall_member_done (γ : SrvRaft) (RH WH RU FU : IProp GF) (id : w64)
    (γw γd γc γt γa : GName) (g : DataGB) (j : w64) (V : backend.Data) (d : DA)
    (hr : d.ren = some (uint.nat j)) (hs : d.snaps.lookup (uint.nat j) = some V)
    (M : CoPset) (hN : (↑memberUN : CoPset) ⊆ M) :
    let dx := daRenDone (uint.nat j) V d;
    ⊢ memberInvU (GF := GF) (skelK γ.cl) RH WH RU FU γ.cl id γw γd γc γt γa -∗
      snapAvailR γa (uint.nat j) -∗ srvImageM γ j V -∗ dataAbsU γd (1 : Qp).half d -∗
      ghostVar g.γpv (1 : Qp).half (d.prov, d.db) -∗
      (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) -∗
      |NC={M}=> (dataAbsU γd (1 : Qp).half dx ∗ snapAvailR γa (uint.nat j) ∗
        ghostVar g.γpv (1 : Qp).half (dx.prov, dx.db) ∗
        ghostVar g.γpv (1 : Qp).half (some (uint.nat j), some V)) := by
  intro dx
  iintro #Hmi #Hav #Himg Hd Hpv ⟨%p, Hpv'⟩ Hnc
  icases recv_image_lb γ j V $$ Himg with ⟨%C, #Hlb, -⟩
  ihave Hau := serve_renDone (skelK γ.cl) (skelK_Clb_cmp γ.cl) RH WH RU FU γ.cl id
    γw γd γc γt γa (uint.nat j) (uint.nat j) V C M hN $$ Hmi Hav Hlb
  ihave Hacc := osAUncX_unfold _ _ _ M $$ Hau
  unfold osAUncXPre
  imod Hacc $$ Hnc with ⟨%x, Hα, Hnc, Hcl⟩
  icases dataAbsU_agree γd _ _ _ _ $$ Hα Hd with %hx
  subst x
  iunfold dataAbsU at Hα Hd
  imod ghostVar_update_halves dx γd _ _ $$ Hα Hd with ⟨Hα, Hd⟩
  imod ghostVar_update_halves (some (uint.nat j), some V) g.γpv _ _ $$ Hpv Hpv' with ⟨Hpv, Hpv'⟩
  icases Hcl with ⟨-, Hco⟩
  imod Hco $$ %() [Hα] with _
  · isplitr
    · ipureintro
      exact renDonePre_of_da γ.cl _ V d hr hs
    iunfold dataAbsU; iexact Hα
  imodintro
  iunfold dataAbsU
  iframe Hnc Hd Hav
  isplitl [Hpv]
  · isimp only [dx, daRenDone]; iexact Hpv
  iexact Hpv'

end Perennial.EtcdGrove.etcd_dist.Skel
