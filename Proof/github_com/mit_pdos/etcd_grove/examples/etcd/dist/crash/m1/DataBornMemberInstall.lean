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

/-- I-F, I-S. Match the rename's actual source and destination to the
running store. Return the histories and shares required by renStep. -/
theorem bornInstall_join (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (γf : GName)
    (WLb : Nat → IProp GF) (R : Roots) (jd js J : Ino) (j : w64) (D : Data)
    (h hd hs : NamesH) (l1 l2 : Qp) (i i0 old : Ino)
    (hok : RootsOk R) (hr : (c.dd, jd) ∈ R)
    (hc : h.cur !! snap.snapDBName j = some (.file i))
    (ht : hd.cur !! go!"db" = some (.file i0)) (ho : hs.cur !! go!"db" = some (.file old)) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    takeRowB g γf WLb (some j) ∗ ghostMapElem g.γT j DFrac.discard D ∗
      osRoots (L := atCtxD L) R ∗ osPathS (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard J ∗
      osSpineDur jd [go!"member", go!"snap"] js ∗ lendBB c L g R (some j) ∗
      osNames (L := atCtxD L) js (.only [go!"db"]) (.own (1 : Qp).half) hs ∗
      osNames (L := atCtxD L) J (.only [snap.snapDBName j]) (.own l1) h ∗
      osNames (L := atCtxD L) J (.only [go!"db"]) (.own l2) hd ⊢
      takeRowB g γf WLb (some j) ∗ ⌜J = js ∧ hd = hs ∧ i0 = old⌝ ∗
      nameCrash h J (snap.snapDBName j) (durNamed i) ∗ bbolt.fileHoldsMDurS i D ∗
      osNames (L := atCtxD L) J (.only [snap.snapDBName j]) (.own (l1 + (1 : Qp).half)) h ∗
      osNames (L := atCtxD L) J (.only [go!"db"]) (.own (l2 + (1 : Qp).half)) hd := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨Ht, #Hm, #HR, #Hp, #Hsp, Hl, Hd, H1, H2⟩
  icases bornInstall_source c L g γf WLb R jd js J j D hok hr $$ [$Ht $Hm $HR $Hp $Hsp $Hl]
    with ⟨Ht, %he, %u, %hh, %hu, Hs, #Hcr, Hfile⟩
  subst js
  icases osNames_agree (L := atCtxD L) J (.only [snap.snapDBName j]) _ _ hh h $$ Hs H1 with %eh
  subst hh
  icases osNames_agree (L := atCtxD L) J (.only [go!"db"]) _ _ hs hd $$ Hd H2 with %ed
  subst hs
  have eu := hu.symm.trans hc
  have eo := ho.symm.trans ht
  simp only [Option.some.injEq, Fs.Node.file.injEq] at eu eo
  subst u; subst old
  iframe Ht Hcr Hfile
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
  isplitl [H1 Hs]
  · iapply (osNames_frac (L := atCtxD L) J (.only [snap.snapDBName j]) l1 (1 : Qp).half h).2
    iframe H1 Hs
  iapply (osNames_frac (L := atCtxD L) J (.only [go!"db"]) l2 (1 : Qp).half hd).2
  iframe H2 Hd

/-- I-S, I-F. On abort or no effect, return the two claims to code
and reassemble the store's outstanding take with its original file. -/
theorem bornInstall_restore (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (R : Roots)
    (J i : Ino) (j : w64) (D : Data) (h hd : NamesH) (l1 l2 : Qp)
    (hc : h.cur !! snap.snapDBName j = some (.file i)) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    osPathS (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard J ∗
      imgPinB g j D ∗ ghostMapElem g.γT j DFrac.discard D ∗
      nameCrash h J (snap.snapDBName j) (durNamed i) ∗ bbolt.fileHoldsMDurS i D ∗
      osNames (L := atCtxD L) J (.only [snap.snapDBName j]) (.own (l1 + (1 : Qp).half)) h ∗
      osNames (L := atCtxD L) J (.only [go!"db"]) (.own (l2 + (1 : Qp).half)) hd ⊢
      lendBB c L g R (some j) ∗
      osNames (L := atCtxD L) J (.only [go!"db"]) (.own (1 : Qp).half) hd ∗
      osNames (L := atCtxD L) J (.only [snap.snapDBName j]) (.own l1) h ∗
      osNames (L := atCtxD L) J (.only [go!"db"]) (.own l2) hd := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  simp only [lendBB]
  iintro ⟨#Hp, #Hi, #Ht, #Hcr, Hfile, H1, H2⟩
  icases (osNames_frac (L := atCtxD L) J (.only [snap.snapDBName j]) l1 (1 : Qp).half h).1
    $$ H1 with ⟨H1, Hs⟩
  icases (osNames_frac (L := atCtxD L) J (.only [go!"db"]) l2 (1 : Qp).half hd).1
    $$ H2 with ⟨H2, Hd⟩
  iframe Hd H1 H2
  iexists D, J, i, h
  iframe Hp Hs Hcr Hfile Hi Ht
  ipureintro; exact hc

/-- I-F, I-S. At a successful rename, split off code's shares and keep
the two store histories at one journal position. Only the snapshot file
becomes closed here. The old backend may still be running. -/
theorem bornInstall_moved (c : DataNU) (L : GooseLocalGS GF) (j : w64) (J i0 i : Ino)
    (h hd : NamesH) (l1 l2 : Qp) (x s n : Nat) (D : Data)
    (hfs : ∃ cf, theFs GF = some cf) (hlive : Robust.dbLive D)
    (hs : h.cur !! snap.snapDBName j = some (.file i))
    (hdur : CrashLeaves hd J go!"db" (durNamed i0) n) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    let b := snap.snapDBName j
    let e := renFileEnt J b J go!"db" i hd s
    commitLbOr L n ∗ nameCrash h J b (durNamed i) ∗ bbolt.fileHoldsMDurS i D ∗
      renFileOut J J i (.only [b]) (.only [go!"db"]) b go!"db" h hd
        (.own (l1 + (1 : Qp).half)) (.own (l2 + (1 : Qp).half)) (some (x, s)) ⊢
      |==> (renFileOut J J i (.only [b]) (.only [go!"db"]) b go!"db" h hd
          (.own l1) (.own l2) (some (x, s)) ∗
        Robust.dataRenName J i0 i x e ∗ bornRenSrc c L (uint.nat j) J i x e ∗ bbolt.fileHoldsMDurC i D) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  let b := snap.snapDBName j
  let e := renFileEnt J b J go!"db" i hd s
  have hw : e.op.Writes J b := by simp [e, renFileEnt, Fs.MetaOp.Writes, Fs.MetaOp.slots]
  have hdw : e.op.Writes J go!"db" := by
    unfold e renFileEnt
    exact Or.inl (by simp [Fs.MetaOp.slots])
  have hcd : (<[go!"db" := Fs.Node.file i]> hd.cur) !! go!"db" = some (Fs.Node.file i) :=
    GMap.lookup_insert _ _ _
  simp only [renFileOut, Fs.logOut, Fs.claimOut]
  iintro ⟨#Hlb, #Hsrc, Hfile, Hlog, H1, H2⟩
  imod (osCommitLb_zero (L := atCtxD L)) with #Hz
  ihave #Hdb : nameCrash hd J go!"db" (durNamed i0) $$ []
  · iunfold nameCrash
    iexists n
    isplitr
    · iunfold commitLbOr at Hlb
      icases Hlb with (%hn | Hn)
      · subst n; iexact Hz
      iexact Hn
    ipureintro; exact hdur
  ihave #Hnew := nameCrash_rename (hd := hd) (i0 := i0) (x := x) hdw hcd $$ Hdb
  ihave Hfc := bbolt.fileHoldsMDurS_C _ _ (Robust.dbLive_ne hlive) $$ Hfile
  icases (osNames_frac (L := atCtxD L) J (.only [b]) l1 (1 : Qp).half _).1 $$ H1 with ⟨H1, Hs⟩
  icases (osNames_frac (L := atCtxD L) J (.only [go!"db"]) l2 (1 : Qp).half _).1 $$ H2 with ⟨H2, Hd⟩
  imodintro
  isplitl [Hlog H1 H2]
  · iframe Hlog H1 H2
  isplitl [Hd]
  · iunfold Robust.dataRenName
    isplitr; · ipureintro; exact hfs
    iexists _
    iframe Hd Hnew
    iexists hd, _
    iframe Hdb
    ipureintro; exact ⟨rfl, hcd, hdw⟩
  iframe Hfc
  iunfold bornRenSrc
  iexists j, b, h
  iframe Hs Hsrc
  ipureintro; exact ⟨rfl, bootSnap.snapDBPath_child _ _, snap.snapDBName_nameOk j, hs, hw⟩

/-- While the rename is pending, every share of the same source name
sees it deleted. In particular a successful source lookup excludes a
second rename, even when the caller holds a different fraction. -/
theorem bornInstall_source_deleted (c : DataNU) (L : GooseLocalGS GF) (j : w64)
    (J i : Ino) (x : Nat) (e : Fs.LogEntry) (q : Qp) (h : NamesH) :
    bornRenSrc c L (uint.nat j) J i x e ∗
      osNames (L := atCtxD L) J (.only [snap.snapDBName j]) (DFrac.own q) h ⊢
      ⌜h.cur !! snap.snapDBName j = none⌝ := by
  iintro ⟨Hsrc, Hcode⟩
  iunfold bornRenSrc at Hsrc
  icases Hsrc with ⟨%k, %b, %h0, ⟨%hk, %hpe, %hb, -, -⟩, Hs, -⟩
  have ek : k = j := by word
  subst k
  rw [bootSnap.snapDBPath_child] at hpe
  have eb := (snapCrash.child_inj (snap.snapDBName_nameOk j) hb hpe).2
  subst b
  ihave %eh := osNames_agree (L := atCtxD L) J (.only [snap.snapDBName j]) _ _ _ h $$ Hs Hcode
  subst h
  ipureintro
  exact GMap.lookup_delete _ _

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
