/- The defrag thread's view of a running member. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornPermit
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornTake

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend
open Perennial.EtcdGrove.Robust (atCtxD)

section member
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

variable (c : DataNU) (eqD : Data → Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf key : GName) (WLb : Nat → IProp GF)
    (r : GName × Ino × Option Nat × GName) (ρ : GName) (J : Ino)

/-- The cell's writer identity ignores the apply thread's private ticket. -/
def runCellKeyB (key : GName) (r : GName × Ino × Option Nat × GName) (ρ : GName) : IProp GF :=
  ghostVar key (1 : Qp).half (some (r, false, some ρ))

def runCellFreeB (γf key : GName) (r : GName × Ino × Option Nat × GName) (ρ : GName) : IProp GF :=
  iprop(runCellKeyB key r ρ ∗ runIdleB γf)

/-- The directory of the path claim, pinned once before the rename. -/
def runCellDirB (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (J : Ino) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ R : Roots, Robust.dataPin g.γR R ∗ ⌜RootsOk R⌝ ∗ osRoots (L := atCtxD L) R ∗
    osPathS (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard J)

/-- The snapshot ticket never appears in the hook. Each opening of
the member keeps the current ticket and floor in its own continuation.
Only the database inode and its history may change. -/
theorem dataRepB_defrag :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    runCellDirB c L g J ∗ runCellKeyB key r ρ ∗ dataRepB c eqD L g γd γf WLb (defrag := some key) ⊢
      runCellKeyB key r ρ ∗ ∃ (R : Roots) (old : Ino) (hs : NamesH) (nl : Nat),
        ⌜CrashLeaves hs J go!"db" (durNamed old) nl ∧ hs.cur !! go!"db" = some (.file old)⌝ ∗
        commitLbOr L nl ∗ runDbWindowB c L γf g R WLb J old hs none none none r (some ρ) ∗
        ∀ (cur : Ino) (h : NamesH) (n : Nat),
          ⌜CrashLeaves h J go!"db" (durNamed cur) n ∧ h.cur !! go!"db" = some (.file cur)⌝ -∗
          commitLbOr L n -∗ runDbWindowB c L γf g R WLb J cur h none none none r (some ρ) -∗
          dataRepB c eqD L g γd γf WLb (defrag := some key) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  simp only [runCellDirB, runCellKeyB, dataRepB, runKeyB]
  iintro ⟨⟨%R0, #HpR0, %hok, #HR, #Hpath⟩, Hcell, %d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf,
      %ph, Hv, Htr, Hkey, Hb⟩
  ihave %ha := ghostVar_agree key _ _ _ _ $$ Hkey Hcell
  cases ph with
  | rest | ropen | ren => cases ha
  | running x p u rt logged owner mode =>
    simp only [BornPh.writer, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl⟩ := ha
    isimp only [dataBodyB] at Hb
    icases Hb with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %γt, %γk, %γl, %γh, %γc, %nl, %hf,
      #HpR, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Hmr, Hsc, Hw, Hlb, #Hps, Hrest⟩, #Hsn, #Hfl⟩
    ihave %he := dataPin_agreeB g.γR R R0 $$ HpR HpR0
    subst R0
    ihave %hj := bornInstall_directory c L R jd js J J hok hf.1 $$ []
    · iframe HR Hpath H3
    have hjs := hj.1
    subst js
    have hr : d.ren = none := by
      have hl := hpr.2.2.2
      cases h : d.ren <;> simp [h] at hl ⊢
    have ht : rt = (γt, rt.2.1, d.prov, γc) := hf.2.2.2.2.1
    have hw (cur : Ino) (h : NamesH) :
        runDbWindowB c L γf g R WLb J cur h x d.ren (renImageB d.ren d.snaps)
          (γt, rt.2.1, d.prov, γc) (some ρ) =
        runDbWindowB c L γf g R WLb J cur h none none none rt (some ρ) := by
      rw [← ht, hr]; cases x <;> rfl
    isimp only [hw] at Hw
    iframe Hcell
    iexists R, i0, hs, nl
    iframe Hlb Hw
    isplitr; · ipureintro; exact ⟨hf.2.2.1, hf.2.2.2.1⟩
    iintro %cur %h %m %hc Hlb Hw
    iexists d; iframe Hd Hl1 Hl2 Hpv Hrow
    iexists n; iframe Hn Hpf
    iexists (BornPh.running x p u rt false (some ρ) mode)
    iframe Hv Htr Hkey
    isimp only [dataBodyB]
    iframe Hsn Hfl
    isplitr; · ipureintro; exact hpr
    iexists R, jd, jm, J, cur, hd, hm, h, γt, γk, γl, γh, γc, m
    isimp only [hw]
    iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hw Hlb Hps Hrest
    ipureintro; exact ⟨hf.1, hf.2.1, hc.1, hc.2, ht, hf.2.2.2.2.2⟩

/-- Open the database claim even if the ticket was just taken.
The caller can commit a rename, or restore the original name by
returning its half at the old history. -/
theorem dataRepB_lend (h : NamesH) (q : Qp) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    runCellDirB c L g J ∗ runCellFreeB γf key r ρ ∗ dataRepB c eqD L g γd γf WLb (defrag := some key) ∗
      osNames (L := atCtxD L) J (.only [go!"db"]) (.own q) h ⊢
    osNames (L := atCtxD L) J (.only [go!"db"]) (.own (q + (1 : Qp).half)) h ∗
      runCellKeyB key r ρ ∗ runPermitB γf ∗
      ∃ (R : Roots) (old : Ino) (nl : Nat),
        ⌜CrashLeaves h J go!"db" (durNamed old) nl ∧ h.cur !! go!"db" = some (.file old)⌝ ∗
        commitLbOr L nl ∗ runFileB g r.2.1 r.1 old r.2.2.1 r.2.2.2 (some ρ) ∗ runTokenB r.1 (some ρ) ∗
        (runDbWindowB c L γf g R WLb J old h none none none r (some ρ) -∗
          dataRepB c eqD L g γd γf WLb (defrag := some key)) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold runCellFreeB
  iintro ⟨Hdir, ⟨Hk, Hi⟩, Hb, Hn⟩
  icases dataRepB_defrag c eqD L g γd γf key WLb r ρ J $$ [$Hdir $Hk $Hb]
    with ⟨Hk, %R, %old, %hs, %nl, %hc, #Hlb, Hw, Hback⟩
  icases runDbWindowB_free c L γf g R WLb J old hs none none none r (some ρ)
    $$ [$Hi $Hw] with ⟨Hp, Hnames, Hf, Ht⟩
  isimp only [runDbB] at Hnames
  icases osNames_agree (L := atCtxD L) J (.only [go!"db"]) _ _ h hs $$ Hn Hnames with %he
  subst hs
  iframe Hk Hp
  isplitl [Hn Hnames]
  · iapply (osNames_frac (L := atCtxD L) J (.only [go!"db"]) q (1 : Qp).half h).2 $$ [$Hn $Hnames]
  iexists R, old, nl
  iframe Hlb Hf Ht
  isplitr; · ipureintro; exact hc
  iintro Hw
  iapply Hback $$ %old %h %nl [] Hlb Hw
  ipureintro; exact hc

/-- Name unchanged, either after an aborted rename or at reopen. -/
theorem dataRepB_restore (R : Roots) (old : Ino) (h : NamesH) (q : Qp) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    osNames (L := atCtxD L) J (.only [go!"db"]) (.own (q + (1 : Qp).half)) h ∗
      runCellKeyB key r ρ ∗ runPermitB γf ∗
      runFileB g r.2.1 r.1 old r.2.2.1 r.2.2.2 (some ρ) ∗ runTokenB r.1 (some ρ) ∗
      (runDbWindowB c L γf g R WLb J old h none none none r (some ρ) -∗
          dataRepB c eqD L g γd γf WLb (defrag := some key)) ⊢
    osNames (L := atCtxD L) J (.only [go!"db"]) (.own q) h ∗
      runCellFreeB γf key r ρ ∗ dataRepB c eqD L g γd γf WLb (defrag := some key) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨Hnames, Hk, Hp, Hf, Ht, Hback⟩
  icases (osNames_frac (L := atCtxD L) J (.only [go!"db"]) q (1 : Qp).half h).1
    $$ Hnames with ⟨Hn, Hhalf⟩
  icases runDbWindowB_settle c L γf g R WLb J old h none none none r (some ρ)
    $$ [$Hp Hhalf $Hf $Ht] with ⟨Hi, Hw⟩
  · iExactEq Hhalf; rfl
  iunfold runCellFreeB
  iframe Hn Hk Hi
  iapply Hback $$ Hw

/-- Discharge the receipt at the *current* member. The orientation
of the settled name switches at directory sync. -/
theorem dataRepB_sync (B : BNames) (cur : Ino) (D : Data) (gd : Gen) (qo : Qp) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ runCellDirB c L g J ∗ runCellKeyB key r ρ ∗
      runReceiptB γf (runLoanIdB B J cur D gd qo (1 : Qp).half.half (1 : Qp).half.half) ∗
      dataRepB c eqD L g γd γf WLb (defrag := some key) ∗
      nameAtFQJD (config.backendPathOf c.dd) (1 : Qp).half cur J ==∗
      dataRepB c eqD L g γd γf WLb (defrag := some key) ∗ runCellFreeB γf key r ρ ∗
      nameAtFQJ (config.backendPathOf c.dd) (1 : Qp).half cur J ∗ dghostVar B.opn (.own qo) false ∗
      genCur B.db (1 : Qp).half.half none ∗ swpGen B.db (1 : Qp).half.half D gd true := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨Hdir, Hk, Hr, Hb, Hname⟩
  icases dataRepB_defrag c eqD L g γd γf key WLb r ρ J $$ [$Hdir $Hk $Hb]
    with ⟨Hk, %R, %old, %hs, %nl, -, -, Hw, Hback⟩
  imod runDbWindowB_sync c L γf g R WLb J old hs none none none r (some ρ)
    B cur (config.snapDirOf c.dd) (1 : Qp).half D gd qo (1 : Qp).half.half (1 : Qp).half.half
    $$ [$Hw $Hr Hname] with ⟨Hi, Hname, Ho, Hg, Hs, %h, %n, %hc, Hlb, Hw⟩
  · iExactEq Hname; rfl
  imodintro
  iunfold runCellFreeB
  iframe Hk Hi Ho Hg Hs
  isplitl [Hlb Hw Hback]
  · iapply Hback $$ %cur %h %n [] Hlb Hw
    ipureintro; exact hc.2
  iExactEq Hname; rfl

/-- Install the selected backend's identity and put the other half in
the server cell. A fresh opening and a replacement both hold the two
shares of the previous identity when they publish the new writer. -/
theorem dataRepB_publish (x : Option w64) (p : Option (Ino × NamesH)) (u : Nat) (prev : BornPh) :
    let V := ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.running x p u r false (some ρ));
    ⊢ V ∗ runKeyB key prev ∗ runKeyB key prev ∗ runPermitB γf ∗ dataRepB c eqD L g γd γf WLb (live := false) ==∗
      V ∗ runCellFreeB γf key r ρ ∗ dataRepB c eqD L g γd γf WLb (defrag := some key) (live := false) := by
  intro V
  unfold V runKeyB runCellFreeB runCellKeyB
  iintro ⟨Hv, Hk, Hk', Hp, Hrep⟩
  imod ghostVar_update_halves (BornPh.running x p u r false (some ρ)).writer key _ _ $$ Hk Hk' with ⟨Hk, Hk'⟩
  icases dataRepB_settle c eqD L g γf WLb x p u r false (some ρ) γd key
    $$ [$Hv Hk $Hp $Hrep] with ⟨Hv, Hi, Hrep⟩
  · iExactEq Hk; rfl
  imodintro; iframe Hv Hi Hrep
  iExactEq Hk'; rfl

/-- Keep the commit token available to the rename step. At this point
the filesystem already got its no-crash token back. The caller's token
excludes the crashed branch of the backend commit invariant. -/
theorem runMovedPinB_for_commit (B : BNames) (old : Ino) (E : CoPset)
    (hE : (↑backend.inoMN : CoPset) ⊆ E) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    runMovedPinB (GF := GF) g r ρ B.db.ino old ∗ backend.inoPark B.db r.2.1 (gqOf r.1) ⊢
      token r.1 ∗ backend.inoHold B.db r.2.1 (gqOf r.1) old ∗
        ∀ cur : Ino, token r.1 -∗ backend.inoHold B.db r.2.1 (gqOf r.1) cur ={E}=∗
          runMovedPinB g r ρ B.db.ino cur := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold runMovedPinB
  iintro ⟨⟨#Hpin, Hi, Hl, Htok⟩, #Hp⟩
  iframe Htok
  isplitl [Hi]
  · iapply backend.inoHold_of_cur B.db r.2.1 (gqOf r.1) old $$ [$Hp Hi]
    iExactEq Hi; rfl
  iintro %cur Htok Hh
  imod backend.inoHold_take B.db r.2.1 (gqOf r.1) cur E hE $$ Hh with ⟨-, Hi⟩
  imodintro; iframe Hpin Hl Htok
  iExactEq Hi; rfl

end member
end Perennial.EtcdGrove.etcd_dist.Skel
