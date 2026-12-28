/-
**Checks of the repaired snapshot directory** (2026-12-28; not built, imported by nothing). What the two refutations
(`../savedbrelink`, `../snaprelheld`, over the texts until `ee6b2a7e5ec`) needed, shown impossible from the directory's
resources, and the texts at degenerate choices of `SnapRel` and of the file extension.

* `body_saved_noClaim`: nobody but the directory has the whole claim on a saved index's name. The first refutation kept the
  name free (`fileFreeQ`, the whole claim) across the second save.
* `body_ticket_noRm`: whoever has a taken file's ticket cannot have its removal fact. The second refutation gave the
  removal fact to `ReleaseSnapDBs` with the file taken.
* `body_noFs`: without a file extension no directory exists, so the two axioms claim nothing.
* `hold_false_of_rm`: a removal fact that always holds (`rm := True`) makes the hold false: nothing is ever taken.
* `hold_false_of_dup`: a hold that can be duplicated (`hold := True`, any persistent one) is false: nothing is ever taken.
* `body_save_again`: a second save of a saved index, whatever its state. Either a file is there and nothing changes, or
  the name is free (its slot moved or gone) and the directory lends the whole claim and takes back the link of any file
  with its certificate. The link is written as its log entry: the semantics has no `link` yet.
* `relFree`: any removal fact with the hold `False` is a `SnapRel`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirCrash
public import GooseLang.Ext.Fs.TreeSharedRoots
public import GooseLang.Ext.Fs.PathAgree
import all Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace snapChecks

open Iris Iris.BI Iris.ProofMode Fs snap backend

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

variable [go.BasicIntoValInj]

section fs
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- A fraction of the claim on index `i`'s name. -/
def frag (sd : GoString) (i : w64) (q : Qp) (J : Ino) (h : NamesH) : IProp GF :=
  iprop(∃ (R : Roots) (d : GoString) (dq : DFrac), ⌜snapDBPath sd i = child d (snapDBName i)⌝ ∗
    osSharedInv R ∗ osPathS R d dq J ∗ osNames J (.only [snapDBName i]) (DFrac.own q) h)

/-- The whole claim excludes any fraction. -/
theorem claim_excl (sd : GoString) (i : w64) (q : Qp) (J J' : Ino) (h h' : NamesH) :
    frag sd i q J' h' ∗ snapClaim sd i J h ⊢ |={⊤}=> (False : IProp GF) := by
  have e : ∀ d, snapDBPath sd i = child d (snapDBName i) → d = sd := fun d hd =>
    (snapCrash.child_inj (snapDBName_nameOk i) (snapDBName_nameOk i)
      ((bootSnap.snapDBPath_child sd i).symm.trans hd)).1.symm
  unfold frag snapClaim
  iintro ⟨⟨%R', %d', %dq', %hd', #Hs', Hp', Hn'⟩, ⟨%R, %d, %dq, %qc, %hp, -, #Hs, Hp, -, Hn⟩⟩
  have h1 := e d hp.1
  have h2 := e d' hd'
  clear e hd' hp
  subst h1 h2
  imod osSharedInv_roots R ⊤ CoPset.subseteq_top $$ Hs with #Hr
  imod osSharedInv_roots R' ⊤ CoPset.subseteq_top $$ Hs' with #Hr'
  ihave %hj := osPathS_agree_roots R R' _ _ _ J J' $$ Hr Hr' Hp Hp'
  subst hj
  have hN : (NameSet.only [snapDBName i]) ≠ .only [] := by intro hc; cases hc
  irevert Hn Hn'
  rw [osNames_of_ne _ _ hN, osNames_of_ne _ _ hN]
  iintro Hn Hn'
  icases gElem_valid_2 _ _ _ _ _ _ _ $$ Hn Hn' with %hv
  exfalso
  have hle : ((1 : Qp) + q).val ≤ 1 := hv.1
  have hq := q.property
  simp only [Qp.val_add, Qp.val_one] at hle
  grind

theorem claim_frag (sd : GoString) (i : w64) (J : Ino) (h : NamesH) :
    snapClaim (GF := GF) sd i J h ⊢ frag sd i 1 J h := by
  unfold frag snapClaim
  iintro ⟨%R, %d, %dq, %qc, %hp, -, #Hs, Hp, -, Hn⟩
  iexists R, d, dq
  iframe Hs Hp Hn
  ipureintro; exact hp.1

/-- The slot of a taken file has at least half of the claim on its name. -/
theorem takenSlot_frag (ne : FsNoErrAll) (sd : GoString) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF)
    (i : w64) (st : TakeSt) : takenSlot sd img Rm i st ⊢ ∃ (q : Qp) (J : Ino) (h : NamesH), frag sd i q J h := by
  have hfs := theFs_eq GF (ne := ne)
  obtain ⟨⟨J, h, is, D⟩, o⟩ := st
  cases o with
  | none =>
    unfold takenSlot takenHeld
    simp only [onFs_some hfs]
    iintro ⟨⟨Hn, -, -⟩, -, -⟩
    iunfold nameAtFQH at Hn
    icases Hn with ⟨%R, %d, %dq, %qc, %hp, -, #Hs, Hp, -, Hn⟩
    iexists (1 : Qp).half, J, h
    iunfold frag
    iexists R, d, dq
    iframe Hs Hp Hn
    ipureintro; exact hp.1
  | some xe =>
    obtain ⟨x, e⟩ := xe
    unfold takenSlot takenMoved
    simp only [onFs_some hfs]
    iintro ⟨⟨%h', Hc, -⟩, -, -⟩
    iexists 1, J, h'
    iapply claim_frag $$ Hc

end fs

/-- **The claim on a saved index's name is the directory's** (see the file header). -/
theorem body_saved_noClaim (sd : GoString) (γd γt : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF)
    (i : w64) (J : Ino) (h : NamesH) :
    snapDirBody sd γd γt img Rm ∗ snapSaved γd i ∗ onFs (snapClaim sd i J h) ⊢ |={⊤}=> (False : IProp GF) := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [onFs_none hfs]
    iintro ⟨-, -, H⟩; iexfalso; iexact H
  letI := S; letI := ok; letI := has; letI := ne
  simp only [onFs_some hfs]
  iintro ⟨Hb, #Hsv, Hcl⟩
  iunfold snapDirBody at Hb
  icases Hb with ⟨%M, %E, %F, %G, %T, Ha, -, -, %hTG, -, HM, -, HTs, HGs, -⟩
  iunfold snapSaved at Hsv
  ihave %hEi := ghost_map_lookup $$ Ha Hsv
  have hE : E.lookup i ≠ none := by simp [hEi]
  cases hMi : M.lookup i with
  | some D =>
    icases (BigSepM.bigSepM_delete (Φ := fun (j : w64) (D : backend.Data) => iprop(snapFileAt sd E j D ∗
      □ img j D)) hMi).1 $$ HM with ⟨⟨Hf, -⟩, -⟩
    iunfold snapFileAt at Hf
    icases Hf with (⟨-, Hf⟩ | ⟨%hn, -⟩)
    rotate_left
    · exact absurd hn hE
    iunfold fileAtDurS at Hf
    isimp only [onFs_some hfs] at Hf
    iunfold fileAtCrashFS at Hf
    icases Hf with ⟨%R, %d, %b, %dq, %j, %qc, %h', %is, %hp, -, #Hs, Hp, -, Hn, -, -⟩
    have hb := (snapCrash.child_inj (snapDBName_nameOk i) hp.2.1 ((bootSnap.snapDBPath_child sd i).symm.trans hp.1)).2
    subst hb
    iapply claim_excl sd i 1 J j h h'
    iframe Hcl
    iunfold frag
    iexists R, d, dq
    iframe Hs Hp Hn
    ipureintro; exact hp.1
  | none =>
    rcases (hTG i).2 ⟨hE, hMi⟩ with ht | hg
    · obtain ⟨st, hst⟩ := Option.ne_none_iff_exists'.1 ht
      icases (BigSepM.bigSepM_delete (Φ := fun (j : w64) (st : TakeSt) => takenSlot sd img Rm j st) hst).1 $$ HTs
        with ⟨Hs, -⟩
      icases takenSlot_frag ne sd img Rm i st $$ Hs with ⟨%q, %J', %h', Hs⟩
      iapply claim_excl sd i q J J' h h'
      iframe Hs Hcl
    · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hg
      icases (BigSepM.bigSepM_delete (Φ := fun (j : w64) (_u : Unit) => takenGone sd Rm j) hu).1 $$ HGs with ⟨Hg, -⟩
      iunfold takenGone at Hg
      isimp only [onFs_some hfs] at Hg
      icases Hg with ⟨⟨%J', %h', Hc, -⟩, -⟩
      iapply claim_excl sd i 1 J J' h h'
      iframe Hcl
      iapply claim_frag $$ Hc

/-- The file at a saved index's name, as a save that finds it there sees it: any fraction of the claim, naming a file. -/
def present [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (sd : GoString) (i : w64) : IProp GF :=
  iprop(∃ (q : Qp) (J : Ino) (h : NamesH) (is : Ino), frag sd i q J h ∗ ⌜h.cur !! snapDBName i = some (.file is)⌝)

/-- What a save that finds the name free needs: the whole claim, and the directory back once any link of any file with its
certificate is logged there, after the name's earlier entries. -/
def linkStep [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (sd : GoString) (img : w64 → backend.Data → IProp GF)
    (i : w64) (B : IProp GF) : IProp GF :=
  iprop(∃ (J : Ino) (h : NamesH), snapClaim sd i J h ∗ ⌜h.cur !! snapDBName i = none⌝ ∗
    ∀ (y : Nat) (e : LogEntry) (is : Ino) (D : backend.Data),
      ⌜(∀ xe ∈ h.ents, xe.1 < y) ∧ e.op.Writes J (snapDBName i)⌝ -∗
      snapClaim sd i J (h.log y e (<[snapDBName i := .file is]> h.cur)) -∗ bbolt.fileHoldsMDurS is D -∗ □ img i D -∗ B)

/-- Saving again over a **moved** slot. -/
theorem moved_save_again [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (ne : FsNoErrAll) (sd : GoString)
    (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) (i : w64) (J : Ino) (h : NamesH) (is : Ino)
    (D : backend.Data) (x : Nat) (e : LogEntry) :
    takenMoved sd img Rm i J h is D x e ⊢
      (takenMoved sd img Rm i J h is D x e ∧ present sd i) ∨ linkStep sd img i (takenMoved sd img Rm i J h is D x e) := by
  have hfs := theFs_eq GF (ne := ne)
  iintro H
  iunfold takenMoved at H
  isimp only [onFs_some hfs] at H
  icases H with ⟨⟨%h', Hc, %hm, #Hnc, Hf⟩, #Hi, Hh⟩
  icases Hf with (%hn | ⟨%i', %D', %hs, Hf, #Hi'⟩)
  · iright
    obtain ⟨hw, rfl | ⟨y, e', i', -, -, rfl⟩⟩ := hm
    rotate_left
    · exact absurd hn (by simp [NamesH.log])
    iunfold linkStep
    iexists J, h.log x e (GMap.delete (snapDBName i) h.cur)
    iframe Hc
    isplitr; · ipureintro; exact hn
    iintro %y %e' %is' %D' %hy Hc Hf #Hi'
    iunfold takenMoved
    simp only [onFs_some hfs]
    isplitr [Hh]
    rotate_left
    · iframe Hi Hh
    iexists _
    iframe Hc Hnc
    isplitr
    · ipureintro
      exact ⟨hw, .inr ⟨y, e', is', hy.1 (x, e, GMap.delete (snapDBName i) h.cur) (by simp [NamesH.log]), hy.2, rfl⟩⟩
    iright
    iexists is', D'
    iframe Hf Hi'
    ipureintro; simp [NamesH.log]
  · ileft
    isplit
    · iunfold takenMoved
      simp only [onFs_some hfs]
      isplitr [Hh]
      rotate_left
      · iframe Hi Hh
      iexists h'
      iframe Hc Hnc
      isplitr; · ipureintro; exact hm
      iright; iexists i', D'; iframe Hf Hi'; ipureintro; exact hs
    · iunfold present
      iexists 1, J, h', i'
      isplitl
      · iapply claim_frag $$ Hc
      ipureintro; exact hs

/-- Saving again over a **gone** slot. -/
theorem gone_save_again [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (ne : FsNoErrAll) (sd : GoString)
    (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) (i : w64) :
    takenGone sd Rm i ⊢ (takenGone sd Rm i ∧ present sd i) ∨ linkStep sd img i (takenGone sd Rm i) := by
  have hfs := theFs_eq GF (ne := ne)
  iintro H
  iunfold takenGone at H
  isimp only [onFs_some hfs] at H
  icases H with ⟨⟨%J, %h', Hc, %hd, #Hnc⟩, #Hr⟩
  cases hv : h'.cur !! snapDBName i with
  | none =>
    iright
    iunfold linkStep
    iexists J, h'
    iframe Hc
    isplitr; · ipureintro; exact hv
    iintro %y %e %is %D %hy Hc - -
    iunfold takenGone
    simp only [onFs_some hfs]
    iframe Hr
    iexists J, _
    iframe Hc
    have hnd : notDir ((<[snapDBName i := Node.file is]> h'.cur) !! snapDBName i) := by
      intro K; rw [GMap.lookup_insert]; simp
    isplitr; · ipureintro; exact hnd
    iunfold nameCrash at Hnc
    icases Hnc with ⟨%n, #Hlb, %hcl⟩
    iunfold nameCrash
    iexists n
    iframe Hlb
    ipureintro; exact crashLeaves_log hcl hnd
  | some v =>
    cases v with
    | dir K => exact absurd hv (hd K)
    | file is =>
      ileft
      isplit
      · iunfold takenGone
        simp only [onFs_some hfs]
        iframe Hr
        iexists J, h'
        iframe Hc Hnc
        ipureintro; exact hd
      · iunfold present
        iexists 1, J, h', is
        isplitl
        · iapply claim_frag $$ Hc
        ipureintro; exact hv

/-- **Saving again a saved index** (see the file header), whatever its state: in the directory, held, moved or gone. -/
theorem body_save_again [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (ne : FsNoErrAll) (sd : GoString)
    (γd γt : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) (i : w64) :
    snapDirBody sd γd γt img Rm ∗ snapSaved γd i ⊢
      (snapDirBody sd γd γt img Rm ∧ present sd i) ∨ linkStep sd img i (snapDirBody sd γd γt img Rm) := by
  have hfs := theFs_eq GF (ne := ne)
  iintro ⟨Hb, #Hsv⟩
  iunfold snapDirBody at Hb
  icases Hb with ⟨%M, %E, %F, %G, %T, Ha, HT, %hMF, %hTG, %hTn, HM, HF, HTs, HGs, #HEs⟩
  iunfold snapSaved at Hsv
  ihave %hEi := ghost_map_lookup $$ Ha Hsv
  have hE : E.lookup i ≠ none := by simp [hEi]
  cases hMi : M.lookup i with
  | some D =>
    ileft
    isplit
    · iunfold snapDirBody
      iexists M, E, F, G, T
      iframe Ha HT HM HF HTs HGs HEs
      ipureintro; exact ⟨hMF, hTG, hTn⟩
    icases (BigSepM.bigSepM_delete (Φ := fun (j : w64) (D : backend.Data) => iprop(snapFileAt sd E j D ∗
      □ img j D)) hMi).1 $$ HM with ⟨⟨Hf, -⟩, -⟩
    iunfold snapFileAt at Hf
    icases Hf with (⟨-, Hf⟩ | ⟨%hn, -⟩)
    rotate_left
    · exact absurd hn hE
    iunfold fileAtDurS at Hf
    isimp only [onFs_some hfs] at Hf
    iunfold fileAtCrashFS at Hf
    icases Hf with ⟨%R, %d, %b, %dq, %j, %qc, %h', %is, %hp, -, #Hs, Hp, -, Hn, -, -⟩
    have hb := (snapCrash.child_inj (snapDBName_nameOk i) hp.2.1 ((bootSnap.snapDBPath_child sd i).symm.trans hp.1)).2
    subst hb
    iunfold present
    iexists 1, j, h', is
    isplitl
    · iunfold frag
      iexists R, d, dq
      iframe Hs Hp Hn
      ipureintro; exact hp.1
    ipureintro; exact hp.2.2.1
  | none =>
    rcases (hTG i).2 ⟨hE, hMi⟩ with ht | hg
    · obtain ⟨⟨⟨J, h, is, D⟩, o⟩, hst⟩ := Option.ne_none_iff_exists'.1 ht
      icases (BigSepM.bigSepM_delete (Φ := fun (j : w64) (st : TakeSt) => takenSlot sd img Rm j st) hst).1 $$ HTs
        with ⟨Hs, HTs⟩
      ihave Hback : iprop(takenSlot sd img Rm i ((J, h, is, D), o) -∗ snapDirBody sd γd γt img Rm)
        $$ [Ha HT HM HF HTs HGs]
      · iintro Hs
        iunfold snapDirBody
        iexists M, E, F, G, T
        iframe Ha HT HM HF HGs HEs
        isplitr; · ipureintro; exact hMF
        isplitr; · ipureintro; exact hTG
        isplitr; · ipureintro; exact hTn
        iapply (BigSepM.bigSepM_delete (Φ := fun (j : w64) (st : TakeSt) => takenSlot sd img Rm j st) hst).2
        iframe Hs HTs
      cases o with
      | none =>
        ileft
        isplit
        · iapply Hback $$ Hs
        ihave Hs := (show takenSlot sd img Rm i ((J, h, is, D), none) ⊢ takenHeld sd img Rm i J h is D from .rfl) $$ Hs
        iunfold takenHeld at Hs
        isimp only [onFs_some hfs] at Hs
        icases Hs with ⟨⟨Hn, -, -⟩, -, -⟩
        iunfold nameAtFQH at Hn
        icases Hn with ⟨%R, %d, %dq, %qc, %hp, -, #Hs, Hp, -, Hn⟩
        iunfold present
        iexists (1 : Qp).half, J, h, is
        isplitl
        · iunfold frag
          iexists R, d, dq
          iframe Hs Hp Hn
          ipureintro; exact hp.1
        ipureintro; exact hp.2.2.1
      | some xe =>
        obtain ⟨x, e⟩ := xe
        ihave Hs := (show takenSlot sd img Rm i ((J, h, is, D), some (x, e)) ⊢ takenMoved sd img Rm i J h is D x e
          from .rfl) $$ Hs
        icases moved_save_again ne sd img Rm i J h is D x e $$ Hs with (Hs | Hs)
        · ileft
          isplit
          · icases Hs with ⟨Hs, -⟩
            iapply Hback
            iapply (show takenMoved sd img Rm i J h is D x e ⊢ takenSlot sd img Rm i ((J, h, is, D), some (x, e))
              from .rfl) $$ Hs
          · icases Hs with ⟨-, Hs⟩; iexact Hs
        · iright
          iunfold linkStep at Hs
          icases Hs with ⟨%J', %h', Hc, %hn, Hs⟩
          iunfold linkStep
          iexists J', h'
          iframe Hc
          isplitr; · ipureintro; exact hn
          iintro %y %e' %is' %D' %hy Hc Hf #Hi
          iapply Hback
          iapply (show takenMoved sd img Rm i J h is D x e ⊢ takenSlot sd img Rm i ((J, h, is, D), some (x, e))
            from .rfl)
          iapply Hs $$ %y %e' %is' %D' %hy Hc Hf Hi
    · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hg
      icases (BigSepM.bigSepM_delete (Φ := fun (j : w64) (_u : Unit) => takenGone sd Rm j) hu).1 $$ HGs
        with ⟨Hg, HGs⟩
      ihave Hback : iprop(takenGone sd Rm i -∗ snapDirBody sd γd γt img Rm) $$ [Ha HT HM HF HTs HGs]
      · iintro Hs
        iunfold snapDirBody
        iexists M, E, F, G, T
        iframe Ha HT HM HF HTs HEs
        isplitr; · ipureintro; exact hMF
        isplitr; · ipureintro; exact hTG
        isplitr; · ipureintro; exact hTn
        iapply (BigSepM.bigSepM_delete (Φ := fun (j : w64) (_u : Unit) => takenGone sd Rm j) hu).2
        iframe Hs HGs
      icases gone_save_again ne sd img Rm i $$ Hg with (Hs | Hs)
      · ileft
        isplit
        · icases Hs with ⟨Hs, -⟩
          iapply Hback $$ Hs
        · icases Hs with ⟨-, Hs⟩; iexact Hs
      · iright
        iunfold linkStep at Hs
        icases Hs with ⟨%J', %h', Hc, %hn, Hs⟩
        iunfold linkStep
        iexists J', h'
        iframe Hc
        isplitr; · ipureintro; exact hn
        iintro %y %e' %is' %D' %hy Hc Hf #Hi
        iapply Hback
        iapply Hs $$ %y %e' %is' %D' %hy Hc Hf Hi

/-- **No release between the take and the durable rename** (see the file header). -/
theorem body_ticket_noRm (sd : GoString) (γd γt : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF)
    (i : w64) (st : TakeSt) :
    snapDirBody sd γd γt img Rm ∗ snapTicket γt i st ∗ Rm i ⊢ (False : IProp GF) := by
  unfold snapDirBody snapTicket
  iintro ⟨⟨%M, %E, %F, %G, %T, -, HT, -, -, -, -, -, HTs, -, -⟩, Ht, Hr⟩
  ihave %hT := ghost_map_lookup $$ HT Ht
  icases (BigSepM.bigSepM_delete (Φ := fun (j : w64) (s : TakeSt) => takenSlot sd img Rm j s) hT).1 $$ HTs with ⟨Hs, -⟩
  iapply takenSlot_noRm sd img Rm i st $$ [$Hs $Hr]

/-- **No file extension, no directory**: some index is in one of the maps, and each of them needs a claim. -/
theorem body_noFs (h0 : theFs GF = none) (sd : GoString) (γd γt : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) : snapDirBody sd γd γt img Rm ⊢ (False : IProp GF) := by
  unfold snapDirBody
  iintro ⟨%M, %E, %F, %G, %T, -, -, %hF, %hTG, -, HM, HF, HTs, HGs, -⟩
  cases hMi : M.lookup (W64 0) with
  | some D =>
    icases (BigSepM.bigSepM_delete (Φ := fun (j : w64) (D : backend.Data) => iprop(snapFileAt sd E j D ∗
      □ img j D)) hMi).1 $$ HM with ⟨⟨Hf, -⟩, -⟩
    iunfold snapFileAt at Hf
    iunfold fileAtDurS at Hf
    iunfold fileAtPend at Hf
    isimp only [onFs_none h0] at Hf
    icases Hf with (⟨-, Hf⟩ | ⟨-, Hf⟩)
    · iexact Hf
    · iexact Hf
  | none =>
    by_cases hE : E.lookup (W64 0) = none
    · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 ((hF _).2 ⟨hE, hMi⟩)
      icases (BigSepM.bigSepM_delete (Φ := fun (j : w64) (_u : Unit) => fileFreeDur (snapDBPath sd j)) hu).1 $$ HF
        with ⟨Hf, -⟩
      iunfold fileFreeDur at Hf
      isimp only [onFs_none h0] at Hf
      iexact Hf
    rcases (hTG _).2 ⟨hE, hMi⟩ with ht | hg
    · obtain ⟨⟨⟨J, h, is, D⟩, o⟩, hst⟩ := Option.ne_none_iff_exists'.1 ht
      icases (BigSepM.bigSepM_delete (Φ := fun (j : w64) (st : TakeSt) => takenSlot sd img Rm j st) hst).1 $$ HTs
        with ⟨Hs, -⟩
      cases o with
      | none =>
        iunfold takenSlot at Hs
        iunfold takenHeld at Hs
        isimp only [onFs_none h0] at Hs
        icases Hs with ⟨Hs, -⟩; iexact Hs
      | some xe =>
        iunfold takenSlot at Hs
        iunfold takenMoved at Hs
        isimp only [onFs_none h0] at Hs
        icases Hs with ⟨Hs, -⟩; iexact Hs
    · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hg
      icases (BigSepM.bigSepM_delete (Φ := fun (j : w64) (_u : Unit) => takenGone sd Rm j) hu).1 $$ HGs with ⟨Hg, -⟩
      iunfold takenGone at Hg
      isimp only [onFs_none h0] at Hg
      icases Hg with ⟨Hg, -⟩; iexact Hg

omit go_gctx hG in
/-- A removal fact that always holds leaves no hold. -/
theorem hold_false_of_rm (Rm : SnapRel GF) (i : w64) (h : ⊢ Rm.rm i) : Rm.hold i ⊢ False := by
  iintro Hh
  ihave Hr := h
  iapply Rm.hold_rm i
  iframe Hh Hr

omit go_gctx hG in
/-- A hold that can be duplicated is false: `hold := True`, or any persistent choice, takes nothing. -/
theorem hold_false_of_dup (Rm : SnapRel GF) (i : w64) (h : Rm.hold i ⊢ Rm.hold i ∗ Rm.hold i) : Rm.hold i ⊢ False :=
  h.trans (Rm.hold_excl i i)

omit go_gctx hG in
/-- Any removal fact, persistent or not, with no hold: a directory from which nothing is taken. -/
def relFree (rm : w64 → IProp GF) : SnapRel GF where
  rm := rm
  hold := fun _ => iprop(False)
  hold_excl := fun _ _ => by iintro ⟨H, -⟩; iexact H
  hold_rm := fun _ => by iintro ⟨H, -⟩; iexact H

#print axioms body_saved_noClaim
#print axioms body_ticket_noRm
#print axioms body_noFs
#print axioms hold_false_of_rm
#print axioms hold_false_of_dup
#print axioms body_save_again

end snapChecks
end EtcdGrove
end Perennial
