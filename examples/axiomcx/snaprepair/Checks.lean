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

end snapChecks
end EtcdGrove
end Perennial
