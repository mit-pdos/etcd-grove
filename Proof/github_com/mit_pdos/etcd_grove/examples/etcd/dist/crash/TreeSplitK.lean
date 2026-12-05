/- Lean-first (no Rocq counterpart).
# B4-R item 2: the new generation's tree, split for the WAL row and the backend's name row (2026-12-05)

`bkRowNext.law` (`CrashImageKLaw.lean`) takes, as a wand, the next generation's name row `bkNameF` for whatever file
the crashed tree names `db`. That row's `osNames` is the new generation's tree's (`crashRest_treeS'`), which the WAL
row's crash also takes. This module gives both from one step, in `MemberBoot`'s order (the WAL files taken, then
the tree): a fresh claim's crash promise holds at the committed bound `0`, the new history logging nothing
(`crashLeaves_fresh`, `bkNameF_fresh`).
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.CrashImageKLaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberCrash

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial
namespace EtcdGrove
namespace crashK
open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.etcd.server.v3.etcdserver memberCrash

/-- **A fresh claim's crash promise** (pure): when the history logs nothing, the claim on `b` at `j` taken from it
(`namesOf`) has no entries, so every crash leaves `b` as the tree has it now. -/
theorem crashLeaves_fresh (V : Hist) (hV : V.2 = []) (j : Ino) (b : GoString) (P : Option Node → Prop)
    (h : P (V.now.entry j b)) : CrashLeaves (namesOf V j (.only [b])) j b P 0 := by
  intro K _
  have hents : (namesOf V j (.only [b])).ents = [] := by
    rw [namesOf_ents, hV]; simp
  unfold NamesH.valAfter
  rw [hents]
  simp only [List.filter_nil, List.getLast?_nil]
  show P ((namesOf V j (.only [b])).boot !! b)
  unfold namesOf
  simp only
  rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem]), entsOf_lookup]
  have hnow : V.now = V.1 := by unfold Hist.now Hist.ops; rw [hV]; rfl
  rw [← hnow]; exact h

section fresh
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The backend's name row from a fresh claim** (the wand `bkRowNext.law` takes): at a generation whose history
`V` logs nothing, its claim on `db` of the snapshot directory `J` (`namesOf V J (.only ["db"])`, `snapDir_split`'s),
with the shared mode and a committed bound, is `bkNameF` for whatever file the tree names `db`. -/
theorem bkNameF_fresh (R : Roots) (V : Hist) (hV : V.2 = []) (J : Ino) :
    ⊢ osSharedInv R -∗ osCommitLb (GF := GF) 0 -∗
      osNames J (.only [go!"db"]) (DFrac.own 1) (namesOf V J (.only [go!"db"])) -∗
      ∀ i' : Ino, ⌜V.now.entry J go!"db" = some (.file i')⌝ -∗ bkNameF R J i' := by
  iintro #Hsh #Hlb Hn %i' %hdb
  iunfold bkNameF
  iframe Hsh
  iexists namesOf V J (.only [go!"db"])
  iframe Hn
  iunfold nameCrash
  iexists 0
  iframe Hlb
  ipureintro
  exact crashLeaves_fresh V hV J go!"db" (durNamed i') hdb

end fresh

section joint
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
include sem

/-- **The new generation's tree, split** (B4-R item 2; `MemberBoot`'s steps after the WAL files are taken, from
`crashRest_treeS'` on): at a crash of `L` into `L'`, the files `Dw` taken, the old generation's shared mode, the new
generation's `osInv` and the crash rest give the new history logging nothing, the new generation's shared mode, the
WAL directory's call permission (its root `r`), the snapshot directory's slots and its remaining pieces (path, call
permission, the claim on its other names: `snapDir_split`'s), the backend's name row for whatever file the tree names
`db` (`bkNameF_fresh`, the wand `bkRowNext.law` takes), and the crash rest switched (`tt = true`). -/
theorem treeSplitK (L L' : GooseLocalGS GF) (Q : OsState → OsState → Prop) (Dw : List Ino) (V' : Hist) (R : Roots)
    (dd sd r dir : GoString) (jd jm J jr : Ino) (E : CoPset) (hE : ↑osShN ⊆ E)
    (hwf : TreeWf R V'.now) (hR : RootsOk R) (hd : (dd, jd) ∈ R)
    (hsd : sd = joinPath dd [go!"member", go!"snap"])
    (h1 : V'.now.entry jd go!"member" = some (.dir jm)) (h2 : V'.now.entry jm go!"snap" = some (.dir J))
    (hr : (r, jr) ∈ R) (hne : dd ≠ r) (hu : IsUnder r dir) (hfit : ∀ i, PathFits (snap.snapDBPath sd i)) :
    ⊢ osSharedInv (L := etcd_dist.atCtx L) R -∗ osInv (L := etcd_dist.atCtx L') -∗
      crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) Dw false V' ={E}=∗
      ⌜V'.2 = []⌝ ∗ osSharedInv (L := etcd_dist.atCtx L') R ∗ osCallPerm (L := etcd_dist.atCtx L') (callKey R dir) 1 ∗
      ([∗list] i ∈ snap.allW64, snapCrash.snapSlotF (hG := ⟨G, etcd_dist.atCtx L'⟩) sd J V' i) ∗
      (∃ (q' qc' : Qp), osPathS (L := etcd_dist.atCtx L') R sd (DFrac.own q') J ∗ osCallPerm (L := etcd_dist.atCtx L') (callKey R sd) qc' ∗
        osNames (L := etcd_dist.atCtx L') J (.except snap.snapDirNames) (DFrac.own 1) (namesOf V' J (.except snap.snapDirNames))) ∗
      (∀ i' : Ino, ⌜V'.now.entry J go!"db" = some (.file i')⌝ -∗ bkNameF (hG := ⟨G, etcd_dist.atCtx L'⟩) R J i') ∗
      crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) Dw true V' := by
  iintro #Hsh #Hosi Hrest
  imod crashRest_treeS' Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') Dw V' R E hE $$ Hsh Hrest with ⟨%hV2, Hsh', Hrest⟩
  iunfold osShared at Hsh'
  icases Hsh' with ⟨#Hsh1, -, Hperms, -, Hall⟩
  imod snapClaims_new (hG := ⟨G, etcd_dist.atCtx L'⟩) R V' dd sd jd jm J E hE hwf hR hd hsd h1 h2 $$ Hsh1 Hall with ⟨Hp, HJ⟩
  icases osCallPerms_two (hG := ⟨G, etcd_dist.atCtx L'⟩) R dd r sd dir jd jr hR hd hr hne
    (by rw [hsd]; exact isUnder_joinPath _ _) hu $$ Hperms with ⟨Hcs, Hcw⟩
  imod snapDir_split (hG := ⟨G, etcd_dist.atCtx L'⟩) R sd J V' 1 1 E hE hfit $$ Hosi Hsh1 Hp Hcs HJ
    with ⟨Hslots, Hdbn, %q', %qc', Hp', Hcs', Hex⟩
  imod osCommitLb_zero (L := etcd_dist.atCtx L') with #Hlb
  imodintro
  iframe Hsh1 Hcw Hslots Hrest
  isplitr; · ipureintro; exact hV2
  isplitl [Hp' Hcs' Hex]
  · iexists q', qc'; iframe Hp' Hcs' Hex
  iapply (bkNameF_fresh (hG := ⟨G, etcd_dist.atCtx L'⟩) R V' hV2 J) $$ Hsh1 Hlb Hdbn

end joint

end crashK
end EtcdGrove
end Perennial
