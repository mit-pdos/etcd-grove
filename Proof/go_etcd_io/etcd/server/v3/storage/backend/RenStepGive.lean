/-
**The caller's update at a rename's commit, given the source's name for good** (2026-12-28). `renStepG src dst γ c1 s1 s2
J F Qr` is what `os.Rename.spec` takes: code lends all it has of the source's claim (`c1`; with the caller's share `s1`
the whole claim, `fracRest`), with the directory's path and a share of its call permission, and does not get it back once
the rename took effect. So the caller can put the whole claim where another call may use the name before this one
returns: the snapshot directory's invariant, in which a later save links a new file at the moved file's name.

A caller that keeps the emptied name in code (the defragmentation) has the update `renStep` (`RenStep.lean`), and
`renStep_give`: it gets `fileFreeQ src c1`, the name free, with what its update leaves.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RenStep

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode
open Fs

section au
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- What an `osAUnc` gives at its commit, transformed by a resource held with it. -/
theorem osAUnc_wand {A : Type} (α : IProp GF) (β Q Q' : A → IProp GF) (M : CoPset) :
    osAUnc α β Q M ∗ (∀ o, Q o -∗ Q' o) ⊢ osAUnc α β Q' M := by
  iintro H
  iapply osAUnc_coiter α β Q' iprop(osAUnc α β Q M ∗ (∀ o, Q o -∗ Q' o)) M $$ [] H
  iintro !> ⟨Hau, Hw⟩
  ihave Hacc := osAUnc_unfold α β Q M $$ Hau
  unfold osAUncPre
  iintro Hnc
  imod Hacc $$ Hnc with ⟨Hα, Hnc, Hcl⟩
  imodintro
  iframe Hα Hnc
  isplit
  · iintro Hα
    icases Hcl with ⟨Hcl, -⟩
    imod Hcl $$ Hα with H
    imodintro
    isplitl [H]
    · iexact H
    · iexact Hw
  · iintro %o Hβ
    icases Hcl with ⟨-, Hcl⟩
    imod Hcl $$ %o Hβ with H
    imodintro
    iapply Hw $$ H

end au

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Code's fraction and the caller's share are the whole claim. -/
theorem fracRest_plus {c : Qp} {s : Option Qp} (h : fracRest c s) : fracPlus c s = 1 := by
  cases s with
  | none => exact h
  | some s => exact h

/-- See the file header. As `renStep`, but the source's claim is lent whole and is the caller's after the rename. -/
def renStepG (src dst : GoString) (γ : VDB) (c1 : Qp) (s1 s2 : Option Qp) (j' : Ino) (F Qr : Ino → IProp GF)
    (M : CoPset := osAuMask) : IProp GF :=
  iprop(⌜theFs GF = none⌝ ∨ onFs iprop(∀ (R : Roots) (d bs bt : GoString) (is i0 : Ino) (h h' : NamesH) (l2 qc : Qp),
    ⌜src = child d bs ∧ dst = child d bt ∧ NameOk bs ∧ NameOk bt ∧ h.cur !! bs = some (.file is) ∧
      h'.cur !! bt = some (.file i0) ∧ PathFits src⌝ -∗
    -- the directory the claims are in
    osInv -∗ osSharedInv R -∗ osPathS R d DFrac.discard j' -∗ osCallPerm (callKey R d) qc -∗
    osNames j' (.only [bs]) (DFrac.own c1) h -∗ osNames j' (.only [bt]) (DFrac.own l2) h' -∗
    F is -∗ osAUnc iprop(osNames j' (.only [bs]) (DFrac.own (fracPlus c1 s1)) h ∗
        osNames j' (.only [bt]) (DFrac.own (fracPlus l2 s2)) h')
      (renFileOut j' j' is (.only [bs]) (.only [bt]) bs bt h h' (DFrac.own (fracPlus c1 s1))
        (DFrac.own (fracPlus l2 s2)))
      (fun o => iprop(⌜o.isSome⌝ -∗
        claimOut j' (.only [bt]) (DFrac.own l2) h' (renFileEnt j' bs j' bt is h') (<[bt := .file is]> h'.cur) o ∗
        Qr is)) M))

/-- **A caller that keeps the emptied name** (see the file header). -/
theorem renStep_give (src dst : GoString) (γ : VDB) (c1 : Qp) (s1 s2 : Option Qp) (J : Ino) (F Qr : Ino → IProp GF)
    (M : CoPset) :
    renStep (GF := GF) src dst γ s1 s2 J F Qr M ⊢
      renStepG src dst γ c1 s1 s2 J F (fun is => iprop(Qr is ∗ fileFreeQ src c1)) M := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · unfold renStepG
    iintro -; ileft; ipureintro; exact hfs
  · letI := S; letI := ok; letI := has
    unfold renStep renStepG fileFreeQ
    simp only [onFs_some hfs]
    iintro (%hn | H)
    · rw [hfs] at hn; cases hn
    iright
    iintro %R %d %bs %bt %is %i0 %h %h' %l2 %qc %hp #Hinv #Hsh Hp Hcp H1 H2 HF
    obtain ⟨hs, ht, hbs, hbt, hi, hi', hfit⟩ := hp
    ihave Hau := H $$ %R %d %bs %bt %is %i0 %h %h' %c1 %l2 [] H1 H2 HF
    · ipureintro; exact ⟨hs, ht, hbs, hbt, hi, hi'⟩
    iapply osAUnc_wand
    iframe Hau
    iintro %o ⟨Ho, HQ⟩ %hso
    obtain ⟨⟨x, s⟩, rfl⟩ := Option.isSome_iff_exists.1 hso
    isimp only [renFileOut, claimOut] at Ho
    icases Ho with ⟨-, Hs, Ht⟩
    simp only [claimOut]
    iframe Ht
    isplitl [HQ]
    · iapply HQ; ipureintro; rfl
    iunfold fileFreeFQ
    iexists R, d, bs, DFrac.discard, J, qc, _
    iframe Hinv Hsh Hp Hcp Hs
    ipureintro
    refine ⟨hs, hbs, ?_, hfit⟩
    simp only [NamesH.log]; exact GMap.lookup_delete _ _

/-- A caller that lets the emptied name go. -/
theorem renStep_drop (src dst : GoString) (γ : VDB) (c1 : Qp) (s1 s2 : Option Qp) (J : Ino) (F Qr : Ino → IProp GF)
    (M : CoPset) :
    renStep (GF := GF) src dst γ s1 s2 J F Qr M ⊢ renStepG src dst γ c1 s1 s2 J F Qr M := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · unfold renStepG
    iintro -; ileft; ipureintro; exact hfs
  · letI := S; letI := ok; letI := has
    unfold renStep renStepG
    simp only [onFs_some hfs]
    iintro (%hn | H)
    · rw [hfs] at hn; cases hn
    iright
    iintro %R %d %bs %bt %is %i0 %h %h' %l2 %qc %hp - - - - H1 H2 HF
    obtain ⟨hs, ht, hbs, hbt, hi, hi', -⟩ := hp
    ihave Hau := H $$ %R %d %bs %bt %is %i0 %h %h' %c1 %l2 [] H1 H2 HF
    · ipureintro; exact ⟨hs, ht, hbs, hbt, hi, hi'⟩
    iapply osAUnc_wand
    iframe Hau
    iintro %o ⟨Ho, HQ⟩ %hso
    obtain ⟨⟨x, s⟩, rfl⟩ := Option.isSome_iff_exists.1 hso
    isimp only [renFileOut, claimOut] at Ho
    icases Ho with ⟨-, -, Ht⟩
    simp only [claimOut]
    iframe Ht
    iapply HQ; ipureintro; rfl

/-- What the update leaves, split off the renamed file. -/
theorem fileAtI_sep (path : GoString) (q : Qp) (i J : Ino) (F : Ino → IProp GF) (P : IProp GF) :
    fileAtI (GF := GF) path q i J (fun i => iprop(F i ∗ P)) ⊢ fileAtI path q i J F ∗ P := by
  unfold fileAtI
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [onFs_none hfs]
    iintro H; iexfalso; iexact H
  · letI := S; letI := ok; letI := has
    simp only [onFs_some hfs]
    iintro ⟨Hn, Hf, HP⟩
    iframe Hn Hf HP

end defs

end backend
end EtcdGrove
end Perennial
