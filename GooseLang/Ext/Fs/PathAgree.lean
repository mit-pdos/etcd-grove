/-
Paths' spines agree: two fractions of the spine of one path (`osPathS`, under well-formed roots) name the same
directory (`osPathS_agree`, by `osNames_agree` along the spine and `root_split_unique`); and a path's fraction can be
discarded (`osPathS_persist`), its discarded fraction persistent. Beside `osNames_agree`
(`TreeSharedClaims.lean`), in a module of its own so that adding it rebuilds nothing else (restcrash, 2026-12-09:
`snapCrash.snapDir_crashRaw_at` reads the old snapshot directory's path through one fraction of it).
Untrusted.
-/
module

public import GooseLang.Ext.Fs.TreeSharedClaims
public import GooseLang.Ext.Fs.TreeLemmas

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProofMode

section agree
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]

/-- Two fractions of one spine end at the same directory. -/
theorem osSpine_agree : ∀ (cs : List GoString) (j0 : Ino) (dq1 dq2 : DFrac) (j1 j2 : Ino),
    osSpine (L := L) j0 cs dq1 j1 -∗ osSpine (L := L) j0 cs dq2 j2 -∗ ⌜j1 = j2⌝
  | [], j0, dq1, dq2, j1, j2 => by
    rw [osSpine_nil, osSpine_nil]
    iintro %h1 %h2
    ipureintro; rw [← h1, ← h2]
  | c :: cs, j0, dq1, dq2, j1, j2 => by
    rw [osSpine_cons, osSpine_cons]
    iintro ⟨%h, %J, Hn, %hJ, Hs⟩ ⟨%h', %J', Hn', %hJ', Hs'⟩
    icases osNames_agree (L := L) j0 (.only [c]) dq1 dq2 h h' $$ Hn Hn' with %he
    subst he
    rw [hJ] at hJ'
    cases hJ'
    iapply osSpine_agree cs J dq1 dq2 j1 j2 $$ Hs Hs'

/-- **Two fractions of one path's spine name the same directory** (the roots well formed, so the path's split into a
root and components is unique). -/
theorem osPathS_agree (R : Roots) (p : GoString) (dq1 dq2 : DFrac) (j1 j2 : Ino) :
    osPathS (L := L) R p dq1 j1 -∗ osPathS (L := L) R p dq2 j2 -∗ ⌜j1 = j2⌝ := by
  unfold osPathS
  iintro ⟨%r, %j0, %cs, %hp, Hs⟩ ⟨%r', %j0', %cs', %hp', Hs'⟩
  obtain ⟨hRk, hm, hcs, rfl⟩ := hp
  obtain ⟨-, hm', hcs', he⟩ := hp'
  obtain ⟨h1, rfl⟩ := root_split_unique hRk hm hm' hcs hcs' he
  cases h1
  iapply osSpine_agree cs j0 dq1 dq2 j1 j2 $$ Hs Hs'

/-- A spine's fraction discarded. -/
theorem osSpine_persist : ∀ (cs : List GoString) (j0 : Ino) (dq : DFrac) (j : Ino),
    osSpine (L := L) j0 cs dq j ⊢ |==> osSpine (L := L) j0 cs DFrac.discard j
  | [], j0, dq, j => by
    rw [osSpine_nil, osSpine_nil]
    iintro %h; imodintro; ipureintro; exact h
  | c :: cs, j0, dq, j => by
    rw [osSpine_cons, osSpine_cons]
    iintro ⟨%h, %J, Hn, %hJ, Hs⟩
    ihave Hn : iprop(|==> osNames (L := L) j0 (.only [c]) DFrac.discard h) $$ [Hn]
    · rw [osNames_of_ne _ _ (by simp), osNames_of_ne _ _ (by simp)]
      unfold gElem
      letI := (gooseOsGS (L := L)).osAllG
      iapply (ghostMapElem_persist _ _ _ _); iexact Hn
    imod Hn with Hn
    imod osSpine_persist cs J dq j $$ Hs with Hs
    imodintro
    iexists h, J
    iframe Hn Hs
    ipureintro; exact hJ

/-- **A path's fraction discarded** (persistent: `osPathS_discard_persistent`). -/
theorem osPathS_persist (R : Roots) (p : GoString) (dq : DFrac) (j : Ino) :
    osPathS (L := L) R p dq j ⊢ |==> osPathS (L := L) R p DFrac.discard j := by
  unfold osPathS
  iintro ⟨%r, %j0, %cs, %hp, Hs⟩
  imod osSpine_persist cs j0 dq j $$ Hs with Hs
  imodintro
  iexists r, j0, cs
  iframe Hs
  ipureintro; exact hp

theorem osSpine_discard_persistent : ∀ (cs : List GoString) (j0 j : Ino),
    Persistent (osSpine (L := L) j0 cs DFrac.discard j)
  | [], j0, j => by rw [osSpine_nil]; infer_instance
  | c :: cs, j0, j => by
    rw [osSpine_cons]
    haveI := fun J => osSpine_discard_persistent cs J j
    haveI : ∀ h, Persistent (osNames (L := L) j0 (.only [c]) DFrac.discard h) := fun h => by
      rw [osNames_of_ne _ _ (by simp)]
      unfold gElem
      letI := (gooseOsGS (L := L)).osAllG
      infer_instance
    infer_instance

instance osPathS_discard_persistent (R : Roots) (p : GoString) (j : Ino) :
    Persistent (osPathS (L := L) R p DFrac.discard j) := by
  unfold osPathS
  haveI := fun j0 cs => osSpine_discard_persistent (L := L) cs j0 j
  infer_instance

/-- (#92 A4, 2026-12-10) **Two paths' spines under roots of one generation name the same directory**: the roots
agree (`osRoots_agree`), then `osPathS_agree`. What pins a path kept in a timeless body (with its `osRoots`, where
`osSharedInv` cannot be kept) to another holder's. -/
theorem osPathS_agree_roots (R R' : Roots) (p : GoString) (dq1 dq2 : DFrac) (j1 j2 : Ino) :
    osRoots (L := L) R -∗ osRoots (L := L) R' -∗ osPathS (L := L) R p dq1 j1 -∗ osPathS (L := L) R' p dq2 j2 -∗
      ⌜j1 = j2⌝ := by
  iintro Hr Hr' Hp Hp'
  icases osRoots_agree (L := L) R R' $$ Hr Hr' with %h
  subst h
  iapply osPathS_agree R p dq1 dq2 j1 j2 $$ Hp Hp'

end agree

end Fs
end Perennial

end
