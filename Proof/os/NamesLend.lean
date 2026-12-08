/-
**Lent claims** (hNS H7, N2; `notes/n3/h7-specs.md` §N2, "Vocabulary"): a fraction `r` of a claim `(j, N)` held by
a lender (a crash invariant, or the caller itself) and lent to a call at each of its steps, as an `osAUnc` the lender
gives for every step it admits. `osNamesLend` lends the steps of a probe (`touchOk`: only `.touch` written);
`osNamesLendMk` lends a `mkdir` of `b` and then the probe in the new directory, whose claim's halves the lender and
the caller share (`mkHalf`). A caller that owns the whole claim lends the other fraction to itself
(`osNamesLend_own`, `osNamesLendMk_own`). Defs tier. Lean-first.
-/
module

public import Spec.os.Mkdir

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- The claim `(j, N)`'s history after an entry's outcome (`claimOut`'s). -/
def namesOut (h : NamesH) (ent : Nat → LogEntry) (c : Ents) : Option (Nat × Nat) → NamesH
  | none => h
  | some (x, s) => h.log x (ent s) c

/-- (hNS H7, N2) **The fraction `r` of the claim `(j, N)`, lent by `Ld`**: for every step whose entry `ent` (names `c`)
`Ok` admits, it gives the fraction at the step, given the generation's `notCrashed` (`osAUnc`), and takes the claim
back at the outcome, its state then at the new history. Owning the fraction is lending it (`osNamesLend_own`). -/
def osNamesLend (j : Ino) (N : NameSet) (r : Qp) (Ok : NamesH → (Nat → LogEntry) → Ents → Prop)
    (Ld : NamesH → IProp GF) : IProp GF :=
  iprop(□ ∀ (h : NamesH) (ent : Nat → LogEntry) (c : Ents), ⌜Ok h ent c⌝ -∗ Ld h -∗
    osAUnc (osNames j N (DFrac.own r) h) (claimOut j N (DFrac.own r) h ent c)
      (fun o => Ld (namesOut h ent c o)))

/-- The probe's steps on `J`: they write only `.touch`. -/
def touchOk (J : Ino) : NamesH → (Nat → LogEntry) → Ents → Prop :=
  fun h ent c => (∀ s b, (ent s).op.Writes J b → b = go!".touch") ∧ ∀ b, b ≠ go!".touch" → c !! b = h.cur !! b

/-- The claim `(j, N)`'s history after a `mkdir` of `J` at `b` (`mkOutN`'s). -/
def mkNames (j : Ino) (b : GoString) (h : NamesH) : Option (Nat × Nat × Ino) → NamesH
  | none => h
  | some (x, s, J) => h.log x (mkEnt j b J s) (<[b := .dir J]> h.cur)

/-- Code's half of a new directory's claim, with the lender's state. -/
def mkHalf (LdJ : Ino → NamesH → IProp GF) : Option (Nat × Nat × Ino) → IProp GF
  | none => iprop(emp)
  | some (x, _, J) => iprop(∃ hJ : NamesH, osNames J (.except []) (DFrac.own (1 : Qp).half) hJ ∗ LdJ J hJ ∗
      ⌜hJ.cur = ∅ ∧ hJ.next = x + 1⌝)

/-- (hNS H7, N2) **The `mkdir` of `b` in `j`, lent**: the fraction `r` of `(j, N)` given at the step and taken back at
the outcome, with the new directory's whole claim (`mkNew`); the lender keeps half of it and gives code the other
half with its state `LdJ`; and a lender of every directory's other half for the probe (`touchOk`). -/
def osNamesLendMk (j : Ino) (N : NameSet) (r : Qp) (b : GoString) (Ld : NamesH → IProp GF)
    (LdJ : Ino → NamesH → IProp GF) : IProp GF :=
  iprop((□ ∀ h : NamesH, Ld h -∗
      osAUnc (osNames j N (DFrac.own r) h) (fun o => iprop(mkOutN j N b h (DFrac.own r) o ∗ mkNew o))
        (fun o => iprop(Ld (mkNames j b h o) ∗ mkHalf LdJ o))) ∗
    □ ∀ J : Ino, osNamesLend J (.except []) (1 : Qp).half (touchOk J) (LdJ J))

instance osNamesLend_persistent (j : Ino) (N : NameSet) (r : Qp)
    (Ok : NamesH → (Nat → LogEntry) → Ents → Prop) (Ld : NamesH → IProp GF) :
    Persistent (osNamesLend j N r Ok Ld) := by
  unfold osNamesLend; infer_instance

instance osNamesLendMk_persistent (j : Ino) (N : NameSet) (r : Qp) (b : GoString) (Ld : NamesH → IProp GF)
    (LdJ : Ino → NamesH → IProp GF) : Persistent (osNamesLendMk j N r b Ld LdJ) := by
  unfold osNamesLendMk; infer_instance

/-- An update its caller can always make: it holds `α`, and every outcome gives `Q` (given `φ`). -/
theorem osAUnc_of {A : Type} (α : IProp GF) (β Q : A → IProp GF) (φ : Prop) (M : CoPset)
    (hβ : φ → ∀ o, β o ⊢ Q o) : ⊢ ⌜φ⌝ -∗ α -∗ osAUnc α β Q M := by
  iintro %hφ Hα
  iapply osAUnc_coiter α β Q α M $$ [] Hα
  iintro !> Hα
  unfold osAUncPre
  iintro Hnc
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hclose
  iframe Hα Hnc
  isplit
  · iintro Hα
    imod Hclose
    imodintro
    iexact Hα
  · iintro %o Hβ
    imod Hclose
    imodintro
    iapply (hβ hφ o) $$ Hβ

/-- A lent claim's outcome is the claim at the new history. -/
theorem claimOut_namesOut (j : Ino) (N : NameSet) (dq : DFrac) (h : NamesH) (ent : Nat → LogEntry) (c : Ents)
    (o : Option (Nat × Nat)) :
    claimOut (GF := GF) j N dq h ent c o ⊢ osNames j N dq (namesOut h ent c o) := by
  rcases o with _ | ⟨x, s⟩ <;> exact .rfl

/-- (hNS H7, N2) **A caller lends its own fraction**: the lender's state is the fraction itself. -/
theorem osNamesLend_own (j : Ino) (N : NameSet) (r : Qp) (Ok : NamesH → (Nat → LogEntry) → Ents → Prop) :
    ⊢ osNamesLend (GF := GF) j N r Ok (fun h' => osNames j N (DFrac.own r) h') := by
  unfold osNamesLend
  iintro !> %h %ent %c %- H
  iapply (osAUnc_of _ _ _ True osAuMask (fun _ o => claimOut_namesOut j N _ h ent c o)) $$ %trivial H

/-- The names of a claim stay its names when one of them is set. -/
theorem restrictN_insert_self {N : NameSet} {c : Ents} {b : GoString} (v : Node) (hc : restrictN N c = c)
    (hb : N.Mem b) : restrictN N (<[b := v]> c) = <[b := v]> c := by
  apply GMap.ext; intro a
  show restrictN N (<[b := v]> c) !! a = (<[b := v]> c) !! a
  by_cases ha : N.Mem a
  · rw [restrictN_lookup _ _ _ ha]
  · rw [restrictN_lookup_not _ _ _ ha]
    have hab : b ≠ a := fun h => ha (h ▸ hb)
    rw [GMap.lookup_insert_ne _ _ hab, ← hc, restrictN_lookup_not _ _ _ ha]

/-- (hNS H7, N2) **A caller lends its own fraction to a `mkdir`** of a name `b` of `N`: the lender's state is the
fraction itself, with its names `N`'s only (`osNames_restrictCur` gives it); the new directory's halves are the lender's
and code's. -/
theorem osNamesLendMk_own (j : Ino) (N : NameSet) (r : Qp) (b : GoString) (hb : N.Mem b) :
    ⊢ osNamesLendMk (GF := GF) j N r b
        (fun h' => iprop(osNames j N (DFrac.own r) h' ∗ ⌜restrictN N h'.cur = h'.cur⌝))
        (fun J hJ => osNames J (.except []) (DFrac.own (1 : Qp).half) hJ) := by
  unfold osNamesLendMk
  isplitl []
  · iintro !> %h ⟨H, %hc⟩
    iapply osAUnc_coiter _ _ _ (osNames (GF := GF) j N (DFrac.own r) h) osAuMask $$ [] H
    iintro !> H
    unfold osAUncPre
    iintro Hnc
    iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
    iintro Hclose
    iframe H Hnc
    isplit
    · iintro H
      imod Hclose
      imodintro
      iexact H
    · iintro %o ⟨Ho, Hn⟩
      imod Hclose
      imodintro
      rcases o with _ | ⟨x, s, J⟩
      · dsimp only [mkOutN, mkNew, mkNames, mkHalf]
        iframe Ho
        ipureintro; exact hc
      · dsimp only [mkOutN, mkNew, mkNames, mkHalf]
        icases Ho with ⟨-, Ho⟩
        icases Hn with ⟨%hJ, HJ, %hJc⟩
        have hi := restrictN_insert_self (.dir J) hc hb
        rw [hi]
        isplitl [Ho]
        · iframe Ho
          ipureintro; exact hi
        iexists hJ
        icases (osNames_join J (.except []) _ _ hJ (Qp.half_add_half 1)).2 $$ HJ with ⟨H1, H2⟩
        iframe H1 H2
        ipureintro; exact hJc
  · iintro !> %J
    iapply osNamesLend_own

end defs

end EtcdGrove
end Perennial
