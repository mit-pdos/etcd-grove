/-
**Lent claims** (hNS H7, N2; `notes/n3/h7-specs.md` §N2, "Vocabulary"): a fraction `r` of a claim `(j, N)` held by
a lender (a crash invariant, or the caller itself) and lent to a call at each of its steps, as an `osAUnc` the lender
gives for every step it admits. `osNamesLend` lends the steps of a probe (`touchOk`: only `.touch` written, never a directory), of any outcome;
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

/-- (hNS H7, N2; (g), coordinator-E #84 7534089729; (h), #84 reply to 7534329441) **The fraction `r` of the claim
`(j, N)`, lent by `Ld`**: for every step, of outcomes `A`, whose outcome `o` gives that `Ok` admits it (`Ok h (hn o)`,
checked at the commit: the start of the step's call is the outcome's), the claim back at a history `hn o` and a rest
`β' o`, it gives the fraction at the step, given the generation's `notCrashed` (`osAUnc`), and takes the claim back at
the outcome, its state then at `hn o`; the rest is the caller's. The step's entry and names may depend on its outcome
(a create's inode: `crOutN`), as `walTmp_osAUnc`'s. Owning the fraction is lending it (`osNamesLend_own`). -/
def osNamesLend (j : Ino) (N : NameSet) (r : Qp) (Ok : NamesH → NamesH → Prop)
    (Ld : NamesH → IProp GF) : IProp GF :=
  iprop(□ ∀ (A : Type) (h : NamesH) (β β' : A → IProp GF) (hn : A → NamesH),
    ⌜∀ o, β o ⊢ iprop(⌜Ok h (hn o)⌝ ∗ osNames j N (DFrac.own r) (hn o) ∗ β' o)⌝ -∗ Ld h -∗
    osAUnc (osNames j N (DFrac.own r) h) β (fun o => iprop(Ld (hn o) ∗ β' o)))

/-- (hNS H7, N2-os item 5 rev. 9; (b), coordinator-E #84 7533990164; (h), #84 reply to 7534329441; (i), #84 reply to 7534922225; (j), #84 7541004325) **A probe's step
on `J`**, from the history `h` to `h'`: nothing logged, or one entry `e`, begun after the claim's last entry
(`h.next ≤ e.start`: the WAL invariant's crash argument, `regionCrashed_cut`) and logged after it (`e.start ≤ x`: the
claim's coherence, `claimCoh_log`; (i), #84 reply to 7534922225), writing only `.touch`, the names it does not write
unchanged (`claimCoh_log`'s premise, (j)) and no directory at `.touch` (the WAL invariant forbids one, `tmpEnt (some (.dir _))`;
`IsDirWriteable` writes and removes a file). A lender of steps logging several entries needs its own `Ok`. -/
def touchOk (J : Ino) : NamesH → NamesH → Prop :=
  fun h h' => h' = h ∨ ∃ (x : Nat) (e : LogEntry) (c : Ents), h' = h.log x e c ∧ h.next ≤ e.start ∧ e.start ≤ x ∧
    (∀ b, e.op.Writes J b → b = go!".touch") ∧ (∀ b, ¬ e.op.Writes J b → c !! b = h.cur !! b) ∧
    ∀ J', c !! go!".touch" ≠ some (.dir J')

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
half with its state `LdJ`; and a lender of every directory's other half for the probe (`touchOk`). (snap-lend hTM,
2026-12-09, coordinator-approved; ledger "`osNamesLendMk`'s mkdir step takes `⌜h.cur !! b = none⌝`") The step is lent
only at a history where `b` is absent (`Mkdir.specS`'s premise), so that a lender whose state is pure once `b` is made
(a store moving its token into `LdJ`) is never asked for a second `mkdir`. -/
def osNamesLendMk (j : Ino) (N : NameSet) (r : Qp) (b : GoString) (Ld : NamesH → IProp GF)
    (LdJ : Ino → NamesH → IProp GF) : IProp GF :=
  iprop((□ ∀ h : NamesH, ⌜h.cur !! b = none⌝ -∗ Ld h -∗
      osAUnc (osNames j N (DFrac.own r) h) (fun o => iprop(mkOutN j N b h (DFrac.own r) o ∗ mkNew o))
        (fun o => iprop(Ld (mkNames j b h o) ∗ mkHalf LdJ o))) ∗
    □ ∀ J : Ino, osNamesLend J (.except []) (1 : Qp).half (touchOk J) (LdJ J))

instance osNamesLend_persistent (j : Ino) (N : NameSet) (r : Qp)
    (Ok : NamesH → NamesH → Prop) (Ld : NamesH → IProp GF) :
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

/-- (hNS H7, N2) **A caller lends its own fraction**: the lender's state is the fraction itself. -/
theorem osNamesLend_own (j : Ino) (N : NameSet) (r : Qp) (Ok : NamesH → NamesH → Prop) :
    ⊢ osNamesLend (GF := GF) j N r Ok (fun h' => osNames j N (DFrac.own r) h') := by
  unfold osNamesLend
  iintro !> %A %h %β %β' %hn %hsplit H
  iapply (osAUnc_of _ _ _ True osAuMask (fun _ o => by
    iintro Hb
    icases (hsplit o) $$ Hb with ⟨-, Hn, Hr⟩
    iframe Hn Hr)) $$ %trivial H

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
  · iintro !> %h %_ ⟨H, %hc⟩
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
        ipureintro; exact ⟨hJc.1, hJc.2.1⟩
  · iintro !> %J
    iapply osNamesLend_own

end defs

end EtcdGrove
end Perennial
