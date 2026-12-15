/-
**A `sync.Mutex` whose ghost names are chosen before it is initialized** (2026-12-15, the
`sync.Mutex` port). Perennial's `sync.init_Mutex` allocates the mutex's names (`LockNames`) itself:
`… ={E}=∗ ∃ γ, isMutex γ m R`. An object whose invariants are allocated before its mutex (bbolt's
`rwlock`, whose resource `rwR` names the database's names; the backend's batch lock, whose resource
`batchFree` names the backend's) cannot then record the mutex's names in its names record, which
`ownMutex γ m` needs where the lock is held across proofs. So: allocate the names first
(`mutexFresh_alloc`, the four ghost cells `init_lock` allocates), record them, and initialize the
mutex at them later (`init_Mutex_at`). Proved by the argument of Perennial's
`internal.sync.init_lock`, over its definitions; with `isMutex_convert_at` (the same lock with an
equivalent resource). A stand-in for a Perennial addition (`notes/perennial-changes.md`).
-/
module

public import Perennial.Proof.sync.Base

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace sync

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode
open internal.sync

/-- Mutex names have a default (for the `Inhabited` of names records that hold them, bbolt's `BNs` and
the backend's `BNames`; Perennial's `LockNames` derives none). -/
instance lockNames_inhabited : Inhabited internal.sync.LockNames := ⟨⟨default, default, default, default⟩⟩

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : sync.Assumptions]

omit package_sem in
/-- The ghost cells of fresh mutex names `γ`, as `init_lock` allocates them. -/
def mutexFresh (γ : LockNames) : IProp GF :=
  iprop(tok γ.lk ∗ tok γ.wk ∗ ghostVar γ.tr 1 false ∗ ghostVar γ.sema 1 (W32 0))

omit package_sem in
theorem mutexFresh_alloc : ⊢ |==> ∃ γ : LockNames, mutexFresh (GF := GF) γ := by
  imod ghostVar_alloc (GF := GF) () with ⟨%γlk, Hlk⟩
  imod ghostVar_alloc (GF := GF) () with ⟨%γwk, Hwk⟩
  imod ghostVar_alloc (GF := GF) false with ⟨%γtr, Htr⟩
  imod ghostVar_alloc (GF := GF) (W32 0) with ⟨%γs, Hc⟩
  imodintro
  iexists ⟨γlk, γwk, γtr, γs⟩
  unfold mutexFresh tok
  iframe

/-- **A zero `Mutex` becomes a lock at the names `γ` allocated before** (`init_Mutex`, with the
names given). -/
theorem init_Mutex_at (γ : LockNames) (R : IProp GF) (E : CoPset) (m : Loc) :
    ⊢ typedPointsto (GF := GF) m (zero_val sync.Mutex) (DFrac.own 1) -∗ mutexFresh γ -∗ ▷ R ={E}=∗
      isMutex γ m R := by
  iintro Hm Hf HR
  unfold mutexFresh
  icases Hf with ⟨Hlk, Hwk, Htr, Hc⟩
  iStructNamed Hm
  simp only [isMutex_unseal, isMutexDef]
  iStructNamed mu
  rw [show (zero_val sync.Mutex).mu'.state' = W32 0 from rfl,
    show (zero_val sync.Mutex).mu'.sema' = W32 0 from rfl]
  icases (ghostVar_split_half (GF := GF) γ.tr 1 false).1 $$ Htr with ⟨Htr1, Htr2⟩
  icases (ghostVar_split_half (GF := GF) γ.sema 1 (W32 0)).1 $$ Hc with ⟨Hc1, Hc2⟩
  imod inv_alloc semaN E (semaInv (structFieldRef internal.sync.Mutex go!"sema"
    (structFieldRef sync.Mutex go!"mu" m)) γ.sema) $$ [sema Hc1] with #Hsinv
  · inext; iexists (W32 0); iframe
  imod inv_alloc muN E (lockInv γ (structFieldRef internal.sync.Mutex go!"state"
    (structFieldRef sync.Mutex go!"mu" m)) R) $$ [state Hc2 Htr1 Htr2 Hlk Hwk HR] with #Hinv
  · inext
    iexists (W32 0), (W32 0), false
    have hW : bW (W32 0) = false := by decide
    have hL : bL (W32 0) = false := by decide
    have hS : bS (W32 0) = false := by decide
    have h01 : ¬ ((W32 0 : w32) = W32 1) := by decide
    unfold lockGhost
    simp only [hW, hL, hS, h01, Bool.false_eq_true, ↓reduceIte, _root_.false_and]
    isplitl [state]
    · iexact state
    isplitl [Hc2]
    · iexact Hc2
    isplitl [Htr1]
    · iexact Htr1
    isplitr
    · ipureintro; exact lockWf_zero
    isplitl [Hwk]
    · iexact Hwk
    isplitr
    · itrivial
    unfold tok named
    iframe
  imodintro
  rw [isLock_unseal]; unfold isLockDef
  iframe # ∗

/-- `lockGhost` with resources `P` and `Q` interchangeable. -/
theorem lockGhost_convert (γ : LockNames) (P Q : IProp GF) (v c : w32) (tr : Bool) :
    ⊢ □ (P -∗ Q) -∗ lockGhost γ P v c tr -∗ lockGhost γ Q v c tr := by
  iintro #Hpq H
  unfold lockGhost named
  icases H with ⟨Htr, %Hwf, Hwk, Hslot, Hlk⟩
  iframe Htr Hwk Hslot
  isplitr
  · ipureintro; exact Hwf
  cases tr
  · simp only [Bool.false_eq_true, ↓reduceIte] at *
    icases Hlk with ⟨Htr2, Hlk⟩
    iframe Htr2
    cases bL v
    · simp only [Bool.false_eq_true, ↓reduceIte] at *
      icases Hlk with ⟨Htok, HP⟩
      iframe Htok
      iapply Hpq $$ HP
    · simp only [↓reduceIte] at *
      itrivial
  · simp only [↓reduceIte] at *
    iexact Hlk

/-- **The same lock, with an equivalent resource** (at the same names). -/
theorem isMutex_convert_at (γ : LockNames) (m : Loc) (P Q : IProp GF) :
    ⊢ isMutex γ m P -∗ □ (P -∗ Q) -∗ □ (Q -∗ P) -∗ isMutex γ m Q := by
  simp only [isMutex_unseal, isMutexDef, isLock_unseal, isLockDef, named]
  iintro ⟨#Hs, #H⟩ #Hp #Hq
  iframe Hs
  iapply inv_iff $$ H
  inext; imodintro
  unfold lockInv named
  isplit
  · iintro ⟨%v, %c, %tr, Hv, Hc, Hg⟩
    iexists v, c, tr; iframe Hv Hc
    iapply lockGhost_convert γ P Q v c tr $$ Hp Hg
  · iintro ⟨%v, %c, %tr, Hv, Hc, Hg⟩
    iexists v, c, tr; iframe Hv Hc
    iapply lockGhost_convert γ Q P v c tr $$ Hq Hg

/-- `isMutex_convert_at` for a lock whose names are not recorded. -/
theorem isMutex_convert (m : Loc) (P Q : IProp GF) :
    ⊢ (∃ γ, isMutex γ m P) -∗ □ (P -∗ Q) -∗ □ (Q -∗ P) -∗ (∃ γ, isMutex γ m Q) := by
  iintro ⟨%γ, #H⟩ #Hp #Hq
  iexists γ
  iapply isMutex_convert_at γ m P Q $$ H Hp Hq

end

end sync
end Perennial
