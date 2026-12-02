/- Lean-first (no Rocq counterpart).

# Errors whose `errors.Is` tree is known (bootstrap restart, 2026-11-30)

`osErrKnown err`: `err` is `nil`, an `Errno` (`errnoErr e`, `e ≠ 0`: what `Fdatasync` and `fallocate` return), or
a `*PathError` of one (`os.errnoPathErr`: what the part's `os` models return on a failed system call). Each has a
tree at every pointer target (`errTreeTerm`): `errTreeTerm_nil`, `errTreeTerm_errno`, `errTreeTerm_errnoPathErr`,
over `PathErrnoTree.lean`'s walks, so `errors.Is(err, u)` returns (`errIsTerm_of_tree`). What `WAL.ReadAll.spec`'s
error arm needs of its I/O errors (`errIsTerm err`: `openWALFromSnapshot` tests it with `errors.Is(err,
io.ErrUnexpectedEOF)`); the I/O specs on `ReadAll`'s path state their errors with it.
-/
module

public import Proof.errors.PathErrnoTree
public import Proof.errors.ErrTree

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **An error whose tree is known** (persistent): `nil`, a nonzero `Errno`, or a `*PathError` of one. -/
def osErrKnown (err : GoInterface) : IProp GF :=
  iprop(⌜err = interface.nil⌝ ∨ ∃ e : w64, ⌜e ≠ 0⌝ ∗ (⌜err = errnoErr e⌝ ∨ os.errnoPathErr err e))

instance osErrKnown_persistent (err : GoInterface) : Persistent (osErrKnown (GF := GF) err) := by
  unfold osErrKnown; infer_instance

theorem osErrKnown_nil : ⊢ osErrKnown (GF := GF) interface.nil := by
  unfold osErrKnown; ileft; ipureintro; rfl

theorem osErrKnown_errno (e : w64) (he : e ≠ 0) : ⊢ osErrKnown (GF := GF) (errnoErr e) := by
  unfold osErrKnown; iright; iexists e; isplitr
  · ipureintro; exact he
  ileft; ipureintro; rfl

/-- `errnoErr e` for any `e` (`nil` at `0`). -/
theorem osErrKnown_errnoAny (e : w64) : ⊢ osErrKnown (GF := GF) (errnoErr e) := by
  by_cases he : e = 0
  · subst he
    rw [show errnoErr (0 : w64) = interface.nil by unfold errnoErr; simp]
    iapply osErrKnown_nil
  · iapply osErrKnown_errno e he

theorem osErrKnown_pathErr (err : GoInterface) (e : w64) (he : e ≠ 0) :
    os.errnoPathErr (GF := GF) err e ⊢ osErrKnown (GF := GF) err := by
  iintro #H; unfold osErrKnown; iright; iexists e; isplitr
  · ipureintro; exact he
  iright; iexact H

end defs

section tree
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [syscall.Assumptions] [os.Assumptions] [errs_sem : _root_.Perennial.errors.Assumptions]

/-- **`nil`** has a tree at every pointer target (the empty one). -/
theorem errTreeTerm_nil : ⊢ errTreeTerm (GF := GF) interface.nil := by
  unfold errTreeTerm
  iintro !> %u %hu
  iexists (· = interface.nil), (fun _ => False)
  isplitl
  · iintro !> %ii %h
    cases h
  ipureintro
  refine ⟨rfl, ?_⟩
  intro ii tii hii
  cases hii

/-- **A nonzero `Errno`** has a tree at every pointer target (`errno_walkTree`: its `Is` returns, no `Unwrap`). -/
theorem errTreeTerm_errno (e : w64) (he : e ≠ 0) :
    isPkgInit (PROP := IProp GF) pkg_id.syscall ⊢ errTreeTerm (GF := GF) (errnoErr e) := by
  iintro #Hsys
  ihave ⟨%xPe, %xEx, %xNE, %xUn, #Hv⟩ := errnoIsVars_of_init $$ Hsys
  have hen : errnoErr e = interface.mkOk syscall.Errno.ty #e := by
    unfold errnoErr; simp only [he, ↓reduceIte]
  unfold errTreeTerm
  iintro !> %u %hu
  have ht : ErrnoIsTarget u := by
    intro tii h hty
    exact (errnoIsTarget_pointer tii (hu tii h)) tii rfl hty
  iexists (· = errnoErr e), (fun ii => (fun (_ : GoInterfaceOk) (_ : Bool) => True) ii true)
  isplitl
  · iapply (_root_.Perennial.errors.errorIsTree_of_walk (· = errnoErr e) (fun _ _ => True)
      (fun _ cs => cs = []) u)
    iapply (errno_walkTree e he u ht xPe xEx xNE xUn)
    iexact Hv
  ipureintro
  refine ⟨rfl, ?_⟩
  intro ii tii hii htt hty
  rw [hen] at hii
  cases hii
  obtain ⟨T, l, hT, -⟩ := hu tii htt
  exact absurd (hty.trans hT) (errno_ne_ptr T)

/-- **A `*PathError` of a nonzero errno** has a tree at every pointer target (`errors.IsPathErrnoTerm.wp_proof`'s
argument, from the `syscall` initialization). -/
theorem errTreeTerm_errnoPathErr (err : GoInterface) (e : w64) (he : e ≠ 0) :
    isPkgInit (PROP := IProp GF) pkg_id.syscall ⊢ os.errnoPathErr (GF := GF) err e -∗ errTreeTerm (GF := GF) err := by
  iintro #Hsys #Hp
  ihave ⟨%xPe, %xEx, %xNE, %xUn, #Hv⟩ := errnoIsVars_of_init $$ Hsys
  ihave %hex_pe : ⌜∃ pe : Loc, err = interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe⌝ $$ []
  · iunfold os.errnoPathErr at Hp
    icases Hp with ⟨%pe, %_, %_, %h, -⟩
    ipureintro; exact ⟨pe, h⟩
  obtain ⟨pe, hpe⟩ := hex_pe
  unfold errTreeTerm
  iintro !> %u %hu
  have ht : ErrnoIsTarget u := by
    intro tii h hty
    exact (errnoIsTarget_pointer tii (hu tii h)) tii rfl hty
  iexists peS err e, (fun ii => peI err e (fun _ => True) ii true)
  isplitl
  · iapply _root_.Perennial.errors.errorIsTree_of_walk
    iapply (pathErrno_walkTree err e he u ht xPe xEx xNE xUn (fun _ => True) (fun _ _ => trivial))
    iframe #
  ipureintro
  refine ⟨Or.inl rfl, ?_⟩
  subst hpe
  refine peS_treeTyped pe e he u (fun tii h => ?_)
  obtain ⟨T, l, hT, -⟩ := hu tii h
  exact ⟨T, hT⟩

/-- **`osErrKnown` gives a tree.** -/
theorem errTreeTerm_osErrKnown (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.syscall ⊢ osErrKnown (GF := GF) err -∗ errTreeTerm (GF := GF) err := by
  iintro #Hsys #H
  unfold osErrKnown
  icases H with (%h | ⟨%e, %he, (%h | #Hp)⟩)
  · subst h; iapply errTreeTerm_nil
  · subst h; iapply errTreeTerm_errno e he $$ Hsys
  · iapply errTreeTerm_errnoPathErr err e he $$ Hsys Hp

/-- **`osErrKnown` gives `errIsTerm`.** -/
theorem errIsTerm_osErrKnown (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.errors ∗ isPkgInit (PROP := IProp GF) pkg_id.syscall ⊢
      osErrKnown (GF := GF) err -∗ errIsTerm (GF := GF) err := by
  iintro ⟨#He, #Hsys⟩ #H
  ihave #Ht := errTreeTerm_osErrKnown err $$ Hsys H
  iapply (errIsTerm_of_tree err) $$ He Ht

/-- **`nil`** -/
theorem errIsTerm_nil :
    isPkgInit (PROP := IProp GF) pkg_id.errors ⊢ errIsTerm (GF := GF) interface.nil := by
  iintro #He
  ihave #Ht := errTreeTerm_nil (GF := GF)
  iapply (errIsTerm_of_tree _) $$ He Ht

end tree

end EtcdGrove
end Perennial
