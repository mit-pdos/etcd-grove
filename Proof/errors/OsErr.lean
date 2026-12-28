/-
**The predicates of an error that the OS's errors meet** (`OsErr E`; p2-su-err, 2026-12-24): `E` holds of a nonzero
`Errno`, and of a `*PathError` whose `Err` it holds of. The `os` and `fileutil` specs that return an error are proved once
for any such `E`; at `fmtErrorOk` they are the specs as they were, at `errReadable` (`Proof/errors/ErrReadable.lean`) those
whose error a program can read. Lean-first.
-/
module

public import Spec.errors.ErrPred
public import Proof.os.ErrorOk
public import Proof.os.ErrnoPathErr
public import Proof.errors.ErrKnown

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

/-- **`E` holds of the OS's errors** (see the file header). -/
class OsErr (E : GoInterface → IProp GF) : Prop where
  pers : ∀ e, Persistent (E e)
  /-- what `E` holds of, `fmt` formats -/
  fmt : ∀ e, E e ⊢ fmtErrorOk e
  errno : ∀ e : w64, e ≠ 0 → syscall.errnoOk (GF := GF) ⊢ E (errnoErr e)
  pathErr : ∀ (pe : Loc) (op path : GoString) (err : GoInterface),
    structFieldRef io.fs.PathError go!"Op" pe ↦□ op -∗
    structFieldRef io.fs.PathError go!"Path" pe ↦□ path -∗
    structFieldRef io.fs.PathError go!"Err" pe ↦□ err -∗
    E err -∗ E (interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe)

attribute [instance] OsErr.pers

end defs

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `fmt` formats the OS's errors. -/
instance osErr_fmtErrorOk [syscall.Assumptions] [io.fs.Assumptions] : OsErr (fmtErrorOk (GF := GF) (hG := hG)) where
  pers := inferInstance
  fmt := fun _ => .rfl
  errno := errnoErr_fmtErrorOk
  pathErr := os.pathError_fmtErrorOk

variable (E : GoInterface → IProp GF) [hE : OsErr E]

/-- **Every predicate of the OS's errors holds of `err`** (`OsErr`): what a model that only passes an error of the OS on
keeps of it (`os.peOk`, `os.RemoveAll`'s error pointer). -/
def osErrAll (err : GoInterface) : IProp GF :=
  iprop(□ ∀ E : GoInterface → IProp GF, ⌜OsErr E⌝ -∗ E err)

instance osErrAll_persistent (err : GoInterface) : Persistent (osErrAll (GF := GF) err) := by
  unfold osErrAll; infer_instance

theorem osErrAll_elim (err : GoInterface) : osErrAll (GF := GF) err ⊢ E err := by
  unfold osErrAll
  iintro #H
  iapply H $$ %E %hE

instance osErr_osErrAll [syscall.Assumptions] [io.fs.Assumptions] : OsErr (osErrAll (GF := GF) (hG := hG)) where
  pers := inferInstance
  fmt := fun e => osErrAll_elim (fmtErrorOk (GF := GF) (hG := hG)) e
  errno := fun e he => by
    unfold osErrAll
    iintro #Hsys
    imodintro
    iintro %E' %h'
    iapply (h'.errno e he) $$ Hsys
  pathErr := fun pe op path err => by
    unfold osErrAll
    iintro #Op #Path #Err #H
    imodintro
    iintro %E' %h'
    iapply (h'.pathErr pe op path err) $$ Op Path Err
    iapply H $$ %E' %h'

theorem errnoPathErr_osErr (err : GoInterface) (e : w64) (he : e ≠ 0) :
    syscall.errnoOk (GF := GF) ⊢ os.errnoPathErr (GF := GF) err e -∗ E err := by
  unfold os.errnoPathErr
  iintro #Hsys ⟨%pe, %op, %path, %h, #Op, #Path, #Err⟩
  subst h
  iapply (hE.pathErr pe op path (errnoErr e)) $$ Op Path Err
  iapply (hE.errno e he) $$ Hsys

theorem errnoPathErr_osErrOrNil (err : GoInterface) (e : w64) (he : e ≠ 0) :
    syscall.errnoOk (GF := GF) ⊢ os.errnoPathErr (GF := GF) err e -∗ errOrNil E err := by
  iintro #Hsys #H
  iapply errOrNil_of
  iapply (errnoPathErr_osErr E err e he) $$ Hsys H

/-- An error of a known shape (`nil`, an `Errno`, a `*PathError` of one). -/
theorem osErrKnown_osErrOrNil (err : GoInterface) :
    syscall.errnoOk (GF := GF) ⊢ osErrKnown err -∗ errOrNil E err := by
  unfold osErrKnown
  iintro #Hsys #Hk
  icases Hk with (%h | ⟨%e, %he, (%h | #Hp)⟩)
  · subst h; iapply errOrNil_nil
  · subst h
    iapply errOrNil_of
    iapply (hE.errno e he) $$ Hsys
  · iapply (errnoPathErr_osErrOrNil E err e he) $$ Hsys Hp

variable [package_sem : os.Assumptions]

/-- `os.modelPathError.wp_proofOk` for any `OsErr`. -/
theorem modelPathError_osErr (op path : GoString) (e : w64) (he : e ≠ 0) (Φ : val → IProp GF) :
    syscall.errnoOk (GF := GF) -∗ (∀ pe : Loc, E
        (interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe) -∗
      Φ #(interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe)) -∗
      WP (App (App (App (Val (@! os.modelPathError)) (Val #op)) (Val #path))
        (Val #(errnoErr e))) {{ Φ }} := by
  iintro #Hsys HΦ
  wp_apply os.modelPathError.wp_proofFields
  iintro %pe #Op #Path #Err
  iapply HΦ
  iapply (hE.pathErr pe op path (errnoErr e)) $$ Op Path Err
  iapply (hE.errno e he) $$ Hsys

/-- `os.wp_pathError_ok` for any `OsErr`. -/
theorem wp_pathError_osErr (op path : GoString) (e : w64) (he : e ≠ 0) (Φ : val → IProp GF) :
    syscall.errnoOk (GF := GF) -∗ (∀ pe : Loc, E
        (interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe) -∗
      Φ #(interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe)) -∗
      WP (App (App (App (Val (@! os.modelPathError)) (Val #op)) (Val #path))
        (App (Val (@! os.modelErrno)) (Val #e))) {{ Φ }} := by
  iintro #Hsys HΦ
  wp_apply os.modelErrno.wp_proof
  wp_apply modelPathError_osErr E op path e he $$ Hsys
  iexact HΦ

/-- `os.modelWrapErrno.wp_proofOk` for any `OsErr`. -/
theorem modelWrapErrno_osErr (op : GoString) (inner : Loc) (name : GoString) (e : w64) (he : e ≠ 0)
    (Φ : val → IProp GF) :
    structFieldRef os.file go!"name" inner ↦□ name -∗ syscall.errnoOk (GF := GF) -∗
      (∀ pe : Loc, E (interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe) -∗
        Φ #(interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe)) -∗
      WP (App (App (App (Val (@! os.modelWrapErrno)) (Val #op)) (Val #inner)) (Val #e)) {{ Φ }} := by
  iintro #Hn #Hsys HΦ
  wp_func_call; wp_call
  try wp_auto
  wp_apply os.modelErrno.wp_proof
  try wp_auto
  wp_apply modelPathError_osErr E op name e he $$ Hsys
  iintro %pe #Hok
  try wp_auto
  iapply HΦ $$ Hok

end laws

end EtcdGrove
end Perennial
