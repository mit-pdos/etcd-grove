/-
`err` is a `*PathError` of the errno `e` (`os.errnoPathErr`): what `os`'s models return on a failed
system call (`model.pathError`, `model.wrapErrno`), with the lemmas producing it and formatting it.
Moved out of `NsChildS.lean` (2026-11-14) so that `NsS.lean`'s directory specs state their errors.
Lean-first.
-/
module

public import Proof.os.ErrorOk

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

namespace os

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `err` is a `*PathError` whose `Err` is the errno `e` (`errnoErr e`), its fields persistent: what
`os`'s models return on a failed system call (`model.pathError`, `model.wrapErrno`). -/
def errnoPathErr (err : GoInterface) (e : w64) : IProp GF :=
  iprop(∃ (pe : Loc) (op path : GoString),
    ⌜err = interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe⌝ ∗
    structFieldRef io.fs.PathError go!"Op" pe ↦□ op ∗
    structFieldRef io.fs.PathError go!"Path" pe ↦□ path ∗
    structFieldRef io.fs.PathError go!"Err" pe ↦□ errnoErr e)

instance errnoPathErr_persistent (err : GoInterface) (e : w64) :
    Persistent (errnoPathErr (GF := GF) err e) := by
  unfold errnoPathErr; infer_instance

theorem errnoPathErr_ne (err : GoInterface) (e : w64) :
    errnoPathErr (GF := GF) err e ⊢ ⌜err ≠ interface.nil⌝ := by
  unfold errnoPathErr
  iintro ⟨%pe, %op, %path, %h, -⟩
  ipureintro; subst h; intro h; cases h

end defs

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : os.Assumptions]

/-- A `*PathError` of a nonzero errno is one `fmt` formats. -/
theorem errnoPathErr_fmtErrorOk (err : GoInterface) (e : w64) (he : e ≠ 0) :
    syscall.errnoOk (GF := GF) ⊢
      errnoPathErr (GF := GF) err e -∗ EtcdGrove.fmtErrorOk (GF := GF) err := by
  unfold errnoPathErr
  iintro #Hsys ⟨%pe, %op, %path, %h, #Op, #Path, #Err⟩
  subst h
  iapply (pathError_fmtErrorOk pe op path (errnoErr e)) $$ Op Path Err
  iapply (errnoErr_fmtErrorOk e he) $$ Hsys

theorem errnoPathErr_fmtErrorOkOrNil (err : GoInterface) (e : w64) (he : e ≠ 0) :
    syscall.errnoOk (GF := GF) ⊢
      errnoPathErr (GF := GF) err e -∗ EtcdGrove.fmtErrorOkOrNil (GF := GF) err := by
  iintro #Hsys #H
  iapply (EtcdGrove.fmtErrorOkOrNil_of _)
  iapply (errnoPathErr_fmtErrorOk err e he) $$ Hsys H

/-- `modelPathError(op, path, err)`: a fresh `*PathError` with persistent fields `op`, `path`, `err`. -/
theorem modelPathError.wp_proofFields (op path : GoString) (err : GoInterface) (Φ : val → IProp GF) :
    (∀ pe : Loc, structFieldRef io.fs.PathError go!"Op" pe ↦□ op -∗
      structFieldRef io.fs.PathError go!"Path" pe ↦□ path -∗
      structFieldRef io.fs.PathError go!"Err" pe ↦□ err -∗
      Φ #(interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe)) ⊢
      WP (App (App (App (Val (@! os.modelPathError)) (Val #op)) (Val #path))
        (Val #err)) {{ Φ }} := by
  iintro HΦ
  wp_func_call; wp_call
  iapply wp_fupd
  try wp_auto
  wp_alloc pe as Hpe
  iStructNamed Hpe
  ipersist Op
  ipersist Path
  ipersist Err
  try wp_auto
  imodintro
  iapply HΦ $$ Op Path Err

/-- `modelPathError(op, path, errnoErr e)`: `errnoPathErr`. -/
theorem wp_pathError_errnoV (op path : GoString) (e : w64) (Φ : val → IProp GF) :
    (∀ err : GoInterface, errnoPathErr (GF := GF) err e -∗ Φ #err) ⊢
      WP (App (App (App (Val (@! os.modelPathError)) (Val #op)) (Val #path))
        (Val #(errnoErr e))) {{ Φ }} := by
  iintro HΦ
  wp_apply modelPathError.wp_proofFields
  iintro %pe #Op #Path #Err
  iapply HΦ
  unfold errnoPathErr
  iexists pe, op, path
  isplitr
  · ipureintro; rfl
  iframe Op Path Err

/-- `modelPathError(op, path, modelErrno(e))` (`&PathError{op, path, Errno(e)}`): `errnoPathErr`. -/
theorem wp_pathError_errno (op path : GoString) (e : w64) (Φ : val → IProp GF) :
    (∀ err : GoInterface, errnoPathErr (GF := GF) err e -∗ Φ #err) ⊢
      WP (App (App (App (Val (@! os.modelPathError)) (Val #op)) (Val #path))
        (App (Val (@! os.modelErrno)) (Val #e))) {{ Φ }} := by
  iintro HΦ
  wp_apply modelErrno.wp_proof
  wp_apply wp_pathError_errnoV op path e
  iexact HΦ

/-- `modelWrapErrno(op, inner, e)` (`f.wrapErr(op, Errno(e))`): `errnoPathErr`. -/
theorem modelWrapErrno.wp_proofErrno (op : GoString) (inner : Loc) (name : GoString) (e : w64)
    (Φ : val → IProp GF) :
    structFieldRef os.file go!"name" inner ↦□ name -∗
      (∀ err : GoInterface, errnoPathErr (GF := GF) err e -∗ Φ #err) -∗
      WP (App (App (App (Val (@! os.modelWrapErrno)) (Val #op)) (Val #inner)) (Val #e)) {{ Φ }} := by
  iintro #Hn HΦ
  wp_func_call; wp_call
  try wp_auto
  wp_apply modelErrno.wp_proof
  try wp_auto
  wp_apply wp_pathError_errnoV op name e
  iintro %err #Herr
  try wp_auto
  iapply HΦ $$ Herr

/-- **A `*PathError` of a nonzero errno is one `fmt` formats** (2026-12-02, `readall-errterm`): what
`modelPathError.wp_proofOk` gives, from `errnoPathErr`'s fields, so that a proof can wrap with
`modelWrapErrno.wp_proofErrno` and keep both facts. -/
theorem fmtErrorOk_of_errnoPathErr (err : GoInterface) (e : w64) (he : e ≠ 0) :
    syscall.errnoOk (GF := GF) ⊢ errnoPathErr (GF := GF) err e -∗ EtcdGrove.fmtErrorOk (GF := GF) err := by
  unfold errnoPathErr
  iintro #Hsys #H
  icases H with ⟨%pe, %op, %path, %heq, #Op, #Path, #Err⟩
  subst heq
  iapply (pathError_fmtErrorOk pe op path (errnoErr e)) $$ Op Path Err
  iapply (errnoErr_fmtErrorOk e he) $$ Hsys

end wps

end os

end Perennial

end
