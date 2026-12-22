/-
`modelWrapErrno(op, inner, e)` of a nonzero errno: an error `fmt` formats (`fmtErrorOk`) whose `errors.Is` tree
is known (`osErrKnown`: a `*PathError` of the errno). For the `os` specs on `WAL.ReadAll`'s path, whose errors
state both (2026-12-02, `readall-errterm`: `ReadAll`'s error arm gives `errIsTerm err`, `notes/specs-only/ledger.md`).
Lean-first.
-/
module

public import Proof.os.ErrnoPathErr
public import Proof.errors.ErrKnown

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace os

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : os.Assumptions]

/-- `modelWrapErrno(op, inner, e)` (`f.wrapErr(op, Errno(e))`) for a nonzero errno `e`: a non-`nil` error,
`fmtErrorOk` and `osErrKnown`. -/
theorem wp_wrapErrno_okK (op : GoString) (inner : Loc) (name : GoString) (e : w64) (he : e ≠ 0)
    (Φ : val → IProp GF) :
    structFieldRef os.file go!"name" inner ↦□ name -∗ syscall.errnoOk (GF := GF) -∗
      (∀ err : GoInterface, ⌜err ≠ interface.nil⌝ -∗ EtcdGrove.fmtErrorOk (GF := GF) err -∗
        EtcdGrove.osErrKnown (GF := GF) err -∗ Φ #err) -∗
      WP (App (App (App (Val (@! os.modelWrapErrno)) (Val #op)) (Val #inner)) (Val #e)) {{ Φ }} := by
  iintro #Hn #Hsys HΦ
  wp_apply modelWrapErrno.wp_proofErrno op inner name e $$ Hn
  iintro %err #Hpe
  ihave %hne := errnoPathErr_ne err e $$ Hpe
  ihave #Hok := fmtErrorOk_of_errnoPathErr err e he $$ Hsys Hpe
  ihave #Hk := EtcdGrove.osErrKnown_pathErr err e he $$ Hpe
  iapply HΦ
  · ipureintro; exact hne
  · iexact Hok
  · iexact Hk

/-- `wp_wrapErrno_okK` with the `*PathError` pointer exposed (`os.File.ReadAt.specRacyLt`'s failure
arm; F2b-2 (d), 2026-12-05). -/
theorem wp_wrapErrno_okKP (op : GoString) (inner : Loc) (name : GoString) (e : w64) (he : e ≠ 0)
    (Φ : val → IProp GF) :
    structFieldRef os.file go!"name" inner ↦□ name -∗ syscall.errnoOk (GF := GF) -∗
      (∀ pe : Loc,
        EtcdGrove.fmtErrorOk (GF := GF) (interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe) -∗
        EtcdGrove.osErrKnown (GF := GF) (interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe) -∗
        Φ #(interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe)) -∗
      WP (App (App (App (Val (@! os.modelWrapErrno)) (Val #op)) (Val #inner)) (Val #e)) {{ Φ }} := by
  iintro #Hn #Hsys HΦ
  wp_apply modelWrapErrno.wp_proofErrno op inner name e $$ Hn
  iintro %err #Hpe
  ihave #Hok := fmtErrorOk_of_errnoPathErr err e he $$ Hsys Hpe
  ihave #Hk := EtcdGrove.osErrKnown_pathErr err e he $$ Hpe
  iunfold errnoPathErr at Hpe
  icases Hpe with ⟨%pe, %op', %path, %heq, -⟩
  subst heq
  iapply HΦ $$ Hok Hk

end wps

end os

end Perennial
