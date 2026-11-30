/-
`os.OpenFile`/`os.Open` of a shared directory (`NsSOk.lean`'s `wp_dirSOk`) and `f.Close()` of its fd
(`NsS.lean`'s `wp_dirS`) with their errors' trees known (`osErrKnown`, `Proof/errors/ErrKnown.lean`): the
`*PathError`s of the errno the models return. For `wal.syncDir.specT` (bootstrap restart, 2026-11-30:
`ReadAll`'s error arm, `errIsTerm`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.os.NsSOk
public import Proof.errors.ErrKnown

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions] [go.BasicIntoValInj]

/-- `os.OpenFile.wp_dirSOk` with `osErrKnown err`. -/
theorem os.OpenFile.wp_dirSOkT (p : GoString) (perm : w32) (R : Roots) (j : Ino) (dq : DFrac)
    (qc : Qp) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq j ∗ osCallPerm (callKey R p) qc }}
      (App (App (App (Val (@! os.OpenFile)) (Val #p)) (Val #(W64 0))) (Val #perm))
    {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R p dq j ∗ osCallPerm (callKey R p) qc ∗
        ((∃ fd : w64, ⌜err = interface.nil⌝ ∗ os.ownFile f fd p (DFrac.own 1) ∗
            osDirFdS fd j .idle) ∨
         ⌜err ≠ interface.nil ∧ f = null⌝ ∗ fmtErrorOkOrNil err ∗ osErrKnown err) }} := by
  wp_start_folded as ⟨#Hos, #Hsi, Hp, Hperm⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  wp_apply os.OpenFile.wp_dirErrS p perm R j dq qc $$ [Hos Hsi Hp Hperm] as %f %err ⟨Hp, Hperm, Hr⟩
  · iframe; (repeat' isplitl []) <;> iassumption
  iapply HΦ
  iframe Hp Hperm
  icases Hr with (⟨%fd, %hfd, Hf, -, Hd⟩ | ⟨%e, %he, #Herr⟩)
  · ileft; iexists fd; iframe Hf Hd; ipureintro; exact hfd
  · iright
    ihave %hne := (os.errnoPathErr_ne err e) $$ Herr
    isplitr
    · ipureintro; exact ⟨hne, he.2⟩
    isplitl
    · iapply (os.errnoPathErr_fmtErrorOkOrNil err e he.1) $$ Hsys Herr
    · iapply (osErrKnown_pathErr err e he.1) $$ Herr

/-- `os.Open.wp_dirSOk` with `osErrKnown err`. -/
theorem os.Open.wp_dirSOkT (p : GoString) (R : Roots) (j : Ino) (dq : DFrac) (qc : Qp) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq j ∗ osCallPerm (callKey R p) qc }}
      (App (Val (@! os.Open)) (Val #p))
    {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R p dq j ∗ osCallPerm (callKey R p) qc ∗
        ((∃ fd : w64, ⌜err = interface.nil⌝ ∗ os.ownFile f fd p (DFrac.own 1) ∗
            osDirFdS fd j .idle) ∨
         ⌜err ≠ interface.nil ∧ f = null⌝ ∗ fmtErrorOkOrNil err ∗ osErrKnown err) }} := by
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm⟩
  try wp_auto
  wp_apply os.OpenFile.wp_dirSOkT p (W32 0) R j dq qc $$ [Hinv Hsi Hp Hperm] as %f %err Hr
  · iframe; (repeat' isplitl []) <;> iassumption
  iapply HΦ
  iexact Hr

/-- `os.File.Close.wp_dirS` with `osErrKnown err`. -/
theorem os.File.Close.wp_dirST (f : Loc) (fd : w64) (name : GoString) (j : Ino) (ph : DirPhS) :
    {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name (DFrac.own 1) ∗ osDirFdS fd j ph }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Close")) (Val #()))
    {{ (err : GoInterface), RET #err; EtcdGrove.fmtErrorOkOrNil err ∗ osErrKnown err }} := by
  unfold os.ownFile
  wp_start as ⟨#Hinv, ⟨%inner, #Hf, Hfd, #Hn, #Hnb, #Hap, #Hsys⟩, Hosfd⟩
  ihave #Hf2 := Hf
  iStructNamed Hf2
  ihave %hnn := typedPointsto_not_null _ _ _ $$ Hf
  try wp_auto
  rw [decide_eq_false hnn]
  try wp_auto
  ihave %hfd0 := osDirFdS_nonneg _ _ _ $$ Hosfd
  rw [decide_eq_false (show fd ≠ W64 (-1) by rintro rfl; exact absurd hfd0 (by decide))]
  try wp_auto
  try wp_auto
  wp_stub os.fsFdKind.impl
  wp_apply wp_osFdKindDirS fd j ph CoPset.subseteq_top $$ Hinv Hosfd as Hosfd
  try wp_auto
  wp_stub os.fsDirClose.impl
  wp_apply wp_osDirCloseS fd j ph CoPset.subseteq_top $$ Hinv Hosfd as %e
  by_cases he : e = W64 0
  · rw [decide_eq_true he]
    try wp_auto
    iapply HΦ
    isplitl
    · iapply EtcdGrove.fmtErrorOkOrNil_nil
    · iapply osErrKnown_nil
  · rw [decide_eq_false he]
    try wp_auto
    wp_apply os.wp_wrapErrno_errno _ inner name e $$ Hn
    iintro %err #Hpe
    try wp_auto
    iapply HΦ
    isplitl
    · iapply (os.errnoPathErr_fmtErrorOkOrNil err e he) $$ Hsys Hpe
    · iapply (osErrKnown_pathErr err e he) $$ Hpe

end proof

end EtcdGrove
end Perennial
