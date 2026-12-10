/-
`(*os.File).Close` of a shared directory fd with no error (`NoIoErr`, `notes/wal-units/noioerr.md`):
`os.File.Close.wp_dirS` (`NsS.lean`) over a semantics whose steps satisfy the premise **no I/O error on
chosen files** (every inode covered), its `DirClose` returning 0 (`wp_osDirCloseSNE`), so `Close`
returns `nil`. Lean-first.
-/
module

public import Proof.os.NsS
public import GooseLang.Ext.Fs.NoIoErrSpecs
public import GooseLang.Ext.Fs.FsNoErr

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

/-- **`f.Close()` of a shared directory fd, no error** (see the file header). -/
theorem os.File.Close.wp_dirSNE {Sio : IoSet} [FsStepSat (NoIoErr Sio)] (hS : ∀ st i, Sio.ino st i)
    (f : Loc) (fd : w64) (name : GoString) (j : Ino) (ph : DirPhS) :
    {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name (DFrac.own 1) ∗ osDirFdS fd j ph }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Close")) (Val #()))
    {{ RET #GoInterface.nil; emp }} := by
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
  wp_apply wp_osDirCloseSNE hS fd j ph CoPset.subseteq_top $$ Hinv Hosfd
  iapply HΦ
  iempintro

/-- **`Close` of a directory with the failure witness** (#85 A6.1): `wp_dirS`'s post and, on an error, `¬ FsNoErr`
(when the file system does not fail, `wp_dirSNE` returns `nil`). -/
theorem os.File.Close.wp_dirSW (f : Loc) (fd : w64) (name : GoString) (j : Ino) (ph : DirPhS) :
    {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name (DFrac.own 1) ∗ osDirFdS fd j ph }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Close")) (Val #()))
    {{ (err : GoInterface), RET #err; EtcdGrove.fmtErrorOkOrNil err ∗ EtcdGrove.osErrKnown err ∗
        ⌜err ≠ interface.nil → ¬ FsNoErr⌝ }} := by
  by_cases hF : FsNoErr
  · obtain ⟨Sio, hino, h1, -, -⟩ := hF
    iintro %Φ Hpre HΦ
    wp_apply os.File.Close.wp_dirSNE hino f fd name j ph $$ [Hpre]
    · iexact Hpre
    iintro -
    iapply HΦ
    isplitr
    · simp only [EtcdGrove.fmtErrorOkOrNil]; ipureintro; trivial
    isplitr
    · iapply osErrKnown_nil
    · ipureintro; intro hc; exact absurd rfl hc
  · iintro %Φ Hpre HΦ
    wp_apply os.File.Close.wp_dirS f fd name j ph $$ [Hpre] as %e ⟨#Hok, #Hk⟩
    · iexact Hpre
    iapply HΦ
    iframe #
    ipureintro; exact fun _ => hF

end proof

end EtcdGrove
end Perennial

end
