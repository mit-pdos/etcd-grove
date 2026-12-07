/-
The proof of `Spec/syscall/Fdatasync.lean` (its one spec, #88, track i88b): the extension's `Fsync`
wrapped by `wp_fsyncCommitW` (the create entry committed at result 0), the caller's update opened
around the `Fsync` step (`wp_atomic`), then `wp_osFsyncCov` (or, when `FsNoErrIno` holds,
`wp_osFsyncCovNE`: errno 0), then `errnoErr`.
-/
module

public import Spec.syscall.Fdatasync
public import GooseLang.Ext.Fs.NoErrSpecsOpen
public import GooseLang.Ext.Fs.ClearCutNE
public import GooseLang.Ext.Fs.SyncCov
public import GooseLang.Ext.Fs.FsyncCommit
public import Proof.os.CrashFile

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
variable [syscall.Assumptions]

theorem syscall.Fdatasync.wp_proof : syscall.Fdatasync.spec (GF := GF) (hG := hG) := by
  intro fd dq d m cv xo E P Q hE
  wp_start as ⟨#Hinv, Hfd, Hm, #Hcr, HP, Hacc⟩
  try wp_auto
  wp_stub syscall.fsFsync.impl
  wp_bind (ExternalOp fsExt.name "Fsync" _)
  iapply wp_fsyncCommitW fd dq d xo _ CoPset.subseteq_top $$ Hcr Hfd
  iintro Hfd
  iapply (wp_atomic (E2 := E))
  imod Hacc $$ HP with ⟨%lo, %xs, %hcv, Hbs, Hcl⟩
  imodintro
  by_cases hne : FsNoErrIno
  · obtain ⟨Sio, hSio, hs1, -, -⟩ := hne
    iapply wp_osFsyncCovNE (Sio := Sio) hSio fd dq d m cv lo xs hcv hE _ $$ Hinv Hfd Hm Hbs
    iintro %c Hm Hbs Hfd
    ispecialize Hcl $$ %true
    imod Hcl $$ [Hbs] with HQ
    · simp only [↓reduceIte]; iexact Hbs
    imodintro
    iintro HC
    ispecialize HC $$ %rfl
    try wp_auto
    wp_apply wp_errnoErr
    try wp_auto
    iapply HΦ
    iframe Hfd
    ileft
    iframe HQ HC
    isplitr
    · ipureintro; rfl
    iexists c; iexact Hm
  · iapply wp_osFsyncCov fd dq d m cv lo xs hcv hE _ $$ Hinv Hfd Hm Hbs
    iintro %e Hr Hfd
    icases Hr with (⟨%he, ⟨%c, Hm⟩, Hbs⟩ | ⟨%he, Hm, Hbs⟩)
    · ispecialize Hcl $$ %true
      imod Hcl $$ [Hbs] with HQ
      · simp only [↓reduceIte]; iexact Hbs
      imodintro
      iintro HC
      ispecialize HC $$ %(by rw [he])
      try wp_auto
      wp_apply wp_errnoErr
      try wp_auto
      iapply HΦ
      iframe Hfd
      ileft
      iframe HQ HC
      isplitr
      · ipureintro; exact he
      iexists c; iexact Hm
    · ispecialize Hcl $$ %false
      imod Hcl $$ [Hbs] with HQ
      · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hbs
      imodintro
      iintro -
      try wp_auto
      wp_apply wp_errnoErr
      try wp_auto
      iapply HΦ
      iframe Hfd
      iright
      iframe HQ Hm
      ipureintro; exact ⟨he.1, he.2, hne⟩

end proof

end EtcdGrove
end Perennial
