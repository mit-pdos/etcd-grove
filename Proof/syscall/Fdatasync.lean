/-
The proof of `Spec/syscall/Fdatasync.lean`: the extension's `Fsync` (`wp_osFsync`, and
`wp_osFsyncB` for the byte-less `specB`, by cases on `FsNoErr`: `wp_osFsyncBNE` when it holds,
errno 0), then `errnoErr`.
-/
module

public import Spec.syscall.Fdatasync
public import GooseLang.Ext.Fs.NoErrSpecsOpen
public import GooseLang.Ext.Fs.ClearCutNE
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
  intro fd dq d m lo xs hcov
  wp_start as ⟨#Hinv, Hfd, Hm, Hbs⟩
  by_cases hne : FsNoErrIno
  · obtain ⟨Sio, hSio, hs1, -, -⟩ := hne
    try wp_auto
    wp_stub syscall.fsFsync.impl
    wp_apply wp_osFsyncNE (Sio := Sio) hSio fd dq d m lo xs hcov CoPset.subseteq_top $$ Hinv Hfd Hm Hbs
      as Hm Hbs Hfd
    try wp_auto
    wp_apply wp_errnoErr
    try wp_auto
    iapply HΦ
    iframe Hfd
    ileft
    iframe
    ipureintro; rfl
  · try wp_auto
    wp_stub syscall.fsFsync.impl
    wp_apply wp_osFsync fd dq d m lo xs hcov CoPset.subseteq_top $$ Hinv Hfd Hm Hbs as %e Hr Hfd
    try wp_auto
    wp_apply wp_errnoErr
    try wp_auto
    iapply HΦ
    iframe Hfd
    icases Hr with (H | ⟨%he, Hm, Hbs⟩)
    · ileft; iexact H
    · iright; iframe Hm Hbs; ipureintro; exact ⟨he.1, he.2, hne⟩

theorem syscall.Fdatasync.wp_proofB : syscall.Fdatasync.specB (GF := GF) (hG := hG) := by
  intro fd dq d m
  wp_start as ⟨#Hinv, Hfd, Hm⟩
  by_cases hne : FsNoErr
  · obtain ⟨Sio, hSio, hs1, hs2, hsp⟩ := hne
    haveI := hs1
    try wp_auto
    wp_stub syscall.fsFsync.impl
    wp_apply wp_osFsyncBNE hSio fd dq d m CoPset.subseteq_top $$ Hinv Hfd Hm as %c Hm Hfd
    try wp_auto
    wp_apply wp_errnoErr
    try wp_auto
    iapply HΦ
    iframe Hfd
    ileft
    isplitr
    · ipureintro; rfl
    iexists c; iexact Hm
  · try wp_auto
    wp_stub syscall.fsFsync.impl
    wp_apply wp_osFsyncB fd dq d m CoPset.subseteq_top $$ Hinv Hfd Hm as %e Hr Hfd
    try wp_auto
    wp_apply wp_errnoErr
    try wp_auto
    iapply HΦ
    iframe Hfd
    icases Hr with (H | ⟨%he, Hm⟩)
    · ileft; iexact H
    · iright; iframe Hm; ipureintro; exact ⟨he.1, he.2, hne⟩

/-- **`syscall.Fdatasync.specDCA`** (R4-A): the proof of `wp_proof`, over the Fs extension's cut-clearing
`Fsync` (`wp_osFsyncDC`, `wp_osFsyncDCNE`), the caller's update opened around the `Fsync` step
(`wp_atomic`), for the file's bytes from `0` (all of them: `xs.length = m.size`). -/
theorem syscall.Fdatasync.wp_proofDCA : syscall.Fdatasync.specDCA (GF := GF) (hG := hG) := by
  intro fd dq d m E P Q hE
  wp_start as ⟨#Hinv, Hfd, Hm, HP, Hacc⟩
  by_cases hne : FsNoErrIno
  · obtain ⟨Sio, hSio, hs1, -, -⟩ := hne
    try wp_auto
    wp_stub syscall.fsFsync.impl
    wp_bind (ExternalOp fsExt.name "Fsync" _)
    iapply (wp_atomic (E2 := E))
    imod Hacc $$ HP with ⟨%xs, %hxl, Hbs, Hcl⟩
    imodintro
    iapply wp_osFsyncDCNE (Sio := Sio) hSio fd dq d m 0 xs [] (fun _ h => nomatch h)
      (fun b hb => .inl ⟨Nat.zero_le _, by omega⟩) hE _ $$ Hinv Hfd Hm Hbs []
    · iapply BigSepL.bigSepL_nil.2; iempintro
    iintro Hm Hbs Hfd -
    ispecialize Hcl $$ %true
    imod Hcl $$ [Hbs] with HQ
    · simp only [↓reduceIte]; iexact Hbs
    imodintro
    try wp_auto
    wp_apply wp_errnoErr
    try wp_auto
    iapply HΦ
    iframe Hfd
    ileft
    iframe
    ipureintro; rfl
  · try wp_auto
    wp_stub syscall.fsFsync.impl
    wp_bind (ExternalOp fsExt.name "Fsync" _)
    iapply (wp_atomic (E2 := E))
    imod Hacc $$ HP with ⟨%xs, %hxl, Hbs, Hcl⟩
    imodintro
    iapply wp_osFsyncDC fd dq d m 0 xs [] (fun _ h => nomatch h)
      (fun b hb => .inl ⟨Nat.zero_le _, by omega⟩) hE _ $$ Hinv Hfd Hm Hbs []
    · iapply BigSepL.bigSepL_nil.2; iempintro
    iintro %e Hr Hfd -
    icases Hr with (⟨%he, Hm, Hbs⟩ | ⟨%he, Hm, Hbs⟩)
    · ispecialize Hcl $$ %true
      imod Hcl $$ [Hbs] with HQ
      · simp only [↓reduceIte]; iexact Hbs
      imodintro
      try wp_auto
      wp_apply wp_errnoErr
      try wp_auto
      iapply HΦ
      iframe Hfd
      ileft
      iframe
      ipureintro; exact he
    · ispecialize Hcl $$ %false
      imod Hcl $$ [Hbs] with HQ
      · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hbs
      imodintro
      try wp_auto
      wp_apply wp_errnoErr
      try wp_auto
      iapply HΦ
      iframe Hfd
      iright
      iframe
      ipureintro; exact ⟨he.1, he.2, hne⟩

end proof

end EtcdGrove
end Perennial
