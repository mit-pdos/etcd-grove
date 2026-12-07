/-
The proof of `Spec/go_etcd_io/bbolt/fdatasync.lean` (its one spec, #88): `os.File.Fd`, then `wp_bFdatasync`
(`Inv/BFileSync.lean`: `syscall.Fdatasync`'s `spec` on a covering run, its byte-less `specB`, or in crash mode its
`specCrashILAR`), with `errnoErrOk` (`Mmap/Infra`: a failed sync's errno is `fmtErrorOk`); and of its
`specC`, over `wp_bFdatasyncC` (`specCrashILARC`).
-/
module

public import Spec.go_etcd_io.bbolt.fdatasync
public import Spec.os.File__Fd
public import Spec.syscall.Fdatasync
public import Proof.go_etcd_io.bbolt.Mmap.Infra
public import Proof.go_etcd_io.bbolt.Inv.BFileSync

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

theorem fdatasync.wp_proof (hFd : os.File.Fd.spec (GF := GF) (hG := hG))
    (hSyncB : syscall.Fdatasync.specB (GF := GF) (hG := hG))
    (hSync : syscall.Fdatasync.spec (GF := GF) (hG := hG))
    (hSA : syscall.Fdatasync.specCrashILAR (GF := GF) (hG := hG))
    (hErr : errnoErrOk (GF := GF) (hG := hG)) :
    fdatasync.spec (GF := GF) (hG := hG) := by
  intro db f fd p a a' m bs R dqf dq hns hpr
  wp_start as ⟨#Hos, #Hinv, Hf, Hfo, Hfd, Hm, HR⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  wp_auto
  wp_apply hFd f fd p.path dq $$ [Hfo] as Hfo
  · rw [← fileOwn_eq]; iexact Hfo
  try wp_auto
  wp_apply wp_bFdatasync hSyncB hSync hSA fd dq (dbFd p.ino) p a a' m bs R rfl hns hpr
    $$ [Hfd Hm HR] as %e ⟨Hfd, Hr⟩
  · iframe; iframe #
  ihave Hfo : fileOwn f fd p.path dq $$ [Hfo]
  · rw [fileOwn_eq]; iexact Hfo
  icases Hr with (⟨%he, Hr⟩ | ⟨%he, Hm, HR⟩)
  · subst he
    iapply HΦ
    iframe Hf Hfd Hfo
    ileft
    iframe Hr
    ipureintro; simp [errnoErr]
  · iapply HΦ
    iframe Hf Hfd Hfo
    iright
    iframe Hm HR
    isplitr
    · ipureintro
      refine ⟨?_, he.2⟩
      simp only [errnoErr, he.1, ↓reduceIte]; exact fun h => nomatch h
    · iapply hErr e he.1 $$ Hsys

/-- **`fdatasync.specDCA`** (R4-A, `DB.Sync`): `fdatasync.wp_proof`'s plain branch over
`syscall.Fdatasync.specDCA`, the caller's update passed through. -/
theorem fdatasync.wp_proofDCA (hFd : os.File.Fd.spec (GF := GF) (hG := hG))
    (hDCA : syscall.Fdatasync.specDCA (GF := GF) (hG := hG))
    (hErr : errnoErrOk (GF := GF) (hG := hG)) :
    fdatasync.specDCA (GF := GF) (hG := hG) := by
  intro db f fd p m dqf dq E P Q _ hE
  wp_start as ⟨#Hos, Hf, Hfo, Hfd, Hm, HP, Hacc⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  wp_auto
  wp_apply hFd f fd p.path dq $$ [Hfo] as Hfo
  · rw [← fileOwn_eq]; iexact Hfo
  try wp_auto
  wp_apply hDCA fd dq (dbFd p.ino) m E P Q hE $$ [Hfd Hm HP Hacc] as %e ⟨Hfd, Hr⟩
  · iframe; iframe #
  ihave Hfo : fileOwn f fd p.path dq $$ [Hfo]
  · rw [fileOwn_eq]; iexact Hfo
  icases Hr with (⟨%he, HQ, Hm⟩ | ⟨%he, HQ, Hm⟩)
  · subst he
    iapply HΦ
    iframe Hf Hfd Hfo
    ileft
    iframe HQ Hm
    ipureintro; simp [errnoErr]
  · iapply HΦ
    iframe Hf Hfd Hfo
    iright
    iframe HQ Hm
    isplitr
    · ipureintro
      refine ⟨?_, fun h => he.2.2 (FsNoErr.on h)⟩
      simp only [errnoErr, he.1, ↓reduceIte]; exact fun h => nomatch h
    · iapply hErr e he.1 $$ Hsys

/-- `fdatasync.specC`'s proof: `fdatasync.wp_proof`'s crash branch, over `wp_bFdatasyncC`. -/
theorem fdatasync.wp_proofC (hFd : os.File.Fd.spec (GF := GF) (hG := hG))
    (hSA : syscall.Fdatasync.specCrashILARC (GF := GF) (hG := hG))
    (hErr : errnoErrOk (GF := GF) (hG := hG)) :
    fdatasync.specC (GF := GF) (hG := hG) := by
  intro db f fd p a a' m bs R dqf dq xo hcs hns hpr
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hcs
  wp_start as ⟨#Hos, #Hinv, #Hcr, Hf, Hfo, Hfd, Hm, HR⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  wp_auto
  wp_apply hFd f fd p.path dq $$ [Hfo] as Hfo
  · rw [← fileOwn_eq]; iexact Hfo
  try wp_auto
  wp_apply wp_bFdatasyncC hSA fd dq (dbFd p.ino) p a a' m bs R xo c hc rfl hns hpr
    $$ [Hfd Hm HR] as %e ⟨Hfd, Hr⟩
  · iframe; iframe #
  ihave Hfo : fileOwn f fd p.path dq $$ [Hfo]
  · rw [fileOwn_eq]; iexact Hfo
  icases Hr with (⟨%he, Hr⟩ | ⟨%he, Hm, HR⟩)
  · subst he
    iapply HΦ
    iframe Hf Hfd Hfo
    ileft
    iframe Hr
    ipureintro; simp [errnoErr]
  · iapply HΦ
    iframe Hf Hfd Hfo
    iright
    iframe Hm HR
    isplitr
    · ipureintro
      refine ⟨?_, he.2⟩
      simp only [errnoErr, he.1, ↓reduceIte]; exact fun h => nomatch h
    · iapply hErr e he.1 $$ Hsys

end proof

end bbolt
end EtcdGrove
end Perennial
