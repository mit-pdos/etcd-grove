/-
The proof of `Spec/go_etcd_io/bbolt/fdatasync.lean` (its one spec, #88): `os.File.Fd`, then, outside
crash mode, `wp_bFdatasyncP` (`Inv/BFileSync.lean`: `syscall.Fdatasync.spec` with the caller's update
passed through), in crash mode the caller's ghost update at `⊤` and `wp_bFdatasyncCrash`
(`syscall.Fdatasync.specCrashILAR`), with `errnoErrOk` (`Mmap/Infra`: a failed sync's errno is
`fmtErrorOk`).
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
    (hSync : syscall.Fdatasync.spec (GF := GF) (hG := hG))
    (hSAC : syscall.Fdatasync.specCrashILAR (GF := GF) (hG := hG))
    (hErr : errnoErrOk (GF := GF) (hG := hG)) :
    fdatasync.spec (GF := GF) (hG := hG) := by
  intro db f fd p a a' m bs cv dqf dq E P Q hns hE hcm
  wp_start as ⟨#Hos, #Hinv, Hf, Hfo, Hfd, Hm, HP, Hacc⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  wp_auto
  wp_apply hFd f fd p.path dq $$ [Hfo] as Hfo
  · rw [← fileOwn_eq]; iexact Hfo
  try wp_auto
  cases hc : p.cs with
  | none =>
    wp_apply wp_bFdatasyncP hSync fd dq (dbFd p.ino) p a a' m bs cv E P Q hc rfl hE
      $$ [Hfd Hm HP Hacc] as %e ⟨Hfd, Hr⟩
    · iframe; iframe #
    ihave Hfo : fileOwn f fd p.path dq $$ [Hfo]
    · rw [fileOwn_eq]; iexact Hfo
    icases Hr with (⟨%he, Hr⟩ | ⟨%he, HQ, Hm⟩)
    · subst he
      iapply HΦ
      iframe Hf Hfd Hfo
      ileft
      iframe Hr
      ipureintro; simp [errnoErr]
    · iapply HΦ
      iframe Hf Hfd Hfo
      iright
      iframe HQ Hm
      isplitr
      · ipureintro
        refine ⟨?_, he.2⟩
        simp only [errnoErr, he.1, ↓reduceIte]; exact fun h => nomatch h
      · iapply storageErr_errno e he.1
        iapply hErr e he.1 $$ Hsys
  | some c =>
    obtain ⟨rfl, rfl⟩ := hcm (by rw [hc]; exact fun h => nomatch h)
    imod Hacc $$ HP with ⟨%R, %hRp, HR, Hcl⟩
    wp_apply +noauto wp_bFdatasyncCrash hSAC fd dq (dbFd p.ino) p a a' m bs R c hc rfl hns hRp.2
      $$ [Hfd Hm HR] as %e ⟨Hfd, Hr⟩
    · iframe; iframe #
    icases Hr with (⟨%he, %m', %R', HW, HR, %hm⟩ | ⟨%he, HW, -⟩)
    rotate_left
    · rw [bWShare_some hc]
      icases HW with ⟨-, -, %hfs⟩
      exact absurd hfs he.2
    obtain ⟨-, -, -, hsy⟩ := hm
    obtain ⟨rfl, rfl⟩ := hsy (Or.inl (by rw [hc]; exact fun h => nomatch h))
    imod Hcl $$ %true [HR] with HQ
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, ↓reduceIte]
      iexact HR
    try wp_auto
    ihave Hfo : fileOwn f fd p.path dq $$ [Hfo]
    · rw [fileOwn_eq]; iexact Hfo
    subst he
    iapply HΦ
    iframe Hf Hfd Hfo
    ileft
    iframe HQ
    isplitr
    · ipureintro; simp [errnoErr]
    iexists 0
    simp only [OsMeta.syncedBy]
    iexact HW

end proof

end bbolt
end EtcdGrove
end Perennial
