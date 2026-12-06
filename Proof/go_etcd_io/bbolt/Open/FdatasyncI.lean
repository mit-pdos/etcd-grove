/-
The proofs of `Spec/go_etcd_io/bbolt/fdatasyncI.lean`: `fdatasync(db)` during `DB.init` in crash mode (B7, `notes/bbolt-durability-core.md`): internal specs of
`Open`'s (its crash-mode `DB.init`, `DB__initC.lean`), over the writer's share while `init` runs
(`bFileI`, `Inv/BFileInit.lean`); each succeeds (crash mode records `FsNoErr`).

* `fdatasync.specI`: `init`'s first sync, the file four pages; the phase stays `init`.
* `fdatasync.specID`: `init`'s second sync, the file `initImg`'s bytes: the crash invariant's value
  idle at `initC` afterwards, bbolt's shares the idle ones (`bMeta`, `bBytes`).
-/
module

public import Spec.go_etcd_io.bbolt.fdatasync
public import Spec.syscall.Fdatasync
public import Spec.os.File__Fd
public import Spec.go_etcd_io.bbolt.fdatasyncI

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

theorem fdatasync.wp_proofI (hFd : os.File.Fd.spec (GF := GF) (hG := hG))
    (hSC : syscall.Fdatasync.specCrashILR (GF := GF) (hG := hG)) :
    fdatasync.specI (GF := GF) (hG := hG) := by
  intro db f fd p c m bs dqf dq hc hns hsz hpg
  wp_start as ⟨#Hos, #Hinv, Hf, Hfo, Hfd, Hm⟩
  wp_auto
  wp_apply hFd f fd p.path dq $$ [Hfo] as Hfo
  · rw [← fileOwn_eq]; iexact Hfo
  try wp_auto
  wp_apply wp_bFdatasyncI hSC fd dq (dbFd p.ino) p c hc m bs rfl hns hsz hpg
    $$ [Hfd Hm] as %e ⟨Hfd, %he, Hr⟩
  · iframe; iframe #
  subst he
  ihave Hfo : fileOwn f fd p.path dq $$ [Hfo]
  · rw [fileOwn_eq]; iexact Hfo
  iapply HΦ
  iframe Hf Hfd Hfo Hr
  ipureintro; simp [errnoErr]

theorem fdatasync.wp_proofID (hFd : os.File.Fd.spec (GF := GF) (hG := hG))
    (hSA : syscall.Fdatasync.specCrashILAR (GF := GF) (hG := hG)) :
    fdatasync.specID (GF := GF) (hG := hG) := by
  intro db f fd p c m bs dqf dq hc hns hsz himg
  wp_start as ⟨#Hos, #Hinv, Hf, Hfo, Hfd, Hm⟩
  wp_auto
  wp_apply hFd f fd p.path dq $$ [Hfo] as Hfo
  · rw [← fileOwn_eq]; iexact Hfo
  try wp_auto
  wp_apply wp_bFdatasyncID hSA fd dq (dbFd p.ino) p c hc m bs rfl hns hsz himg
    $$ [Hfd Hm] as %e ⟨Hfd, %he, Hr⟩
  · iframe; iframe #
  subst he
  ihave Hfo : fileOwn f fd p.path dq $$ [Hfo]
  · rw [fileOwn_eq]; iexact Hfo
  iapply HΦ
  iframe Hf Hfd Hfo Hr
  ipureintro; simp [errnoErr]

end spec

end bbolt
end EtcdGrove
end Perennial
