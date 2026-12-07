/-
`syscall.Fdatasync(fd)` (this repository's `syscall`, project `bboltfs`): the trusted model
(`TrustedCode/syscall.lean`) is the Linux file extension's `Fsync`, so the spec is the extension's
(`wp_osFsyncCov`, `GooseLang/Ext/Fs/SyncCov.lean`): its one spec (#88, track i88b; until then `spec`,
the byte-less `specB` and the atomic cut-clearing `specDCA`), logically atomic, parameterized by its
coverage (`SyncCov`: none of the bytes, one run holding every byte that may not be durable, or every
byte). On success the bytes given are durable (`durB`) and the `OsMeta` is `m.syncedBy cv c`; on
failure, which is never `EINTR`, nothing changes (no failed writeback: the semantics' rule), and the
failure witnesses that the file system can fail on an inode (`¬ FsNoErrIno`, wal-fsfix2). It also
commits the file's create entry (`xo`, `wp_fsyncCommitW`: `Fsync` commits its file's creation).
`syscall.Fdatasync.spec_run` restates it on a held covering run (the former `spec`), for its callers
outside bbolt. Proved in `Proof/syscall/Fdatasync.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.syscall.Base
public import GooseLang.Ext.Fs.FsNoErr
public import GooseLang.Ext.Fs.SyncCov
public import GooseLang.Ext.Fs.FsyncCommit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode
open Fs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [syscall.Assumptions]

/-- **`syscall.Fdatasync(fd)`, its one spec** (#88, track i88b; was `spec`, `specB`, `specDCA`): the
extension's `Fsync` (`TrustedCode/syscall.lean`), with the whole of the file's `OsMeta` and its bytes
as the coverage `cv` says (`SyncCov`: none, one run holding every byte that may not be durable, or every
byte), obtained from `P` by an update opened around the `Fsync` step only (so they may sit in an
invariant), given back durable on success; and, for `xo = some x`, the log's entry `x` that created the
file (`osCreatedAtO`), committed on success (`osCommittedO`: `Fsync` commits its file's creation). On
success the `OsMeta` is `m.syncedBy cv c`; on failure, which is never `EINTR` and witnesses that the file
system can fail on an inode (`¬ FsNoErrIno`), nothing changes. -/
abbrev syscall.Fdatasync.spec : Prop :=
  ∀ (fd : w64) (dq : DFrac) (d : OsFd) (m : OsMeta) (cv : SyncCov) (xo : Option Nat)
    (E : CoPset) (P : IProp GF) (Q : Bool → IProp GF),
  ↑osN ⊆ E →
  {{ osInv (GF := GF) ∗ osFd (GF := GF) fd dq d ∗ osMeta (GF := GF) d.ino (DFrac.own 1) m ∗
      osCreatedAtO (GF := GF) d.ino xo ∗ P ∗
      (P ={⊤, E}=∗ ∃ (lo : Nat) (xs : List ByteG), ⌜cv.Ok m lo xs.length⌝ ∗
        osBytes (GF := GF) d.ino lo (DFrac.own 1) xs ∗
        ∀ ok : Bool, osBytes d.ino lo (DFrac.own 1) (if ok then xs.map (fun x => durB x.1) else xs)
          ={E, ⊤}=∗ Q ok) }}
    (App (Val (@! syscall.Fdatasync)) (Val #fd))
  {{ (e : w64), RET #(errnoErr e); osFd fd dq d ∗
      ((⌜e = 0⌝ ∗ Q true ∗ osCommittedO (GF := GF) xo ∗
          ∃ c, osMeta d.ino (DFrac.own 1) (m.syncedBy cv c)) ∨
       (⌜e ≠ 0 ∧ e ≠ EINTR ∧ ¬ FsNoErrIno⌝ ∗ Q false ∗ osMeta d.ino (DFrac.own 1) m)) }}

/-- **`syscall.Fdatasync.spec` on a held covering run** (the former `spec`): `cv := .run`, `xo := none`,
`P` the run itself, `E := ⊤`. -/
theorem syscall.Fdatasync.spec_run (h : syscall.Fdatasync.spec (GF := GF) (hG := hG)) :
    ∀ (fd : w64) (dq : DFrac) (d : OsFd) (m : OsMeta) (lo : Nat) (xs : List ByteG),
    m.Covers lo xs.length →
    {{ osInv (GF := GF) ∗ osFd (GF := GF) fd dq d ∗
        osMeta (GF := GF) d.ino (DFrac.own 1) m ∗
        osBytes (GF := GF) d.ino lo (DFrac.own 1) xs }}
      (App (Val (@! syscall.Fdatasync)) (Val #fd))
    {{ (e : w64), RET #(errnoErr e); osFd fd dq d ∗
        ((⌜e = 0⌝ ∗ osMeta d.ino (DFrac.own 1) m.synced ∗
            osBytes d.ino lo (DFrac.own 1) (xs.map (fun x => durB x.1))) ∨
         (⌜e ≠ 0 ∧ e ≠ EINTR ∧ ¬ FsNoErrIno⌝ ∗ osMeta d.ino (DFrac.own 1) m ∗
            osBytes d.ino lo (DFrac.own 1) xs)) }} := by
  intro fd dq d m lo xs hcov
  iintro %Φ ⟨#Hinv, Hfd, Hm, Hbs⟩ HΦ
  ihave #Hcr : osCreatedAtO (GF := GF) d.ino none $$ []
  · iapply osCreatedAtO_none
  iapply (h fd dq d m .run none ⊤ (osBytes d.ino lo (DFrac.own 1) xs)
    (fun ok => osBytes d.ino lo (DFrac.own 1) (if ok then xs.map (fun x => durB x.1) else xs))
    CoPset.subseteq_top) $$ [Hfd Hm Hbs]
  · iframe; iframe #
    iintro Hbs
    imodintro
    iexists lo, xs
    iframe Hbs
    isplitr
    · ipureintro; exact hcov
    iintro %ok Hbs
    imodintro; iexact Hbs
  inext
  iintro %e ⟨Hfd, Hr⟩
  iapply HΦ $$ %e
  iframe Hfd
  icases Hr with (⟨%he, Hbs, -, %c, Hm⟩ | ⟨%he, Hbs, Hm⟩)
  · ileft; simp only [OsMeta.syncedBy, ↓reduceIte]; iframe Hm Hbs; ipureintro; exact he
  · iright; simp only [Bool.false_eq_true, ↓reduceIte]; iframe Hm Hbs; ipureintro; exact he

end spec

end EtcdGrove
end Perennial
