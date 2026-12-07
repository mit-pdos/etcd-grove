/-
`syscall.Fdatasync(fd)` (this repository's `syscall`, project `bboltfs`): the trusted model
(`TrustedCode/syscall.lean`) is the Linux file extension's `Fsync`, so the spec is `wp_osFsync`'s:
with the whole of the file's `OsMeta` and its bytes that may not be durable (those `m` says may
not be, `m.Covers`), whole. On success the size and every byte are durable (`OsMeta.synced`, each
byte its value alone, `durB`); on failure, which is never `EINTR`, nothing changes (no failed
writeback: the semantics' rule), and the failure witnesses that the file system can fail on an inode
(`¬ FsNoErrIno`, wal-fsfix2).
`syscall.Fdatasync.specB` is the byte-less variant (`wp_osFsyncB`), for a client that holds none
of the bytes (bbolt's `fdatasync`): on success the `OsMeta` is `m.bsynced c` for some change
number `c` (size and mappings unchanged), on failure nothing changes, and the failure witnesses
that **the file system can fail** (`⌜¬ FsNoErr⌝`: under the premises `FsNoErr` names, the steps
satisfy no I/O error on every inode, and `fsync` returns 0; session S6 folded the former
`specBNoErr`/`specBW` into it, `notes/bbolt-integration-plan.md`).
Proved in `Proof/syscall/Fdatasync.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.syscall.Base
public import GooseLang.Ext.Fs.FsNoErr

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [syscall.Assumptions]

/-- See the file header. -/
abbrev syscall.Fdatasync.spec : Prop :=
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
          osBytes d.ino lo (DFrac.own 1) xs)) }}

/-- The byte-less variant (see the file header). -/
abbrev syscall.Fdatasync.specB : Prop :=
  ∀ (fd : w64) (dq : DFrac) (d : OsFd) (m : OsMeta),
  {{ osInv (GF := GF) ∗ osFd (GF := GF) fd dq d ∗
      osMeta (GF := GF) d.ino (DFrac.own 1) m }}
    (App (Val (@! syscall.Fdatasync)) (Val #fd))
  {{ (e : w64), RET #(errnoErr e); osFd fd dq d ∗
      ((⌜e = 0⌝ ∗ ∃ c, osMeta d.ino (DFrac.own 1) (m.bsynced c)) ∨
       (⌜e ≠ 0 ∧ e ≠ EINTR ∧ ¬ FsNoErr⌝ ∗ osMeta d.ino (DFrac.own 1) m)) }}

/-- **`syscall.Fdatasync(fd)` clearing the cut, its bytes taken atomically** (R4-A, #88 7469094909, coordinator-E;
`DB.Sync` in plain mode): every byte of the file (`xs`, from `0`, the size long) is obtained from `P` by an update
opened around the `Fsync` step only (so the bytes may sit in an invariant), given back durable on success; the
`OsMeta` synced with no cut, or, on an error the file system can give, unchanged. -/
abbrev syscall.Fdatasync.specDCA : Prop :=
  ∀ (fd : w64) (dq : DFrac) (d : OsFd) (m : OsMeta) (E : CoPset) (P : IProp GF) (Q : Bool → IProp GF),
  ↑osN ⊆ E →
  {{ osInv (GF := GF) ∗ osFd (GF := GF) fd dq d ∗ osMeta (GF := GF) d.ino (DFrac.own 1) m ∗ P ∗
      (P ={⊤, E}=∗ ∃ xs : List ByteG, ⌜xs.length = m.size⌝ ∗ osBytes (GF := GF) d.ino 0 (DFrac.own 1) xs ∗
        ∀ ok : Bool, osBytes d.ino 0 (DFrac.own 1) (if ok then xs.map (fun x => durB x.1) else xs) ={E, ⊤}=∗ Q ok) }}
    (App (Val (@! syscall.Fdatasync)) (Val #fd))
  {{ (e : w64), RET #(errnoErr e); osFd fd dq d ∗
      ((⌜e = 0⌝ ∗ Q true ∗ osMeta d.ino (DFrac.own 1) { m.synced with cut := none }) ∨
       (⌜e ≠ 0 ∧ e ≠ EINTR ∧ ¬ FsNoErrIno⌝ ∗ Q false ∗ osMeta d.ino (DFrac.own 1) m)) }}

end spec

end EtcdGrove
end Perennial
