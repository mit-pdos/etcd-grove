/-
`os.OpenFile(d/b, flag, perm)`, `flag` with `O_CREATE` and without `O_TRUNC` (the WAL's
`O_WRONLY|O_CREATE`, bbolt's `O_RDWR|O_CREATE`), (this repository's `os`, part `LinuxFs`) in the tree's
shared mode (`GooseLang/Ext/Fs/TreeShared.lean`; `notes/wal-fsext-i2-design.md`, review finding
M1): logically atomic. The model (`TrustedCode/os.lean`) is the extension's `Open` with
`O_CLOEXEC` added, each attempt after its own `CallBegin`, retried on `EINTR`. The caller holds a
fraction of the claim on names `N` holding `b` (hNS H7, N4 option A: any `N ∋ b`; `.only [b]` before), the atomic update the rest, or (`osCrOwn`'s `none`, B4-R's
N1: a name lent to the call one step at a time from a crash slot) the update holds it whole, `b`
already a file and the caller only the log's lower bound: the atomic update commits at the step
that creates the file (outcome `some (x, s, i)`: the `create` logged at `x` by a call begun at `s`,
the new inode `i`) or at the step that ends the call with no effect (`none`: the file existed, or an
error); an `EINTR` with no effect aborts it. An attempt that created the file and returned `EINTR`
is retried, and opens the file it made. The new file's `OsMeta` (empty) is the update's, with its
outcome (`crMeta`): a client that keeps the new file in an invariant takes it at the create (B7, #88).

* `os.OpenFile.specCreateS`: `b` holds a file or nothing in `d`'s directory `j`. On success a
  fresh `*os.File` on a fresh fd, at offset 0 (`os.ownOff`), with the access mode of `flag`
  (`openFd`), on the file the outcome left at `b`. A failure witnesses that **the file system can fail** (`⌜¬ FsNoErr⌝`: under the premises `FsNoErr` names, with
  `d/b` among its paths, `open` does not fail; session S6 folded the former `specCreateSNoErr` into
  this spec), or that `d/b` does not fit (`¬ PathFits`: `NoIoErr` covers only paths that fit, the
  user's decision of 2026-11-19, A1; wal-fsfix, 2026-11-20).

Proved in `Proof/os/OpenFileS.lean`, over `wp_osOpenCreateSN(E)` and `wp_osOpenFileS(NE)`. Lean-first (no
Rocq counterpart).
-/
module

public import Spec.errors.ErrReadable
public import Proof.os.PkgInit
public import Proof.os.SharedAu
public import Proof.os.Off
public import Spec.fmt.ErrorOk
public import GooseLang.Ext.Fs.FsNoErr
public import GooseLang.Ext.Fs.Assumptions

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

/-- The entry of a create of `b` in `j`, the inode `i`, by a call begun at `s`. -/
def crEnt (j : Ino) (b : GoString) (i : Ino) (s : Nat) : LogEntry := ⟨.create j b i, s⟩

/-- The inode at `b` after an outcome. -/
def crIno (b : GoString) (h : NamesH) : Option (Nat × Nat × Ino) → Ino → Prop
  | none, i' => h.cur !! b = some (.file i')
  | some (_, _, i), i' => i' = i

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- The claim on the names `N` (holding `b`) after an outcome, with fraction `dq` (hNS H7, N4 option A: at any
`N ∋ b`, not only `.only [b]`). -/
def crOut (j : Ino) (N : NameSet) (b : GoString) (h : NamesH) (dq : DFrac) : Option (Nat × Nat × Ino) → IProp GF
  | none => osNames j N dq h
  | some (x, s, i) => iprop(⌜h.cur !! b = none ∧ h.next ≤ s⌝ ∗ osLogged x (crEnt j b i s) ∗
      osNames j N dq (h.log x (crEnt j b i s) (<[b := .file i]> h.cur)))

/-- **The caller's part of the claim on `b`** (`qo`): a fraction `q` of it (`some q`), or none of it
(`none`: the whole claim is the atomic update's, lent one step at a time; then the caller holds only
the log's lower bound `osLogLb h.next`, which it reads off the update's claim before the call). -/
abbrev osCrOwn (j : Ino) (N : NameSet) (b : GoString) (h : NamesH) : Option Qp → IProp GF
  | none => osLogLb h.next
  | some q => osNames j N (DFrac.own q) h

/-- How the claim is split between the caller (`qo`) and the update (`r`): `q + r = 1`, or, with the
whole claim the update's, `r = 1` and `b` already a file (so the call creates nothing: a create
followed by `EINTR` would leave the retry nothing to open the file it made by). -/
abbrev osCrSplit (h : NamesH) (b : GoString) : Option Qp → Qp → Prop
  | none, r => r = 1 ∧ ∃ i, h.cur !! b = some (.file i)
  | some q, r => q + r = 1

/-- The caller's claim after an outcome (`crOut` of its fraction); with none of the claim, the outcome
is `none` (nothing created). -/
abbrev osCrOutO (j : Ino) (N : NameSet) (b : GoString) (h : NamesH) : Option Qp → Option (Nat × Nat × Ino) → IProp GF
  | some q, o => crOut j N b h (DFrac.own q) o
  | none, none => iprop(emp)
  | none, some _ => iprop(False)

/-- The new file's `OsMeta` after an outcome. -/
def crMeta : Option (Nat × Nat × Ino) → IProp GF
  | none => iprop(emp)
  | some (_, _, i) => osMeta i (DFrac.own 1) newMeta

/-- See the file header. -/
abbrev os.OpenFile.specCreateS : Prop :=
  ∀ (d b : GoString) (flag : w64) (perm : w32) (R : Roots) (j : Ino) (N : NameSet) (dq : DFrac) (h : NamesH) (qo : Option Qp) (r qc : Qp)
    (Q : Option (Nat × Nat × Ino) → IProp GF),
  OpenFlagsOk (flag ||| W64 0x80000).toNat → (flag ||| W64 0x80000).toNat / O_CREAT % 2 = 1 →
  (flag ||| W64 0x80000).toNat / O_TRUNC % 2 = 0 → perm &&& W32 0o600 = W32 0o600 →
  NameOk b → N.Mem b → (∀ J, h.cur !! b ≠ some (.dir J)) → osCrSplit h b qo r →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      osCrOwn j N b h qo ∗
      osAU (osNames j N (DFrac.own r) h) (fun o => iprop(crOut j N b h (DFrac.own r) o ∗ crMeta o)) Q }}
    (App (App (App (Val (@! os.OpenFile)) (Val #(child d b))) (Val #flag)) (Val #perm))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      ∃ o, Q o ∗ osCrOutO j N b h qo o ∗
        ((∃ (fd : w64) (i : Ino), ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧ crIno b h o i⌝ ∗
            os.ownFile f fd (child d b) (DFrac.own 1) ∗ os.ownOff f (W64 0) ∗
            osFd fd (DFrac.own 1) (openFd i (flag ||| W64 0x80000))) ∨
         ⌜err ≠ interface.nil ∧ f = null ∧ (¬ FsNoErr ∨ ¬ PathFits (child d b))⌝ ∗
           errReadableOrNil err) }}

/-- `specCreateS` with `osAUnc` (`Proof/os/SharedAu.lean`): its opening gets the generation's
`notCrashed`, so a client can open an invariant with a crash branch (the WAL's `walInv`) at it; it
gives `specCreateS` (`osAU_osAUnc`). -/
abbrev os.OpenFile.specCreateSnc : Prop :=
  ∀ (d b : GoString) (flag : w64) (perm : w32) (R : Roots) (j : Ino) (N : NameSet) (dq : DFrac) (h : NamesH) (qo : Option Qp) (r qc : Qp)
    (Q : Option (Nat × Nat × Ino) → IProp GF),
  OpenFlagsOk (flag ||| W64 0x80000).toNat → (flag ||| W64 0x80000).toNat / O_CREAT % 2 = 1 →
  (flag ||| W64 0x80000).toNat / O_TRUNC % 2 = 0 → perm &&& W32 0o600 = W32 0o600 →
  NameOk b → N.Mem b → (∀ J, h.cur !! b ≠ some (.dir J)) → osCrSplit h b qo r →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      osCrOwn j N b h qo ∗
      osAUnc (osNames j N (DFrac.own r) h) (fun o => iprop(crOut j N b h (DFrac.own r) o ∗ crMeta o)) Q }}
    (App (App (App (Val (@! os.OpenFile)) (Val #(child d b))) (Val #flag)) (Val #perm))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      ∃ o, Q o ∗ osCrOutO j N b h qo o ∗
        ((∃ (fd : w64) (i : Ino), ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧ crIno b h o i⌝ ∗
            os.ownFile f fd (child d b) (DFrac.own 1) ∗ os.ownOff f (W64 0) ∗
            osFd fd (DFrac.own 1) (openFd i (flag ||| W64 0x80000))) ∨
         ⌜err ≠ interface.nil ∧ f = null ∧ (¬ FsNoErr ∨ ¬ PathFits (child d b))⌝ ∗
           errReadableOrNil err) }}

end spec

end EtcdGrove
end Perennial
