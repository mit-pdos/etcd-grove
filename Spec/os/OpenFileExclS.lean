/-
`os.OpenFile(d/b, flag, perm)`, `flag` with `O_CREATE|O_EXCL` and without `O_TRUNC` (`examples/bbolt/
etcdapi`'s `server.snapshot`: `O_RDWR|O_CREATE|O_EXCL`), in the tree's shared mode
(`GooseLang/Ext/Fs/TreeShared.lean`): logically atomic, as `os.OpenFile.specCreateS`
(`Spec/os/OpenFileS.lean`). The model (`TrustedCode/os.lean`) is the extension's `Open` with `O_CLOEXEC`
added, each attempt after its own `CallBegin`, retried on `EINTR`; the extension's `Open` with
`O_CREAT|O_EXCL` (`OpenExclOk`) succeeds only where the name holds nothing, and fails with no effect
where it holds a file or a directory (`examples/osfs/semantics/meta_open_excl.go`). The caller holds a
fraction `q` of the claim on `b` (`.only [b]`), the atomic update the rest: it commits at the step that
creates the file (outcome `some (x, s, i)`: the `create` logged at `x` by a call begun at `s`, the new
inode `i`) or at the step that ends the call with an error and no effect (`none`); an `EINTR` with no
effect aborts it. An attempt that created the file and returned `EINTR` is retried, and the retry fails
(the name now holds the file): the call then returns an error, the file created (`some`).

* `os.OpenFile.specCreateExclS`: `b` holds anything in `d`'s directory `j` (nothing, a file or a
  directory). Where it holds something, the outcome is `none` and the error non-nil. On success, the
  outcome is a create (`some (x, s, i)`) and the caller gets a fresh `*os.File` on a fresh fd, at offset
  0 (`os.ownOff`), with the access mode of `flag` (`openFd`), on the new file `i`. A failure is a
  `*PathError` of a nonzero errno (`os.errnoPathErr`, what the model's `modelPathError` returns; since
  2026-12-18, `os.CreateTemp`'s proof reads it with `IsExist`: until then only `fmtErrorOkOrNil`), whose
  errno is not pinned (Linux's is `EEXIST` for an existing name; the semantics allows any nonzero errno but
  `ENOENT`), and the error carries no witness that the file system failed (unlike `specCreateS`: under
  `NoMapLockErr` an attempt may create the file and return `EINTR`, and its retry then fails).
  **So a non-nil error does not mean that nothing was created**: the outcome may be `some` (the model
  allows create-then-fail: an attempt that creates the file and returns `EINTR`, then a failing retry;
  a weakening of what the spec promises, so conservative), and a caller that must
  not leave the file behind reads the outcome, not the error.
* `os.OpenFile.specCreateExclSnc`: the same with `osAUnc` (`Proof/os/SharedAu.lean`).

Proved in `Proof/os/OpenFileExclS.lean`, over `wp_osOpenExclAbsentS`
(`GooseLang/Ext/Fs/TreeSharedCreate.lean`) and `wp_osOpenExclSN_exists` (`Proof/os/OpenExclN.lean`).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.os.OpenFileS
public import Proof.os.ErrnoPathErr

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- See the file header. -/
abbrev os.OpenFile.specCreateExclS : Prop :=
  ∀ (d b : GoString) (flag : w64) (perm : w32) (R : Roots) (j : Ino) (dq : DFrac) (h : NamesH) (q r qc : Qp)
    (Q : Option (Nat × Nat × Ino) → IProp GF),
  OpenExclOk (flag ||| W64 0x80000).toNat → NameOk b → q + r = 1 → perm &&& W32 0o600 = W32 0o600 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗
      osCallPerm (callKey R d) qc ∗ osNames j (.only [b]) (DFrac.own q) h ∗
      osAU (osNames j (.only [b]) (DFrac.own r) h) (fun o => iprop(crOut j (.only [b]) b h (DFrac.own r) o ∗ crMeta o)) Q }}
    (App (App (App (Val (@! os.OpenFile)) (Val #(child d b))) (Val #flag)) (Val #perm))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      ∃ o, Q o ∗ crOut j (.only [b]) b h (DFrac.own q) o ∗ ⌜h.cur !! b ≠ none → o = none⌝ ∗
        ((∃ (fd : w64) (x s : Nat) (i : Ino), ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧ o = some (x, s, i) ∧
              PathFits (child d b)⌝ ∗
            os.ownFile f fd (child d b) (DFrac.own 1) ∗ os.ownOff f (W64 0) ∗
            osFd fd (DFrac.own 1) (openFd i (flag ||| W64 0x80000))) ∨
         ⌜err ≠ interface.nil ∧ f = null⌝ ∗ ∃ e : w64, ⌜e ≠ 0⌝ ∗ os.errnoPathErr err e) }}

/-- `specCreateExclS` with `osAUnc` (`Proof/os/SharedAu.lean`): its opening gets the generation's
`notCrashed`; it gives `specCreateExclS` (`osAU_osAUnc`). -/
abbrev os.OpenFile.specCreateExclSnc : Prop :=
  ∀ (d b : GoString) (flag : w64) (perm : w32) (R : Roots) (j : Ino) (dq : DFrac) (h : NamesH) (q r qc : Qp)
    (Q : Option (Nat × Nat × Ino) → IProp GF),
  OpenExclOk (flag ||| W64 0x80000).toNat → NameOk b → q + r = 1 → perm &&& W32 0o600 = W32 0o600 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗
      osCallPerm (callKey R d) qc ∗ osNames j (.only [b]) (DFrac.own q) h ∗
      osAUnc (osNames j (.only [b]) (DFrac.own r) h) (fun o => iprop(crOut j (.only [b]) b h (DFrac.own r) o ∗ crMeta o)) Q }}
    (App (App (App (Val (@! os.OpenFile)) (Val #(child d b))) (Val #flag)) (Val #perm))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      ∃ o, Q o ∗ crOut j (.only [b]) b h (DFrac.own q) o ∗ ⌜h.cur !! b ≠ none → o = none⌝ ∗
        ((∃ (fd : w64) (x s : Nat) (i : Ino), ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧ o = some (x, s, i) ∧
              PathFits (child d b)⌝ ∗
            os.ownFile f fd (child d b) (DFrac.own 1) ∗ os.ownOff f (W64 0) ∗
            osFd fd (DFrac.own 1) (openFd i (flag ||| W64 0x80000))) ∨
         ⌜err ≠ interface.nil ∧ f = null⌝ ∗ ∃ e : w64, ⌜e ≠ 0⌝ ∗ os.errnoPathErr err e) }}

end spec

end EtcdGrove
end Perennial
