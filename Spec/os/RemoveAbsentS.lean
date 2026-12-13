/-
`os.Remove(name)` of a name holding nothing (this repository's `os`), in the tree's shared mode
(`GooseLang/Ext/Fs/TreeShared.lean`): the model (`TrustedCode/os.lean`) is `unlink(2)` (the extension's
`Unlink`), then, if it failed, `rmdir(2)` (`Rmdir`), each attempt after its own `CallBegin`, each retried
on `EINTR`. Neither succeeds on a name holding nothing (`Unlink` succeeds only on a file, `Rmdir` only on an
empty directory), so the call returns an error and changes nothing. The caller holds any fraction of a
claim on names containing `b` (`N.Mem b`), which keeps `b` absent throughout. (`examples/bbolt/etcdapi`'s
`server.snapshot`, which removes any old `snap` before it creates a fresh one; with `Spec/os/Remove.lean`'s
specs for a name holding a file.)

* `os.Remove.specAbsentS`: `d/b` holds nothing. The error is non-nil, and the claim unchanged. The error
  is a `*PathError` of a nonzero errno `e` (`os.errnoPathErr`): Go's `Remove` (`file_unix.go`) keeps
  `unlink`'s errno when `rmdir` fails with `ENOTDIR`, `rmdir`'s otherwise. Linux's is `ENOENT` (measured
  on the stock-ext4 configuration, `examples/osfs/semantics/meta_open_excl_test.go`, `TestRemoveAbsentOrDir`); the semantics allows
  any nonzero errno for a failing `unlink`/`rmdir`, and `NoIoErr`'s `PathErrno` gives `ENOENT` where the
  file system does not fail on `d/b` (`FsNoErrAt`), which the post states: what `errors.Is(err,
  os.ErrNotExist)` needs (`removeBackendDurably`, hNS H7, N3 rev. 3).

Not covered: a name holding a directory. Go's `Remove` then removes an empty directory (its `rmdir`)
and fails on a non-empty one (`ENOTEMPTY`, measured, the same test), but the shared mode's `rmdir`
lemmas (`wp_osRmdirS`, `wp_osRmdirSGW`) need the whole claim on the directory's own names, which a
caller that does not know the directory has not got.

Proved in `Proof/os/RemoveAbsentS.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.os.Remove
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
abbrev os.Remove.specAbsentS : Prop :=
  ∀ (d b : GoString) (j : Ino) (N : NameSet) (R : Roots) (dq dqn : DFrac) (h : NamesH) (qc : Qp),
  NameOk b → N.Mem b → h.cur !! b = none →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗
      osCallPerm (callKey R d) qc ∗ osNames j N dqn h }}
    (App (Val (@! os.Remove)) (Val #(child d b)))
  {{ (err : GoInterface), RET #err; ⌜err ≠ interface.nil⌝ ∗ fmtErrorOkOrNil err ∗ osPathS R d dq j ∗
      osCallPerm (callKey R d) qc ∗ osNames j N dqn h ∗
      ∃ e : w64, ⌜e ≠ 0⌝ ∗ os.errnoPathErr err e ∗ ⌜FsNoErrAt (child d b) → e = Fs.ENOENT⌝ }}

end spec

end EtcdGrove
end Perennial
