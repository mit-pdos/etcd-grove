/-
`os.OpenFile(d/b, flag, perm)`, `flag` with `O_CREATE` (and without `O_EXCL`: `specCreateExclS` covers that), of a
name it cannot open: a directory (EISDIR) or a path that does not fit (R2: ENAMETOOLONG) (this repository's `os`),
in the tree's shared mode: the extension's `Open` opens a directory only read-only without `O_CREAT` or `O_TRUNC`
(`OpenEffect`, Linux's `EISDIR`), and a path that does not fit (`PathFits`) never, with no effect; so every attempt
fails with no effect; `EINTR` retries. bbolt's `Open` of a name holding a directory (defragmentation's `db.tmp`, R7),
or under a directory whose path is too long.

* `os.OpenFile.specCreateDirS`: `d/b` holds the directory `J` in the caller's claim (any fraction, which keeps it
  a directory), or `d/b` does not fit and `flag` has no `O_TRUNC` (whose step premise, the target file not busy,
  would otherwise be the caller's): an error, a nil file, the claim unchanged.

Proved in `Proof/os/OpenFileDirS.lean`, over `wp_osOpenCreateSN_dir` (`Proof/os/OpenCreateDirN.lean`). Lean-first.
-/
module

public import Spec.os.OpenFileS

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
abbrev os.OpenFile.specCreateDirS : Prop :=
  ∀ (d b : GoString) (flag : w64) (perm : w32) (R : Roots) (j J : Ino) (dq dqn : DFrac) (h : NamesH) (qc : Qp),
  OpenFlagsOk (flag ||| W64 0x80000).toNat → (flag ||| W64 0x80000).toNat / O_CREAT % 2 = 1 →
  perm &&& W32 0o600 = W32 0o600 → NameOk b →
  h.cur !! b = some (.dir J) ∨ (¬ PathFits (child d b) ∧ (flag ||| W64 0x80000).toNat / O_TRUNC % 2 = 0) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗
      osCallPerm (callKey R d) qc ∗ osNames j (.only [b]) dqn h }}
    (App (App (App (Val (@! os.OpenFile)) (Val #(child d b))) (Val #flag)) (Val #perm))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); ⌜err ≠ interface.nil ∧ f = null⌝ ∗
      fmtErrorOkOrNil err ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j (.only [b]) dqn h }}

end spec

end EtcdGrove
end Perennial
