/-
The callee specs `wal.Exist`'s proof takes as hypotheses (W12 of `notes/wal-fsext-plan.md`, the W7-W12
log). `fileutil.ReadDir.specAbsentIs` and `specChildIs` are proved (2026-11-14,
`Proof/go_etcd_io/etcd/server/v3/storage/wal/ExistCallees.lean`: `ReadDir.wp_specAbsentIs`,
`ReadDir.wp_specChildIs`, from `ReadDir.wp_proofCore`) given `errors.IsPathErrnoNotExist.spec`, proved since
2026-11-22 (`Proof/errors/IsPathErrnoNotExist.lean`), which the Link passes.

* **`errIsNotExist err b`**: `errors.Is(err, os.ErrNotExist)` returns `b` (persistent; for any value of
  the `os.ErrNotExist` variable). What `Exist` asks of `ReadDir`'s errors.
* **`fileutil.ReadDir.specAbsentIs`**: `ReadDir.specAbsent` (proved, no option) with `Exist`'s option
  slice, its error answering `errors.Is` with some boolean, `true` when the file system does not fail on
  `d/b` (`FsNoErrAt`; since 2026-11-23, claim #34: `ReadDir.specAbsentErr`'s `ENOENT`). The first part is `ReadDir.wp_proofAbsent`
  with `applyOpts` over a slice (as `ReadDir.wp_proof`); the second needs `errors.Is` of a `*PathError`
  of an errno against a pointer error (Perennial's `errors.Is.spec`, with the error tree of the part's
  `os` errors, which no spec gives yet: `notes/perennial-changes.md`, as `errors.IsErrno.spec`).
* **`fileutil.ReadDir.specChildIs`**: `ReadDir.spec` of `d/b` holding the directory `J` (the read path
  through a fraction of a claim of `d`'s directory on names holding `b`, as `ReadDir.specAbsent`'s, not a
  spine to `d/b`: the program holds half of the area claim, which cannot be split into the `.only [b]`
  claim a spine needs), its error answering `errors.Is(_, os.ErrNotExist)` with `false`. Provable since
  the semantics' `ENOENT` rule (2026-11-14, pending the user's review: `ENOENT` from `open` only for a
  path that does not resolve, from `getdents` only for a removed directory): the `os` layer
  (`Proof/os/NsChildS.lean`: `os.Open.wp_proofDirChildS`, `os.File.Readdirnames.wp_proofDirChildS`, over
  the extension's `wp_osOpenDirChildS`/`wp_osDirReadNextChildS`; errors `os.errnoPathErr err e`,
  `e ≠ ENOENT`), `ReadDir`'s loops (`ReadDir.wp_proofCore`) and the names' bound (`Readdirnames`' model
  assumes Go's `growslice` limit, under `2^44` names, pending the user's review) are proved, and so is
  `errors.IsPathErrnoNotExist.spec` (`Spec/errors/IsPathErrnoNotExist.lean`, since 2026-11-22).
* **`errors.IsPathErrnoNotExist.spec`**: `errors.Is(err, os.ErrNotExist)` of a `*PathError` of a nonzero
  errno `e` answers `e = ENOENT`. True in Go (`errors.Is` unwraps the `*PathError` to the `Errno`, whose
  `Is` compares the target with `oserror.ErrNotExist`); its proof needs the error tree of the part's `os`
  errors (Perennial's `errors.Is.spec` with `syscall.Errno.Is`, `notes/perennial-changes.md`, as
  `errors.IsErrno.spec`) and `os`'s package fact to say `os.ErrNotExist` is `oserror.ErrNotExist`, distinct
  from `ErrPermission`, `ErrExist` and `errors.ErrUnsupported` (it says only "some error"). Proved
  2026-11-22 (`Proof/errors/IsPathErrnoNotExist.lean`).
Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir
public import Proof.os.NsChildS
public import Proof.os.PkgInit
public import Spec.errors.IsPathErrnoNotExist
public import Proof.os.OpenAbsentNE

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
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

/-- See the file header. -/
abbrev fileutil.ReadDir.specAbsentIs : Prop :=
  ∀ (d b : GoString) (sl : GoSlice) (gs : List GoFunc) (es : List GoString) (dqs : DFrac) (R : Roots)
    (j : Ino) (dq : DFrac) (qc : Qp) (N : NameSet) (dqn : DFrac) (h : NamesH),
  es.length = gs.length → NameOk b → N.Mem b → h.cur !! b = none →
  {{ osInv (GF := GF) ∗ osSharedInv (GF := GF) R ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      osPathS (GF := GF) R d dq j ∗ osCallPerm (GF := GF) (callKey R d) qc ∗ osNames (GF := GF) j N dqn h ∗
      sl ↦*{dqs} gs ∗ [∗list] i ↦ g ∈ gs, fileutil.withExtFn (GF := GF) g (es.getD i "") }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir)) (Val #(child d b))) (Val #sl))
  {{ (r : GoSlice) (err : GoInterface), RET (PairV #r #err); osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      osNames j N dqn h ∗ sl ↦*{dqs} gs ∗ ⌜err ≠ interface.nil⌝ ∗
      ∃ bn : Bool, errIsNotExist err bn ∗ ⌜FsNoErrAt (child d b) → bn = true⌝ }}

/-- See the file header. -/
abbrev fileutil.ReadDir.specChildIs : Prop :=
  ∀ (d b : GoString) (sl : GoSlice) (gs : List GoFunc) (es : List GoString) (dqs : DFrac) (R : Roots)
    (jp : Ino) (dq : DFrac) (Np : NameSet) (dqp : DFrac) (hp : NamesH) (J : Ino) (qc : Qp)
    (N : NameSet) (dqn : DFrac) (h : NamesH),
  es.length = gs.length → NameOk b → Np.Mem b → hp.cur !! b = some (.dir J) →
  {{ osInv (GF := GF) ∗ osSharedInv (GF := GF) R ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      osPathS (GF := GF) R d dq jp ∗ osNames (GF := GF) jp Np dqp hp ∗ osCallPerm (GF := GF) (callKey R d) qc ∗
      osNames (GF := GF) J N dqn h ∗
      sl ↦*{dqs} gs ∗ [∗list] i ↦ g ∈ gs, fileutil.withExtFn (GF := GF) g (es.getD i "") }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir)) (Val #(child d b))) (Val #sl))
  {{ (r : GoSlice) (err : GoInterface), RET (PairV #r #err); osPathS R d dq jp ∗ osNames jp Np dqp hp ∗
      osCallPerm (callKey R d) qc ∗ osNames J N dqn h ∗ sl ↦*{dqs} gs ∗
      ((∃ names rs : List GoString, ⌜err = interface.nil ∧ (∀ b ∈ names, NameOk b) ∧
            (∀ b, N.Mem b → ((h.cur !! b).isSome ↔ b ∈ names)) ∧
            (∀ b, N.Mem b → names.count b ≤ 1) ∧ fileutil.ReadDirOut names (fileutil.optsExt es) rs⌝ ∗
          r ↦* rs) ∨
       ⌜err ≠ interface.nil⌝ ∗ errIsNotExist err false) }}

end spec

end EtcdGrove
end Perennial
