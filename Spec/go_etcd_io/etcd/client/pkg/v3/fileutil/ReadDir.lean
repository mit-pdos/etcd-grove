/-
`fileutil.ReadDir(d, opts...)` (read_dir.go): applies the options (`WithExt`, `fileutil.withExtFn`:
the last one's extension wins), opens `d` (`os.Open`), reads every name (`Readdirnames(-1)`),
closes it (deferred), sorts the names (`sort.Strings`) and, with an extension, keeps the names
whose `filepath.Ext` is it. The WAL's calls: `readWALNames` (no option) and `wal.Exist`
(`WithExt(".wal")`).

Over the part's shared-mode directory specs (`os.Open.wp_proofDirS`, `File.Readdirnames.wp_proofDirS`,
`File.Close.wp_proofDirS`): `d` the directory `j` (`osPathS`), a fraction of a claim on names `N` of
`j` (`osNames`, unchanged). On success the names read, `names`, are `Readdirnames`'s (valid; a name
of `N` is among them iff `j` has it, at most once) and the result is `fileutil.ReadDirOut names ext`
(sorted, filtered by the extension); on an error an error `fmt.Errorf` may wrap (`fmtErrorOkOrNil`:
`readWALNames` wraps it with `%w`; 2026-11-13, `wal-read2`), on which `errors.Is` returns for every pointer
target (`errTreeTerm`, its error tree since 2026-11-22: a `*PathError` of an errno, `errors.IsPathErrnoTerm.spec`; 2026-11-14, `wal-vsnap4`), and
only where the file system may fail on `d` or on some inode, or `d` does not fit
(`¬ (FsNoErrOn (· = d) ∧ PathFits d ∧ FsNoErrIno)`: the open's error, `os.Open.wp_proofDirErrS`, or the
read's, `File.Readdirnames.wp_proofDirS`, whose spine excludes `ENOENT`; hNS H7, N1-b). The option slice
and its closures are given back. Proved in `Proof/go_etcd_io/etcd/client/pkg/v3/fileutil/ReadDir.lean`.
Lean-first.
-/
module

public import Spec.errors.ErrReadable
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.WithExt
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import Proof.path.filepath.Model
public import Proof.os.NsS
public import Spec.fmt.ErrorfErrsNot

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

/-- The extension the options leave (the last one's; none: `""`). -/
def fileutil.optsExt (es : List GoString) : GoString := es.foldl (fun _ e => e) ""

/-- `ReadDir`'s result from the names read and the extension: the names sorted, then, with an
extension, those of that extension. -/
def fileutil.ReadDirOut (names : List GoString) (ext : GoString) (rs : List GoString) : Prop :=
  ∃ srt : List GoString, names.Perm srt ∧
    (∀ (i j : Nat) (xi xj : GoString), srt[i]? = some xi → srt[j]? = some xj → i < j →
      go.GoStringLe xi xj) ∧
    rs = if ext = "" then srt else srt.filter (fun v => decide (filepath.extModel v = ext))

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.spec : Prop :=
  ∀ (d : GoString) (sl : GoSlice) (gs : List GoFunc) (es : List GoString) (dqs : DFrac) (R : Roots)
    (j : Ino) (dq : DFrac) (qc : Qp) (N : NameSet) (dqn : DFrac) (h : NamesH),
  es.length = gs.length →
  {{ osInv (GF := GF) ∗ osSharedInv (GF := GF) R ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      osPathS (GF := GF) R d dq j ∗ osCallPerm (GF := GF) (callKey R d) qc ∗ osNames (GF := GF) j N dqn h ∗
      sl ↦*{dqs} gs ∗ [∗list] i ↦ g ∈ gs, fileutil.withExtFn (GF := GF) g (es.getD i "") }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir)) (Val #d)) (Val #sl))
  {{ (r : GoSlice) (err : GoInterface), RET (PairV #r #err); osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      osNames j N dqn h ∗ sl ↦*{dqs} gs ∗
      ((∃ names rs : List GoString, ⌜err = interface.nil ∧ (∀ b ∈ names, NameOk b) ∧
            (∀ b, N.Mem b → ((h.cur !! b).isSome ↔ b ∈ names)) ∧
            (∀ b, N.Mem b → names.count b ≤ 1) ∧ fileutil.ReadDirOut names (fileutil.optsExt es) rs⌝ ∗
          r ↦* rs) ∨
       ⌜err ≠ interface.nil ∧ ¬ (FsNoErrOn (· = d) ∧ PathFits d ∧ FsNoErrIno)⌝ ∗
         fmtErrorOkOrNil err ∗ errTreeTerm err) }}

/-- `spec`, and a program can read the error (`errReadable`; p2-su-err, 2026-12-24). -/
abbrev go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir.specRd : Prop :=
  ∀ (d : GoString) (sl : GoSlice) (gs : List GoFunc) (es : List GoString) (dqs : DFrac) (R : Roots)
    (j : Ino) (dq : DFrac) (qc : Qp) (N : NameSet) (dqn : DFrac) (h : NamesH),
  es.length = gs.length →
  {{ osInv (GF := GF) ∗ osSharedInv (GF := GF) R ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      osPathS (GF := GF) R d dq j ∗ osCallPerm (GF := GF) (callKey R d) qc ∗ osNames (GF := GF) j N dqn h ∗
      sl ↦*{dqs} gs ∗ [∗list] i ↦ g ∈ gs, fileutil.withExtFn (GF := GF) g (es.getD i "") }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir)) (Val #d)) (Val #sl))
  {{ (r : GoSlice) (err : GoInterface), RET (PairV #r #err); osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      osNames j N dqn h ∗ sl ↦*{dqs} gs ∗
      ((∃ names rs : List GoString, ⌜err = interface.nil ∧ (∀ b ∈ names, NameOk b) ∧
            (∀ b, N.Mem b → ((h.cur !! b).isSome ↔ b ∈ names)) ∧
            (∀ b, N.Mem b → names.count b ≤ 1) ∧ fileutil.ReadDirOut names (fileutil.optsExt es) rs⌝ ∗
          r ↦* rs) ∨
       ⌜err ≠ interface.nil ∧ ¬ (FsNoErrOn (· = d) ∧ PathFits d ∧ FsNoErrIno)⌝ ∗
         fmtErrorOkOrNil err ∗ errTreeTerm err ∗ errReadable err) }}

/-- `spec`, with the error as `os` makes it: a `*PathError` of an errno, never `ENOENT`, since the directory is there
(what `os.IsNotExist` needs to answer `false`), and any resource `F` that shows what the names `N` of the directory are
(`os.namesKnown`: one claim, or two) in place of the claim (p2-su-main, 2026-12-24). -/
abbrev fileutil.ReadDir.specErrno : Prop :=
  ∀ (d : GoString) (sl : GoSlice) (gs : List GoFunc) (es : List GoString) (dqs : DFrac) (R : Roots)
    (j : Ino) (dq : DFrac) (qc : Qp) (N : NameSet) (F : IProp GF) (nx : Nat) (cur : GoString → Option Node),
  os.namesKnown (GF := GF) (hG := hG) F j N nx cur → es.length = gs.length →
  {{ osInv (GF := GF) ∗ osSharedInv (GF := GF) R ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      osPathS (GF := GF) R d dq j ∗ osCallPerm (GF := GF) (callKey R d) qc ∗ F ∗
      sl ↦*{dqs} gs ∗ [∗list] i ↦ g ∈ gs, fileutil.withExtFn (GF := GF) g (es.getD i "") }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir)) (Val #d)) (Val #sl))
  {{ (r : GoSlice) (err : GoInterface), RET (PairV #r #err); osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      F ∗ sl ↦*{dqs} gs ∗
      ((∃ names rs : List GoString, ⌜err = interface.nil ∧ (∀ b ∈ names, NameOk b) ∧
            (∀ b, N.Mem b → ((cur b).isSome ↔ b ∈ names)) ∧
            (∀ b, N.Mem b → names.count b ≤ 1) ∧ fileutil.ReadDirOut names (fileutil.optsExt es) rs⌝ ∗
          r ↦* rs) ∨
       ∃ e : w64, ⌜e ≠ 0 ∧ e ≠ ENOENT ∧ ¬ (FsNoErrOn (· = d) ∧ PathFits d ∧ FsNoErrIno)⌝ ∗ os.errnoPathErr err e) }}

end spec

end EtcdGrove
end Perennial
