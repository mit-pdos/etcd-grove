/-
`fileutil.IsDirWriteable(dir)` (fileutil.go:36-45): `filepath.Abs(filepath.Join(dir, ".touch"))`,
`os.WriteFile` of an empty file there, `os.Remove` of it, in the tree's shared mode. For a directory `J`
at `dir` (a spine to it, a fraction) whose name `.touch` holds nothing or a file (`WalFs.tmpEnt`: the file whole,
`trFile`; never a directory), the caller holding code's fraction `q` of a claim `(J, N)` on names `N` holding `.touch`,
and a lender of the rest `r` (`osNamesLend J N r (touchOk J) Ld`, its state `Ld`: the caller itself,
`osNamesLend_own`, or a crash invariant, the WAL's). Each of the probe's steps on `J` (the create or the `O_TRUNC`
write, the unlink) borrows `r` at the step and gives it back. On success `.touch` holds nothing again; on an error,
nothing or the probe file, given back whole (a later probe truncates it); no other name of `J` changes. `dir`'s length
is bounded (`filepath.Join`'s premise).
(hNS H7, N2-os item 5 rev. 9: one spec, `specFile` folded in (a leftover file at `.touch`) and `specWal` replaced by
the WAL invariant's lender; `notes/specs-only/ledger.md`, "N2-os item 5 rev. 9".)
Proved in `Proof/go_etcd_io/etcd/client/pkg/v3/fileutil/IsDirWriteable.lean`. Lean-first (W4).
-/
module

public import Spec.errors.ErrPred
public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.fileutil
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import Proof.os.SharedAu
public import Spec.os.OpenFileTruncS
public import Proof.os.NamesLend
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TmpClaim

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
abbrev go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.spec : Prop :=
  ∀ (dir : GoString) (R : Roots) (J : Ino) (dq : DFrac) (N : NameSet) (q r qc : Qp) (hJ : NamesH)
    (Ld : NamesH → IProp GF),
  dir.length < 2 ^ 60 → N.Mem go!".touch" → q + r = 1 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ osInv (GF := GF) ∗
      osSharedInv (GF := GF) R ∗ osPathS (GF := GF) R dir dq J ∗ osCallPerm (GF := GF) (callKey R dir) qc ∗
      osNames (GF := GF) J N (DFrac.own q) hJ ∗ Ld hJ ∗ osNamesLend J N r (touchOk J) Ld ∗
      WalFs.tmpEnt (hJ.cur !! go!".touch") }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #dir))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ osPathS R dir dq J ∗ osCallPerm (callKey R dir) qc ∗
      ∃ hJ', osNames J N (DFrac.own q) hJ' ∗ Ld hJ' ∗ WalFs.tmpEnt (hJ'.cur !! go!".touch") ∗
        ⌜(err = interface.nil → hJ'.cur !! go!".touch" = none) ∧
          ∀ b, b ≠ go!".touch" → hJ'.cur !! b = hJ.cur !! b⌝ }}

/-- `spec` with any predicate `E` of the error in the place of `fmtErrorOk`: at `fmtErrorOk` it is `spec`, at
`errReadable` its error is one a program can read (`Spec/errors/ErrReadable.lean`; p2-su-err). -/
abbrev go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.specErr (E : GoInterface → IProp GF) : Prop :=
  ∀ (dir : GoString) (R : Roots) (J : Ino) (dq : DFrac) (N : NameSet) (q r qc : Qp) (hJ : NamesH)
    (Ld : NamesH → IProp GF),
  dir.length < 2 ^ 60 → N.Mem go!".touch" → q + r = 1 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ osInv (GF := GF) ∗
      osSharedInv (GF := GF) R ∗ osPathS (GF := GF) R dir dq J ∗ osCallPerm (GF := GF) (callKey R dir) qc ∗
      osNames (GF := GF) J N (DFrac.own q) hJ ∗ Ld hJ ∗ osNamesLend J N r (touchOk J) Ld ∗
      WalFs.tmpEnt (hJ.cur !! go!".touch") }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #dir))
  {{ (err : GoInterface), RET #err; errOrNil E err ∗ osPathS R dir dq J ∗ osCallPerm (callKey R dir) qc ∗
      ∃ hJ', osNames J N (DFrac.own q) hJ' ∗ Ld hJ' ∗ WalFs.tmpEnt (hJ'.cur !! go!".touch") ∗
        ⌜(err = interface.nil → hJ'.cur !! go!".touch" = none) ∧
          ∀ b, b ≠ go!".touch" → hJ'.cur !! b = hJ.cur !! b⌝ }}

end spec

end EtcdGrove
end Perennial
