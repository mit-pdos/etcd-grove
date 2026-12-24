/-
`fileutil.TouchDirAll(lg, d)` over `fsExt` (W4/W13 of `notes/wal-fsext-plan.md`), one spec for an absent name and an
existing directory (hNS H7, N2; `specExisting`, until then in `TouchDirAllExisting.lean`, folded in). FU/ =
`client/pkg/fileutil/fileutil.go` at the pin (F-N2: the parent's fsync in both branches). Go: `Exist(d)` (`Stat`); if
it answers `true`, `CheckDirPermission` (a warning only) and `syncDir` of `d`'s parent (above the roots when `d` is a
root: `osAboveInv`); if `false`, the climb collecting the directories `Exist` misses (past the root, `Stat` above it),
`MkdirAll(d)` and `syncDir` of each collected directory's parent (outermost first; `d`'s parent last); then the probe
`d/.touch` (`IsDirWriteable`). Proved in `Proof/go_etcd_io/etcd/client/pkg/v3/fileutil/TouchDirAll.lean`. Lean-first.
-/
module

public import Spec.errors.ErrPred
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.TmpDir
public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.fileutil
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import Spec.go_uber_org.zap.Defs
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable
public import GooseLang.Ext.Fs.NoErrRemoveSteps

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs WalFs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

/-- Where `TouchDirAll(lg, d)` starts: `d` the absent name `name` of the directory `jp` at `parent` (a `mkdir`, then
the probe in the new directory), or the existing directory `J` (the probe only), with a log bound `nl` the parent's
`syncDir` commits (#92 item 7, 2026-12-10; the absent name's too, D31, #92 7611953181). -/
inductive TouchAt | absent (jp : Ino) (parent name : GoString) (nl : Nat) | dir (J : Ino) (nl : Nat)

/-- The directory whose claim the call writes first, and the path the caller holds a spine to. -/
def TouchAt.ino : TouchAt → Ino | .absent jp _ _ _ => jp | .dir J _ => J
def TouchAt.base (d : GoString) : TouchAt → GoString | .absent _ parent _ _ => parent | .dir _ _ => d

/-- What the absent name holds after an error: nothing, or a directory of files, code's half of its claim with the
lender's state and its `.touch` (`tmpSub` of `TmpDir.lean` at half). -/
def tmpSubQ (LdJ : Ino → NamesH → IProp GF) : Option Node → IProp GF
  | none => iprop(emp)
  | some (.file _) => iprop(False)
  | some (.dir J) => iprop(∃ hJ : NamesH, ⌜FilesOnly hJ.cur⌝ ∗ osNames J (.except []) (DFrac.own (1 : Qp).half) hJ ∗
      LdJ J hJ ∗ WalFs.tmpEnt (hJ.cur !! go!".touch"))

/-- **`TouchDirAll(lg, d)`** (FU/fileutil.go:49-85; see the file header for the Go walk). The caller holds a spine to
`t.base d`, its call permission (whole for a `mkdir`), code's fraction `q` of the claim `(t.ino, N)` at history `h`, and
a lender of the rest:
* `.absent jp parent name`: `d = parent/name`, `name ∈ N` absent; the lender lends the `mkdir` (`osNamesLendMk`) and the
  probe in the new directory. On success `name` holds a new directory `J`, code's half of its claim (`.touch` naming
  nothing) and the lender's state, every entry of `J` but `.touch`'s and `name`'s entry committed (`osCommitLb n`),
  and every entry the log had at the given bound `nl` (D31, #92 7611953181: FU/fileutil.go:83's `syncDir` of each
  created directory's parent commits the log's prefix). On
  an error, `name` holds nothing, or a directory of files, code's half of its claim with the lender's state and its
  `.touch` (`tmpSubQ`, the old `tmpDirH`'s `tmpSub` at half).
* `.dir J`: `.touch ∈ N`, holding nothing or a leftover probe file (`WalFs.tmpEnt`); the lender lends the probe's steps
  (`touchOk J`). On success `.touch` names nothing; on an error, nothing or the probe file; no other name changes.
  And, given a log bound `osLogLb nl`, on success, where the file system cannot fail on `d` and `d` is not a root,
  every entry the log had at `nl` committed (`osCommitLb nl`: FU/fileutil.go:61's `syncDir` of `d`'s parent; without
  those premises the call may skip it, `nonissues/etcd-fork-touchdirall-stat-error-no-parent-sync.md`; #92 item 7).
(hNS H7, N2, 2026-12-08; coordinator-E #84 7503842210: one spec, `specExisting` folded in; #84 7504721482: the one
canonical spec, every caller calls it.) A caller that owns the whole claim lends the other half to itself
(`osNamesLend_own`, a lemma of the vocabulary). (hNS H7, N2 rev. 7, option (b), #84 7505824086 item 2: `.absent`
only at `N = .only [name]`; ledger "hNS H7 N2 B1".) -/
abbrev fileutil.TouchDirAll.spec : Prop :=
  ∀ (lg : Loc) (R : Roots) (d : GoString) (t : TouchAt) (dq : DFrac) (qc : Qp) (N : NameSet) (q r : Qp)
    (h : NamesH) (Ld : NamesH → IProp GF) (LdJ : Ino → NamesH → IProp GF),
  d.length < 2 ^ 60 → q + r = 1 →
  (match t with
   | .absent _ parent name _ => d = child parent name ∧ NameOk name ∧ N = .only [name] ∧ h.cur !! name = none ∧
       ∃ qd, dq = DFrac.own qd                -- rev. 3: `MkdirAll.specS`'s spine is at `own qd`
   | .dir _ _ => N.Mem go!".touch") →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      zapLoggerOk (GF := GF) lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗
      osPathS R (t.base d) dq t.ino ∗
      osCallPerm (callKey R (t.base d)) (match t with | .absent .. => 1 | .dir _ _ => qc) ∗
      osNames t.ino N (DFrac.own q) h ∗ Ld h ∗
      (match t with
       | .absent jp _ name nl => osNamesLendMk jp N r name Ld LdJ ∗ osLogLb nl
       | .dir J nl => osNamesLend J N r (touchOk J) Ld ∗ WalFs.tmpEnt (h.cur !! go!".touch") ∗ osLogLb nl) }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg)) (Val #d))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ osPathS R (t.base d) dq t.ino ∗
      osCallPerm (callKey R (t.base d)) (match t with | .absent .. => 1 | .dir _ _ => qc) ∗
      ∃ h' : NamesH, osNames t.ino N (DFrac.own q) h' ∗ Ld h' ∗
      (match t with
       | .absent _ _ name nl =>
          (⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∗ ⌜∀ b, b ≠ name → h'.cur !! b = h.cur !! b⌝ ∗
            tmpSubQ LdJ (h'.cur !! name)) ∨
          (⌜err = interface.nil⌝ ∗ ∃ (hJ : NamesH) (J : Ino) (n : Nat),
            ⌜h'.cur !! name = some (.dir J) ∧ (∀ b, b ≠ name → h'.cur !! b = h.cur !! b) ∧ h'.next ≤ n ∧ nl ≤ n ∧
              hJ.cur = ∅ ∧ ∀ xe ∈ hJ.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes J b → xe.1 < n⌝ ∗
            osNames J (.except []) (DFrac.own (1 : Qp).half) hJ ∗ LdJ J hJ ∗ osCommitLb n)
       | .dir _ nl =>
          WalFs.tmpEnt (h'.cur !! go!".touch") ∗
          ⌜(err = interface.nil → h'.cur !! go!".touch" = none) ∧
            ∀ b, b ≠ go!".touch" → h'.cur !! b = h.cur !! b⌝ ∗
          (⌜err = interface.nil ∧ FsNoErrAt d ∧ ∀ j, (d, j) ∉ R⌝ -∗ osCommitLb nl)) }}

/-- `spec` with any predicate `E` of the error in the place of `fmtErrorOk`: at `fmtErrorOk` it is `spec`, at
`errReadable` its error is one a program can read (`Spec/errors/ErrReadable.lean`; p2-su-err). -/
abbrev fileutil.TouchDirAll.specErr (E : GoInterface → IProp GF) : Prop :=
  ∀ (lg : Loc) (R : Roots) (d : GoString) (t : TouchAt) (dq : DFrac) (qc : Qp) (N : NameSet) (q r : Qp)
    (h : NamesH) (Ld : NamesH → IProp GF) (LdJ : Ino → NamesH → IProp GF),
  d.length < 2 ^ 60 → q + r = 1 →
  (match t with
   | .absent _ parent name _ => d = child parent name ∧ NameOk name ∧ N = .only [name] ∧ h.cur !! name = none ∧
       ∃ qd, dq = DFrac.own qd                -- rev. 3: `MkdirAll.specS`'s spine is at `own qd`
   | .dir _ _ => N.Mem go!".touch") →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      zapLoggerOk (GF := GF) lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗
      osPathS R (t.base d) dq t.ino ∗
      osCallPerm (callKey R (t.base d)) (match t with | .absent .. => 1 | .dir _ _ => qc) ∗
      osNames t.ino N (DFrac.own q) h ∗ Ld h ∗
      (match t with
       | .absent jp _ name nl => osNamesLendMk jp N r name Ld LdJ ∗ osLogLb nl
       | .dir J nl => osNamesLend J N r (touchOk J) Ld ∗ WalFs.tmpEnt (h.cur !! go!".touch") ∗ osLogLb nl) }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg)) (Val #d))
  {{ (err : GoInterface), RET #err; errOrNil E err ∗ osPathS R (t.base d) dq t.ino ∗
      osCallPerm (callKey R (t.base d)) (match t with | .absent .. => 1 | .dir _ _ => qc) ∗
      ∃ h' : NamesH, osNames t.ino N (DFrac.own q) h' ∗ Ld h' ∗
      (match t with
       | .absent _ _ name nl =>
          (⌜err ≠ interface.nil⌝ ∗ E err ∗ ⌜∀ b, b ≠ name → h'.cur !! b = h.cur !! b⌝ ∗
            tmpSubQ LdJ (h'.cur !! name)) ∨
          (⌜err = interface.nil⌝ ∗ ∃ (hJ : NamesH) (J : Ino) (n : Nat),
            ⌜h'.cur !! name = some (.dir J) ∧ (∀ b, b ≠ name → h'.cur !! b = h.cur !! b) ∧ h'.next ≤ n ∧ nl ≤ n ∧
              hJ.cur = ∅ ∧ ∀ xe ∈ hJ.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes J b → xe.1 < n⌝ ∗
            osNames J (.except []) (DFrac.own (1 : Qp).half) hJ ∗ LdJ J hJ ∗ osCommitLb n)
       | .dir _ nl =>
          WalFs.tmpEnt (h'.cur !! go!".touch") ∗
          ⌜(err = interface.nil → h'.cur !! go!".touch" = none) ∧
            ∀ b, b ≠ go!".touch" → h'.cur !! b = h.cur !! b⌝ ∗
          (⌜err = interface.nil ∧ FsNoErrAt d ∧ ∀ j, (d, j) ∉ R⌝ -∗ osCommitLb nl)) }}

end spec

end EtcdGrove
end Perennial
