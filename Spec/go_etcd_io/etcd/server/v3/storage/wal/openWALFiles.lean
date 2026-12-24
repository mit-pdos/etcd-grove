/-
`openWALFiles(lg, dirpath, names, nameIndex, write)` (S/wal.go:461-497): opens each of
`names[nameIndex:]` in `dirpath` (write mode: `fileutil.TryLockFile(p, O_RDWR, 0600)`; read mode:
`os.OpenFile(p, O_RDONLY, 0600)`) and wraps it in a `fileutil.FileReader`; on an error closes what
it opened (`closeAll`). At the file-system level, over a fraction of a claim on names `N` of the
directory holding each name as a file (`is`: their inodes, in order; `d` fits (`PathFits`) and each name
is at most 255 bytes: `filepath.Join`'s bound, and `closeAll`'s message bound, `wal.closeMsgMax`, on the
paths the closer closes; since 2026-11-24, `< 2^60` before): on success the readers, the
locks (nil in read mode) and each file opened (`walOpenedFile`, fd whole, offset 0); on an error an
error `fmt.Errorf` may wrap, in read mode one on which `errors.Is` returns for every pointer target
(`errIsTerm`; 2026-11-14, `wal-vsnap4`: `ValidSnapshotEntries`' retry test) and the witness of the open that
failed (`os.OpenFile`'s: the file system can fail on that path, or the path does not fit; hNS H7 N1-d). On success also the closer (`wal.walCloser`, `CloseDefs.lean`; since
2026-11-14, `wal-vsnap2`, ledger "`openWALFiles.spec` ... the closer not specified"): not nil, and its
call closes each reader's file given back closable (`wal.walClosable`); write mode drops it. Lean-first; proved
(`Proof/go_etcd_io/etcd/server/v3/storage/wal/openWALFiles.lean`).
W5 of `notes/wal-fsext-plan.md`.
-/
module

public import Spec.errors.ErrReadable
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CloseDefs
public import Spec.fmt.ErrorfErrs
public import Spec.fmt.ErrorfErrsNot

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs WalEnc WalFs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.openWALFiles.spec : Prop :=
  ∀ (lg : Loc) (d : GoString) (sl : GoSlice) (names : List GoString) (dqs : DFrac) (k : w64)
    (write : Bool) (is : List Ino) (R : Roots) (j : Ino) (dq : DFrac) (qc : Qp) (N : NameSet)
    (dqn : DFrac) (h : NamesH),
  0 ≤ sint.Z k → sint.nat k ≤ names.length → (names.drop (sint.nat k)).length = is.length →
  PathFits d →
  (∀ (m : Nat) (b : GoString) (i : Ino), (names.drop (sint.nat k))[m]? = some b → is[m]? = some i →
    N.Mem b ∧ NameOk b ∧ b.length ≤ 255 ∧ h.cur !! b = some (.file i)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      osInv (GF := GF) ∗ osSharedInv (GF := GF) R ∗ osPathS (GF := GF) R d dq j ∗
      osCallPerm (GF := GF) (callKey R d) qc ∗ osNames (GF := GF) j N dqn h ∗ sl ↦*{dqs} names }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.openWALFiles))
      (Val #lg)) (Val #d)) (Val #sl)) (Val #k)) (Val #write))
  {{ (rsl lsl : GoSlice) (cl : GoFunc) (err : GoInterface),
      RET (PairV (PairV (PairV #rsl #lsl) #cl) #err);
      osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j N dqn h ∗ sl ↦*{dqs} names ∗
      ((∃ (frs : List GoInterfaceOk) (lfs : List Loc),
          ⌜err = interface.nil ∧ frs.length = is.length ∧ lfs.length = is.length⌝ ∗
          rsl ↦* frs.map GoInterface.ok ∗ ownSliceCap GoInterface rsl (DFrac.own 1) ∗
          lsl ↦* lfs ∗ ownSliceCap Loc lsl (DFrac.own 1) ∗
          ([∗list] m ↦ i ∈ is, walOpenedFile write d ((names.drop (sint.nat k)).getD m [])
            i (frs.getD m ⟨go.GoType.PointerType go.string, #()⟩) (lfs.getD m null)) ∗
          wal.walCloser write frs lfs cl) ∨
       ∃ e : GoInterfaceOk, ⌜err = GoInterface.ok e⌝ ∗ errOk e ∗
         (⌜write = true⌝ ∨ errIsTerm (GoInterface.ok e) ∗
           ⌜∃ b ∈ names.drop (sint.nat k), ¬ (FsNoErrOn (· = child d b) ∧ PathFits (child d b))⌝)) }}

/-- `spec`, and a program can read the error (`errReadable`; p2-su-err, 2026-12-24). -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.openWALFiles.specRd : Prop :=
  ∀ (lg : Loc) (d : GoString) (sl : GoSlice) (names : List GoString) (dqs : DFrac) (k : w64)
    (write : Bool) (is : List Ino) (R : Roots) (j : Ino) (dq : DFrac) (qc : Qp) (N : NameSet)
    (dqn : DFrac) (h : NamesH),
  0 ≤ sint.Z k → sint.nat k ≤ names.length → (names.drop (sint.nat k)).length = is.length →
  PathFits d →
  (∀ (m : Nat) (b : GoString) (i : Ino), (names.drop (sint.nat k))[m]? = some b → is[m]? = some i →
    N.Mem b ∧ NameOk b ∧ b.length ≤ 255 ∧ h.cur !! b = some (.file i)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      osInv (GF := GF) ∗ osSharedInv (GF := GF) R ∗ osPathS (GF := GF) R d dq j ∗
      osCallPerm (GF := GF) (callKey R d) qc ∗ osNames (GF := GF) j N dqn h ∗ sl ↦*{dqs} names }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.openWALFiles))
      (Val #lg)) (Val #d)) (Val #sl)) (Val #k)) (Val #write))
  {{ (rsl lsl : GoSlice) (cl : GoFunc) (err : GoInterface),
      RET (PairV (PairV (PairV #rsl #lsl) #cl) #err);
      osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j N dqn h ∗ sl ↦*{dqs} names ∗
      ((∃ (frs : List GoInterfaceOk) (lfs : List Loc),
          ⌜err = interface.nil ∧ frs.length = is.length ∧ lfs.length = is.length⌝ ∗
          rsl ↦* frs.map GoInterface.ok ∗ ownSliceCap GoInterface rsl (DFrac.own 1) ∗
          lsl ↦* lfs ∗ ownSliceCap Loc lsl (DFrac.own 1) ∗
          ([∗list] m ↦ i ∈ is, walOpenedFile write d ((names.drop (sint.nat k)).getD m [])
            i (frs.getD m ⟨go.GoType.PointerType go.string, #()⟩) (lfs.getD m null)) ∗
          wal.walCloser write frs lfs cl) ∨
       ∃ e : GoInterfaceOk, ⌜err = GoInterface.ok e⌝ ∗ errOk e ∗
         (⌜write = true⌝ ∨ errIsTerm (GoInterface.ok e) ∗ errReadable (GoInterface.ok e) ∗
           ⌜∃ b ∈ names.drop (sint.nat k), ¬ (FsNoErrOn (· = child d b) ∧ PathFits (child d b))⌝)) }}

end spec

end EtcdGrove
end Perennial
