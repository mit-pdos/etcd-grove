/-
`wal.Unsaved` over `fsExt` (P6 of `notes/etcd-dist-d6.md` §10, item 3; fork `goose-lean-fmt1c-tornsave`,
`server/storage/wal/unsaved.go:36`), with `ValidSnapshotEntries`' binders (the same directory read the same
way: `readWALNames`, every segment opened read-only from the first, decoded to the end). Proved in
`Proof/go_etcd_io/etcd/server/v3/storage/wal/Unsaved.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.UnsavedDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.storage.WalDisk
public import GeneratedProof.go_etcd_io.etcd.server.v3.storage.wal
public import Spec.go_uber_org.zap.Defs
public import GooseLang.Ext.Fs.PathFitsLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs WalEnc WalFs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`Unsaved(lg, dir)`** (unsaved.go:36-94): reads the WAL's names (`readWALNames`), checks that the
first is sequence 0 and index 0 and the sequence numbers consecutive (`isValidSeq`), opens every segment
read-only from the first (`openWALFiles`) and decodes them to the end (`io.EOF` and
`io.ErrUnexpectedEOF` both accepted), returning `false` at a state record, a snapshot record above index
0, or a record after an entry record, and an error at a CRC mismatch or an unknown record type.

`true` (with `nil`) only when there is a WAL at `dir` (`o = some d`) whose history is **blank**
(`walBlank`: every operation a `Save` of no entries and the empty hard state, or a `SaveSnapshot` at
index 0); a blank history's every crash image is blank too (`walBlank_take`). Of `false` or an error
the caller (`bootstrap`, which calls `Discard` only on `true`, and then keeps the WAL) learns one thing
(hNS H7 N1, option 1): given the incarnation's clean token (`cl`, `walCleanI dir ic`), a WAL `Create`
wrote and no `Save` touched (empty history, nothing cut or purged) answers `(true, nil)` unless the file
system failed on `dir` or below it: its one segment `0-0` holds `Create`'s three records then zeros, which
the reader reads to `io.EOF` (or `io.ErrUnexpectedEOF`, fewer zeros than a length word). Callers that have
no token pass `cl := false`. Without the token (F12 (D1), 2026-12-10), such a WAL answers `(true, nil)` unless
the file system failed, or the incarnation's tail is recorded torn (`walTornI dir ic`: a `Type`-0 record) or hard
(`walDecStopI dir ic`: the reader of the last segment, after `Create`'s records, ends at an error `errors.Is` does
not take for `io.ErrUnexpectedEOF`); `Unsaved` accepts every other stop (`io.EOF`, `io.ErrUnexpectedEOF`).

*U1* (ledger 2026-12-09, "hNS H7 vse-wo"; the fork's `200aead`, `nonissues/etcd-fork-unsaved-crc-after-entries.md`):
without the token, on such a WAL `(false, nil)` comes only from a torn tail, which the incarnation records
(`walTornI dir ic`, persistent): there the reader reads `Create`'s records and a pending run of entry records, so
none of `false`'s arms (a state or drop record, a snapshot above index 0, a record the reader accepts after an
entry record) can occur. An error (`err ≠ nil`) is not covered.

As `ValidSnapshotEntries.spec`: the caller holds the lock token (`walUnlockedTok`, framed), so no
handle is open and the segments do not change while they are read; logically atomic, committed
unchanged at the pin (no step changes the state). -/
abbrev wal.Unsaved.spec (Mr : WalMarshal) : Prop :=
  ∀ (lg : Loc) (R : Roots) (jr : Ino) (r dir nm : GoString) (qp : Qp) (Q : Option WalDur → IProp GF) (ic : Nat)
    (cl : Bool),
  InArea r dir nm → NameOk nm → cleanAbsPath r → Fs.DirFits dir →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      WalFs.walAreaOk walCodec Mr R jr r ∗ osPathS R r (DFrac.own qp) jr ∗ walAreaRes jr ∗
      osCallPerm (callKey R r) 1 ∗ WalFs.walUnlockedTok ∗
      (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ o : Option WalDur, WalFs.walDirIsI dir ic o }> @ walAuMask, ∅
        <{ WalFs.walDirIsI dir ic o, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q o }>) ∗
      (if cl then WalFs.walCleanI dir ic else emp) }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #lg)) (Val #dir))
  {{ (b : Bool) (err : GoInterface), RET (PairV #b #err);
      osPathS R r (DFrac.own qp) jr ∗ walAreaRes jr ∗ osCallPerm (callKey R r) 1 ∗ WalFs.walUnlockedTok ∗
      ∃ o : Option WalDur, Q o ∗
      ⌜b = true → err = GoInterface.nil ∧ ∃ d : WalDur, o = some d ∧ walBlank (d.H.map WalOpG.toM)⌝ ∗
      -- (hNS H7 N1, option 1) a WAL `Create` wrote and no `Save` wrote a record to (ledger 2026-12-11), at a clean incarnation: `(true, nil)`,
      -- unless the file system failed on the directory
      ⌜cl = true → (∃ d : WalDur, o = some d ∧ walNzH d.H = [] ∧ d.cut = 0 ∧ d.pur = 0) →
        (b = true ∧ err = GoInterface.nil) ∨ ¬ FsNoErrOn (fun p => p = dir ∨ IsUnder dir p)⌝ ∗
      -- (F12 (D1)) the same WAL at any incarnation: `(true, nil)`, unless its tail meets a `Type`-0 record
      -- (`walTornI`), its reader ends at a hard stop (`walDecStopI`), or the file system failed on the directory
      (⌜¬ ((b = false ∨ err ≠ GoInterface.nil) ∧ ∃ d : WalDur, o = some d ∧ walNzH d.H = [] ∧ d.cut = 0 ∧ d.pur = 0)⌝ ∨
        WalFs.walTornI dir ic ∨ WalFs.walDecStopI dir ic ∨ ⌜¬ FsNoErrOn (fun p => p = dir ∨ IsUnder dir p)⌝) ∗
      -- (U1, ledger 2026-12-09 "hNS H7 vse-wo") `(false, nil)` on a WAL `Create` wrote and no `Save` touched only
      -- at an incarnation recorded torn
      (⌜b = false → err = GoInterface.nil → (∃ d : WalDur, o = some d ∧ walNzH d.H = [] ∧ d.cut = 0 ∧ d.pur = 0) →
        False⌝ ∨ WalFs.walTornI dir ic) }}

end spec

end EtcdGrove
end Perennial
