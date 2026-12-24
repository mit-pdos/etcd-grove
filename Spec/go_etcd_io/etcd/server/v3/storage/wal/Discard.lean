/-
`wal.Discard` over `fsExt` (P6b, mit-pdos/etcd-grove#50; fork `goose-lean-fmt1c-discardfix` @ `251a430ce`,
`server/storage/wal/unsaved.go:93`): `RemoveAll(dir.tmp)`, `Rename(dir, dir.tmp)`, `syncDir(Dir(dir))`, then a log
line. Ledger `notes/specs-only/ledger.md`, 2026-11-25, "wal.Discard". Proved in
`Proof/go_etcd_io/etcd/server/v3/storage/wal/Discard.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.storage.WalDisk
public import GeneratedProof.go_etcd_io.etcd.server.v3.storage.wal
public import Spec.go_uber_org.zap.Defs
public import Proof.os.SharedAuX
public import Spec.fmt.ErrorOk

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

/-- **`Discard(lg, dir)`** (unsaved.go:93-116): removes `dir.tmp` (`os.RemoveAll`), renames the WAL's
directory onto it (`os.Rename(dir, dir.tmp)`) and fsyncs the parent (`syncDir(filepath.Dir(dir))`), so that a
WAL whose first `Save` never completed goes away atomically across a crash; it does not read the WAL (the
caller found it unsaved with `Unsaved` and removed the backend first: `bootstrap.go:91-101`).

Two updates, since the client's view changes twice (ledger 2026-11-25, "wal.DiscardUnsaved" and "wal.Discard"):
* `AU₁`, at the rename's commit: the WAL at `dir`, incarnation `ic`, becomes **unnamed** at incarnation
  `ic + 1` (between the rename and the fsync a crash may keep it or lose it, so every `walNamed dir ic` is
  retired); its post holds `□ (walCleanI dir ic -∗ walCleanI dir (ic + 1))` (beside the disk, so that a
  client serving it from an invariant has it at the commit: F2′, coordinator-E #84 7544113385): a clean WAL stays
  clean, the layout unchanged by the rename (hNS H7, N8 rev. 8, F2; ledger "hNS H7 N8 rev. 8 (F2)"), and no
  premise asks the caller for `walCleanI dir ic`, since `bootstrap` discards an unsaved WAL that may hold a
  torn first `Save` (ledger 2026-12-09, "#92 H7-walarm: `wal.Discard.spec` without the clean premise");
* `AU₂`, at the parent's fsync: no WAL at `dir`, incarnation `ic + 2` (a re-`Create`'s facts are of a new
  incarnation). Crash-aware (hNS H7, N8 rev. 7, coordinator-E #84 7505836826 item 7): built given the generation's
  `notCrashed`, which its commit gives back, as `Exist`'s and `Unsaved`'s, since it commits at a ghost step after the
  fsync, where the token is held; a client whose state rests on a crash-aware invariant (the server's keep slot)
  opens it inside. A plain update gives one (`au_frameComm`). (#92 R1 correction, prototype; supersedes ledger "hNS H7
  N6/N8 rev. 7"'s plain `AU₁`) `AU₁` is an `osAUncX`: it commits at the rename's `os` step, and its opening, inside the
  step's, borrows the token and returns it at once, so a client serves it from a crash-aware invariant opened there; a
  plain `AU` is one (`au_osAUncX`).

The caller holds the lock token (`walUnlockedTok`: no handle open) and the area's resources, as `Create`;
`Rename` cannot fail under the premise (`FsNoErrOn` on `dir`, `dir.tmp`, the area); `RemoveAll` and the fsync
can. Post: `nil` with both results, the token and `walAreaRes` back (the area's claim now covers the old WAL's
name); an error from `RemoveAll` with nothing committed, both updates, the token and `walAreaRes` back (ledger
2026-11-25, "wal.Discard's post had no arm for a failed `RemoveAll(dir.tmp)`"); an error from the fsync with
`AU₁`'s result and `AU₂` unconsumed, the token and `walAreaRes` lost (the WAL left unnamed at `dir.tmp`, as
`Create`'s failed arm leaves its WAL). Both errors are `fmtErrorOk` (ledger 2026-12-09, "#92 H7-discard2: `wal.Discard.spec`'s
error arms say nothing of `err`"): `bootstrap` formats them. (hNS H7, N8 rev. 9, G-D2, coordinator-E #84 7549400583; ledger "hNS H7 N8 rev. 9")
`AU₂` is given `AU₁`'s result `Q₁ d`, as `Create.specSrv`'s end update is given its `Q1`: a client serving `AU₂` from an
invariant learns from `Q₁` that `AU₁` has committed; on success `Q₁` goes into `AU₂`, on the fsync's error both come
back. -/
abbrev wal.Discard.spec (Mr : WalMarshal) : Prop :=
  ∀ (lg : Loc) (R : Roots) (jr : Ino) (r dir nm : GoString) (qp : Qp) (ic : Nat)
    (Q₁ : WalDur → IProp GF) (Q₂ : IProp GF),
  InArea r dir nm → NameOk nm → dir.length < 2 ^ 59 → cleanAbsPath r →
  FsNoErrOn (fun p => p = dir ∨ p = dir ++ go!".tmp" ∨ p = r) ∧ PathFits (dir ++ go!".tmp") ∧ PathFits dir →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      WalFs.walAreaOk walCodec Mr R jr r ∗ WalFs.dirDurable r ∗ osPathS R r (DFrac.own qp) jr ∗
      walAreaRes jr ∗ osCallPerm (callKey R r) 1 ∗ WalFs.walUnlockedTok ∗
      osAUncX (L := hG.goose_localGS) (fun d : WalDur => WalFs.walDiskAtI dir ic d)
        (fun d (_ : Unit) => iprop(WalFs.walDiskAtI dir (ic + 1) { d with named := false } ∗
          □ (WalFs.walCleanI dir ic -∗ WalFs.walCleanI dir (ic + 1))))
        (fun d _ => Q₁ d) walAuMask ∗
      (∀ d : WalDur, Q₁ d -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ d' : WalDur, WalFs.walDiskAtI dir (ic + 1) d' }> @ walAuMask, ∅
          <{ WalFs.walAbsentI dir (ic + 2), COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q₂ }>) }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Discard)) (Val #lg)) (Val #dir))
  {{ (err : GoInterface), RET #err;
      osPathS R r (DFrac.own qp) jr ∗ osCallPerm (callKey R r) 1 ∗
      ((⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∗ walAreaRes jr ∗ WalFs.walUnlockedTok ∗
          osAUncX (L := hG.goose_localGS) (fun d : WalDur => WalFs.walDiskAtI dir ic d)
            (fun d (_ : Unit) => iprop(WalFs.walDiskAtI dir (ic + 1) { d with named := false } ∗
              □ (WalFs.walCleanI dir ic -∗ WalFs.walCleanI dir (ic + 1))))
            (fun d _ => Q₁ d) walAuMask ∗
          (∀ d : WalDur, Q₁ d -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
            AU <{ ∃∃ d' : WalDur, WalFs.walDiskAtI dir (ic + 1) d' }> @ walAuMask, ∅
              <{ WalFs.walAbsentI dir (ic + 2), COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q₂ }>)) ∨
        (⌜err = interface.nil⌝ ∗ walAreaRes jr ∗ WalFs.walUnlockedTok ∗ Q₂) ∨
        (⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∗ ∃ d : WalDur, Q₁ d ∗
          (Q₁ d -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
            AU <{ ∃∃ d' : WalDur, WalFs.walDiskAtI dir (ic + 1) d' }> @ walAuMask, ∅
              <{ WalFs.walAbsentI dir (ic + 2), COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q₂ }>))) }}

/-- `spec` with `E` of the error (p2-su-err): at `fmtErrorOk` it is `spec`. -/
abbrev wal.Discard.specErr (E : GoInterface → IProp GF) (Mr : WalMarshal) : Prop :=
  ∀ (lg : Loc) (R : Roots) (jr : Ino) (r dir nm : GoString) (qp : Qp) (ic : Nat)
    (Q₁ : WalDur → IProp GF) (Q₂ : IProp GF),
  InArea r dir nm → NameOk nm → dir.length < 2 ^ 59 → cleanAbsPath r →
  FsNoErrOn (fun p => p = dir ∨ p = dir ++ go!".tmp" ∨ p = r) ∧ PathFits (dir ++ go!".tmp") ∧ PathFits dir →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      WalFs.walAreaOk walCodec Mr R jr r ∗ WalFs.dirDurable r ∗ osPathS R r (DFrac.own qp) jr ∗
      walAreaRes jr ∗ osCallPerm (callKey R r) 1 ∗ WalFs.walUnlockedTok ∗
      osAUncX (L := hG.goose_localGS) (fun d : WalDur => WalFs.walDiskAtI dir ic d)
        (fun d (_ : Unit) => iprop(WalFs.walDiskAtI dir (ic + 1) { d with named := false } ∗
          □ (WalFs.walCleanI dir ic -∗ WalFs.walCleanI dir (ic + 1))))
        (fun d _ => Q₁ d) walAuMask ∗
      (∀ d : WalDur, Q₁ d -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ d' : WalDur, WalFs.walDiskAtI dir (ic + 1) d' }> @ walAuMask, ∅
          <{ WalFs.walAbsentI dir (ic + 2), COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q₂ }>) }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Discard)) (Val #lg)) (Val #dir))
  {{ (err : GoInterface), RET #err;
      osPathS R r (DFrac.own qp) jr ∗ osCallPerm (callKey R r) 1 ∗
      ((⌜err ≠ interface.nil⌝ ∗ E err ∗ walAreaRes jr ∗ WalFs.walUnlockedTok ∗
          osAUncX (L := hG.goose_localGS) (fun d : WalDur => WalFs.walDiskAtI dir ic d)
            (fun d (_ : Unit) => iprop(WalFs.walDiskAtI dir (ic + 1) { d with named := false } ∗
              □ (WalFs.walCleanI dir ic -∗ WalFs.walCleanI dir (ic + 1))))
            (fun d _ => Q₁ d) walAuMask ∗
          (∀ d : WalDur, Q₁ d -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
            AU <{ ∃∃ d' : WalDur, WalFs.walDiskAtI dir (ic + 1) d' }> @ walAuMask, ∅
              <{ WalFs.walAbsentI dir (ic + 2), COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q₂ }>)) ∨
        (⌜err = interface.nil⌝ ∗ walAreaRes jr ∗ WalFs.walUnlockedTok ∗ Q₂) ∨
        (⌜err ≠ interface.nil⌝ ∗ E err ∗ ∃ d : WalDur, Q₁ d ∗
          (Q₁ d -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
            AU <{ ∃∃ d' : WalDur, WalFs.walDiskAtI dir (ic + 1) d' }> @ walAuMask, ∅
              <{ WalFs.walAbsentI dir (ic + 2), COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q₂ }>))) }}

end spec

end EtcdGrove
end Perennial
