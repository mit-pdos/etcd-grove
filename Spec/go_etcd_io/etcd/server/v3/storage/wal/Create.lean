/-
`wal.Create(lg, dir, md)` over `fsExt` (W4 of `notes/wal-fsext-plan.md`; the main tree's axiom
`Spec/go_etcd_io/etcd/server/v3/storage/wal/Create.lean` restated with the binder changes of plan §3,
its error arms made honest). S/ = `server/storage/wal/` at the pin with the local fork patches
(`notes/wal-fsext-fork/`: F-N1, `dir.tmp` fsynced before the rename; `cleanupWAL` returns its error).
To be proved in `Proof/go_etcd_io/etcd/server/v3/storage/wal/Create.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateFree
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateOpen
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateSnap
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateU
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Handle
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PkgInit
public import GeneratedProof.go_etcd_io.etcd.server.v3.storage.wal
public import Spec.go_uber_org.zap.Defs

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
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]

/-- **`Create(lg, dir, md)`** (S/wal.go:102-262): a fresh WAL with metadata `md` (a non-nil slice:
its record's `Data`) in `dir = r/nm`, a WAL directory of the area `r` (the directory `jr`, durable).

`nm` is a name (`NameOk`: no NUL byte, beyond `walNameOk`; the system calls on `dir` need it), the
metadata shorter than `2^41` (the handle `walOpenWF` keeps that bound; ledger, 2026-11-14) and not empty
(a handle's metadata slice is then non-nil whatever it is read back as: `cut` writes it as a record's
present data; ledger 2026-11-14, "an empty metadata read back as `nil`"; the server's is a marshalled
`etcdserverpb.Metadata`, never empty), and
`dir` shorter than `2^59` (`filepath.Join`'s and `CreateDirAll`'s bounds, on `dir.tmp`'s paths). The
client's marshaller encodes `Create`'s initial snapshot object as protobuf-go does (`WalMarshalCreateOk`,
`CreateSnap.lean`: the fresh WAL's `Mr.snap0`; ledger, 2026-11-14).

*Package initialization*: `isPkgInit wal` (`PkgInit.lean`: `SegmentSizeBytes`, the metrics `Create`
observes, the CRC table its encoder takes).

*Resources.* The area's invariants (`walAreaOk`), a fraction of the spine to the area, the program's
part of the area (`walAreaRes`: from it `Create` takes the claims on `nm`, `nm.tmp` and a cleanup's
`nm.broken.*`, all given back), the **whole call permission** (`osCallPerm 1`: `Create` renames a
directory, which `fsExt` allows only with no other call in flight, and `mkdir`s, a directory
operation; I2's deviation 1), the generation's lock token, and the rename's update from **any view `o`
of `dir`** the client has (`Pv o`: what it knows of it): (hNS H7, N6) any `U` that yields `walCreateU dir md
Pv Q1 U` (`CreateU.lean`: the update's accessor, whose abort gives `U` back; given back as `U` by the error arms that
commit nothing), and the end update
`walCreateEnd dir md Q1 Q2`. `Create` commits only when the real state has no WAL in `dir`, whatever the view: its
`Exist(dir)` answers `false` (the lock token held, every present WAL's name is registered and its
directory there holds a segment, so `Exist` finds a `.wal` name), and the name stays unregistered until the
commit (the program holds its registration half, `walSplitFrag`); the view is below the real state
(`walOptLe`), so it is `none` at the commit. A client after `Exist`'s `false` (`Pv := wal.ExistFalseOk`,
the WAL tester's `Boot`) and one that knows `walAbsent dir` (`Pv o := o = none`) are both instances.
(Until 2026-11-15 the update was from `walAbsent dir` only: `notes/specs-only/ledger.md`, "the update
from `walAbsent` only"; `notes/wal-units/fresh.md`.)

*The premise* that the file system does not fail on `dir`, `dir.tmp` and the area `r`, and that `dir`
and `dir.tmp` fit (`FsNoErrOn (fun p => p = dir ∨ p = dir ++ ".tmp" ∨ p = r) ∧ PathFits …`, as `cut`'s
and `Save`'s `walCov Sio → DirFits dir ∧ …`) makes the rename of `nm.tmp` onto `nm` succeed, so
`renameWAL`'s retry (`renameWALUnlock`) is never reached (ledger 2026-11-21: that retry's spec was false as
stated), and makes `Exist(dir.tmp)` and `RemoveAll(dir.tmp)` exact: `CreateDirAll` then only meets an absent
`dir.tmp`, whatever a crash left there (ledger 2026-11-22).

*The commits.* (hNS H7, N6) The rename's update (`walCreateU`; (#92 R1 correction, prototype, superseding ledger "hNS H7 N6/N8 rev. 7"'s
plain update) in `osAUncX`'s shape: its opening, inside the rename's `os` step, borrows `notCrashed` and returns it;
a plain `AU` gives one, `walCreateU_of_au`) commits at
the step of the rename of `nm.tmp` onto `nm` (`renameWAL`'s), to `walDurFresh md` (`named = false`), the
incarnation `i` the client's view has (`∃∃ i`), and the incarnation recorded clean (`walCleanI dir i`, minted at
the commit), giving `Q1 i`. The end update (`walCreateEnd`, crash-aware) commits at a ghost step after
`pdir.Close`'s success (`dirCloser()`, `wal.go:279-283`), the last step that can fail, at `i` and the handle `w`,
giving `Q2 i w`. Before it, `nm.tmp` holds the first
segment, its records (`saveCrc`, the metadata, the empty snapshot) fdatasynced and `nm.tmp` fsynced
(F-N1), so every crash after the rename decodes to the fresh WAL or (the rename lost) finds `nm`
absent: the fresh WAL's `CrashOk`. The parent's fsync after it commits the rename (`osCommitLb`):
`walNamed dir i`.
In both arms after the commit, the incarnation is recorded clean (`walCleanI dir i`, `hNT`, ledger 2026-12-05): the
fresh layout's tail is zeroed, so no torn record of `(dir, i)` can follow.

*The incarnation* `i` (P6b, `notes/wal-p6b-design.md`): the incarnation of `dir` the client's view has
(`walDirIsI dir i o`), chosen at the rename's commit (hNS H7, N6); the facts of the posts are of it.

*Success*: the end update's `Q2 i w`, the open WAL (the client handle `walOpenWF P Mr`, as `Save`'s and
`ReadAll`'s, at the view's incarnation `i`, `walOpenWFI`: it holds the lock token, the record of what the handle holds out, the tails' authority half,
the metadata, and half the call permission: a quarter its own, a quarter the file pipeline's, started by
`renameWAL`), its named entry, its history's empty prefix written and synced, the purge right, and the
other half of the call permission, the client's while the WAL is open (`Close` returns the handle's).
(Until 2026-11-14 the ghost-only `walOpenW` and half the call permission, then no permission back:
`notes/specs-only/ledger.md`, "the client keeps no call permission while a WAL is open".)

*An error before the rename* (`Exist` true, `RemoveAll`, `CreateDirAll`, the segment's creation and
writes, `dir.tmp`'s fsync, or a rename that failed with no effect): nothing committed; the token, the
updates (`U` and `walCreateEnd`) and the whole permission back.

*An error after the rename* (`renameWAL`'s `OpenDir`, the
parent's `OpenDir`/fsync/close, then `cleanupWAL`): the rename's update committed (`Q1 i`), the end update
back unused; the WAL is fresh and
unnamed, its directory at `dir` or moved aside to `dir.broken.*` by the cleanup (whose rename is not
fsynced, so a crash may bring it back: no later state can be promised). The handle, the token and half
of the permission (the handle's quarter and the pipeline's, perhaps still in flight) are lost. Plan §5 Q4's option (a) (a second,
cleanup update to `walAbsent dir` committed at the cleanup's rename) is not provable: that rename is
never made durable, and a crash keeping `nm` would contradict the committed absence; see the W4
implementation log.

*Two instances* (#85 A6.1, `free`): `free = false` is the text above, the name in any state
(`walAreaRes`). `free = true` is the caller that knows the name is free (`walAreaResFree`, what
`Exist(dir)`'s `false` leaves: bootstrap's `bootstrapNewWAL`): the same triple, and every error now
carries why it happened, `¬ FsNoErr` (a filesystem error the model lets happen) or, for the two calls
whose model does not yet say so (the leftover `RemoveAll` at S/wal.go:139 and `CreateDirAll` at :143,
`models/os/model.go:782-859` and `:340-346`), the failure of the named open law `wal.Create.rmTmpLaw` /
`wal.Create.cdaLaw` (`Proof/.../wal/CreateOpen.lean`). -/
abbrev wal.Create.spec (P : WalPbIn GF) (Mr : WalMarshal) : Prop :=
  ∀ (free : Bool), match free with
  -- the name in any state (`walAreaRes`)
  | false =>
    ∀ (lg : Loc) (R : Roots) (jr : Ino) (r dir nm : GoString) (mp : GoSlice) (md : List w8) (qp : Qp)
      (U : IProp GF) (Q1 : Nat → IProp GF) (Q2 : Nat → Loc → IProp GF) (Pv : Option WalDur → Prop),
    InArea r dir nm → NameOk nm → dir.length < 2 ^ 59 → cleanAbsPath r → mp ≠ slice.nil →
    md.length < 2 ^ 41 → md ≠ [] → WalMarshalCreateOk Mr →
    FsNoErrOn (fun p => p = dir ∨ p = dir ++ go!".tmp" ∨ p = r) ∧ PathFits (dir ++ go!".tmp") ∧ PathFits dir →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        mp ↦*□ md ∗ WalFs.walAreaOk walCodec Mr R jr r ∗ WalFs.dirDurable r ∗ osPathS R r (DFrac.own qp) jr ∗
        walAreaRes jr ∗ osCallPerm (callKey R r) 1 ∗ WalFs.walUnlockedTok ∗
        U ∗ □ (U -∗ walCreateU dir md Pv Q1 U) ∗ walCreateEnd dir md Q1 Q2 }}
      (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Create)) (Val #lg)) (Val #dir))
        (Val #mp))
    {{ (w : Loc) (err : GoInterface), RET (PairV #w #err);
        osPathS R r (DFrac.own qp) jr ∗ walAreaRes jr ∗
        ((⌜err = interface.nil⌝ ∗ ∃ i, Q2 i w ∗ walOpenWFI P Mr w dir i ∗ WalFs.walNamed dir i ∗
            WalFs.walLenLb w dir i 0 ∗ WalFs.walSyncedLb dir i 0 ∗ WalFs.walPurgeW w dir ∗
            osCallPerm (callKey R r) (1 : Qp).half ∗ WalFs.walCleanI dir i) ∨
          -- before the rename: the rename update back as given (`U`), and the end update
          (⌜err ≠ interface.nil⌝ ∗ osCallPerm (callKey R r) 1 ∗ WalFs.walUnlockedTok ∗
            U ∗ walCreateEnd dir md Q1 Q2) ∨
          -- after the rename, `Close` failed or not reached: the end update back, unused
          (⌜err ≠ interface.nil⌝ ∗ ∃ i, Q1 i ∗ walCreateEnd dir md Q1 Q2 ∗
            osCallPerm (callKey R r) (1 : Qp).half ∗ WalFs.walCleanI dir i)) }}
  -- (#85 A6.1) the name free (`walAreaResFree`: what `Exist(dir)`'s `false` leaves); every error witnessed
  | true =>
    ∀ (lg : Loc) (R : Roots) (jr : Ino) (r dir nm : GoString) (mp : GoSlice) (md : List w8) (qp : Qp)
      (U : IProp GF) (Q1 : Nat → IProp GF) (Q2 : Nat → Loc → IProp GF) (Pv : Option WalDur → Prop),
    InArea r dir nm → NameOk nm → dir.length < 2 ^ 59 → cleanAbsPath r → mp ≠ slice.nil →
    md.length < 2 ^ 41 → md ≠ [] → WalMarshalCreateOk Mr →
    FsNoErrOn (fun p => p = dir ∨ p = dir ++ go!".tmp" ∨ p = r) ∧ PathFits (dir ++ go!".tmp") ∧ PathFits dir →
    PathFits (child (dir ++ go!".tmp") (walFileName 0 0)) → PathFits (child (dir ++ go!".tmp") go!".touch") →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        mp ↦*□ md ∗ WalFs.walAreaOk walCodec Mr R jr r ∗ WalFs.dirDurable r ∗ osPathS R r (DFrac.own qp) jr ∗
        WalFs.walAreaResFree jr nm ∗ osCallPerm (callKey R r) 1 ∗ WalFs.walUnlockedTok ∗
        U ∗ □ (U -∗ walCreateU dir md Pv Q1 U) ∗ walCreateEnd dir md Q1 Q2 }}
      (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Create)) (Val #lg)) (Val #dir))
        (Val #mp))
    {{ (w : Loc) (err : GoInterface), RET (PairV #w #err);
        osPathS R r (DFrac.own qp) jr ∗ walAreaRes jr ∗
        ((⌜err = interface.nil⌝ ∗ ∃ i, Q2 i w ∗ walOpenWFI P Mr w dir i ∗ WalFs.walNamed dir i ∗
            WalFs.walLenLb w dir i 0 ∗ WalFs.walSyncedLb dir i 0 ∗ WalFs.walPurgeW w dir ∗
            osCallPerm (callKey R r) (1 : Qp).half ∗ WalFs.walCleanI dir i) ∨
          -- before the rename: the rename update back as given (`U`), and the end update; the file system
          -- failed, or one of the two open laws (`CreateOpen.lean`) is false
          (⌜err ≠ interface.nil ∧ (¬ FsNoErr ∨ ¬ wal.Create.rmTmpLaw (GF := GF) (hG := hG) ∨
              ¬ wal.Create.cdaLaw (GF := GF) (hG := hG))⌝ ∗ osCallPerm (callKey R r) 1 ∗ WalFs.walUnlockedTok ∗
            U ∗ walCreateEnd dir md Q1 Q2) ∨
          -- after the rename, `Close` failed or not reached: the end update back, unused; the file system failed
          (⌜err ≠ interface.nil ∧ ¬ FsNoErr⌝ ∗ ∃ i, Q1 i ∗ walCreateEnd dir md Q1 Q2 ∗
            osCallPerm (callKey R r) (1 : Qp).half ∗ WalFs.walCleanI dir i)) }}

end spec

end EtcdGrove
end Perennial
