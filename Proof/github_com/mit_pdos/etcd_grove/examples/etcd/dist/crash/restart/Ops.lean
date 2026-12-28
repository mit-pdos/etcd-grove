/- Lean-first (no Rocq counterpart).

**The restart walk's operations, as hypotheses** (theorem A M2, restart walk G3 piece 1, zeldovich-proving-3,
2026-12-11; branch `restartwalk/2026-12-11`). `bootstrap`'s restart branch (`bootstrap.go:52-158` at the etcd fork pin
`8b012706e4ed`: `wal.Exist`'s `true`, `wal.Unsaved`'s keep, `bootstrapBackend(cfg, true)` with `recoverSnapshot`,
`IsDirWriteable`, `bootstrapWALFromSnapshot` with its catch-up) runs over the code's handles the boot law gives at an
image (`ImgR.Specs`' `walOpen`'s `R.CodeW hG.goose_localGS γw γf`, `dataOpen`'s `R.CodeD`). Each Go call of the walk that the stores own
is an `abbrev … .spec : Prop` here, and pieces 2-4 prove the walk from them (`RestartHyps`).

Owners (taken as hypotheses, never proved here):
* the WAL's calls (`walR.*`): raftcrash (I-W, I-R), as agreed through the coordinator on 2026-12-11: `Exist` answers
  `true`; `Unsaved` answers other than `(true, nil)`; `ValidSnapshotEntries` gives persistent per-record facts,
  the newest pair certified by `SD` (or, torn, bounded by the opened backend's index); `IsDirWriteable` has no error arm (`Fs.FsNoErr`); the open is `openWALFromSnapshot.spec` at
  `hard = false`, from a snapshot argument that is one of the valid records or zero, its read-back a named predicate
  (`RestartWI.readR`); `Close` on the catch-up's error path; the open handle's hand-off;
* the data store's `bootstrapBackend(cfg, true)` as one call (D1, `dataR.bootstrapBackend.spec`, kveq; re-cut of
  2026-12-11, approved by the coordinator: the twin of M1's `dataU.bootstrapBackend.spec`), over the snapshot handle `S γd γf` (the
  floor `γf`, raftcrash's M9 `9d63d90f74`) at the store's restart mode `RestartDM` at its names; the image facts are kveq's `dbCert` and
  `dsRt` (`RestartTmp.dbCert`/`dsRt` below: copies of kveq's `skel/DbCert.lean`, kveq-data `e22ee64f1e`, at the
  provenance `r`, until it reaches this branch);
* C12, the catch-up (`bwal.catchUpWithBackend`, `bootstrap.go:782`): walcu (`catchUpRel`, `raftBootFix`); the walk threads only the open WAL `WO` through it and passes the data side's facts (`Clb`
  with the term at `ci`, `committedAtTerm`, `SD ci`, the membership at `ci`).

Fatal and Panic are `AngelicExit`: a call that `Fatal`s on a failure has no exit arm in its post (the triple is about
the returns), as `openWALFromSnapshot.spec`. Errors that `bootstrap` returns are exit arms (`⌜err ≠ nil⌝`).

Defs tier: hypotheses (`abbrev … : Prop`, structures of them), no proof. -/
module

public import Spec.errors.ErrOf
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeImage
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.openWALFromSnapshot
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PkgInit
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootFixTie
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.SrvRowsFromImage
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendRestartAt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBackendR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFinalizeR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootMetaRT0
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyThreadQ
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotOwn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageOn
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshot

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-- **The restart WAL store's namespace** (I-W: the WAL keep at a restart is the store invariant here, raftcrash's
`storeInvR`): the mask the restart laws `walR.toC.law`, `walR.rows.law` and `imgRestart.law` may open (ledger
`7a924ef013f`, S4's restart half). Same name and value as raftcrash-real's `WalKeepR.walStoreRN`, which drops its copy
at the merge. -/
abbrev walStoreRN : Namespace := nroot .@ "etcdWalStoreR"

section ifaces

/-- **The open WAL's families at a restart** (I-W, I-R, I-S, I-CU; raftcrash's to realize, over the WAL keep's
representation `WalU`):
* `sdAt γw γd γf`: the WAL keep `γw` is at the data store's certificates `SD L γd γf` (`walOpen`'s, which states the
  keep's crash law at them), persistent;
* `recR γw p i t`: the WAL at `γw` holds a **valid snapshot record** at `p` (a `*walpb.Snapshot`) of index `i` and term
  `t` (`wal.ValidSnapshotEntries`, `wal.go`'s `validSnapshotEntries`: at or below the commit of the hard state saved
  after it), persistent;
* `WO γw w p`: the **open WAL** at the handle `w`, opened at the snapshot pair `p` (`openWALFromSnapshot`'s
  argument's `(index, term)`, so that `walR.toC.law` ties the record's snapshot to the read's base; raftcrash,
  2026-12-11) (`openWALFromSnapshot`'s `wal.Open` then `ReadAll`, `bootstrap.go:848`),
  exclusive: the handle's room, and the keep's tie to raft's restart state (I-CU: the state the catch-up raises stays
  in the keep until `RestartNode`'s handover takes it, coordinator 2026-12-11 on C12);
* `readR γw w hp esl mp md`: the **read-back** at `w` (`ReadAll`'s hard state at `hp`, entries in `esl`, the metadata
  record at `mp`): what `bootstrapWALFromSnapshot` stores in the `bootstrappedWAL` record (`bootstrap.go:696-705`);
* `WOh γw w h σ Hs i`: the open WAL **handed off** to `serverstorage.NewStorage` (`bootstrap.go` `bootstrapStorage`, `:231`; the
  raft node's storage, `newRaftNode`), at the handle, read, history and applied index returned by catch-up. -/
structure RestartWI [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] (GF : BundledGFunctors) where
  sdAt : GName → GName → GName → IProp GF
  sdAt_persistent : ∀ γw γd γf, Persistent (sdAt γw γd γf)
  recR : GName → Loc → w64 → w64 → IProp GF
  recR_persistent : ∀ γw p i t, Persistent (recR γw p i t)
  WO : GName → Loc → w64 × w64 → Robust.WalMeta → IProp GF
  readR : GName → Loc → Loc → GoSlice → Loc → Robust.WalMeta → IProp GF
  WOh : GName → Loc → WalH GF → StorContents → WalHist → w64 → IProp GF
  /-- (I-W; G1's amendment, ledger `d78495886e`/`3e233edf7e`) **the WAL's valid snapshot pairs are exactly `l`**, the
  `ValidSnapshotEntries` slice's records' `(GetIndex, GetTerm)` in slice order (raftcrash: pure in content, `l =
  walValidSnaps B.Hs 0` at the realization's fixed history). -/
  snapsR : GName → List (w64 × w64) → IProp GF
  /-- (I-W) **`pair` is the newest valid pair** (`recoverSnapshot`'s `newestSnapshotEntry`, `bootstrap.go:513-538`;
  the zero pair when there is none): what `openWALFromSnapshot` is called at. -/
  newestR : GName → w64 × w64 → IProp GF
  /-- (I-W) **the WAL met a torn record** (`walTornI` at the realization's incarnation): the open `Fatal`s. -/
  tornR : GName → IProp GF
  /-- `newestR` from `snapsR` at Go's choice (D1's discharge, kveq). -/
  newestR_of_snaps : ∀ (γw : GName) (l : List (w64 × w64)) (pair : w64 × w64),
    (l ≠ [] ∧ some pair = walNewestPair l) ∨ (l = [] ∧ pair = (W64 0, W64 0)) →
    snapsR γw l ⊢ newestR γw pair

/-- **C12's handle families at a restart** (I-W, I-R, I-CU; raftcrash's to realize over the keep's open pre-raft
and closed arms, `KEEP-ARM.md`, with walcu's `keepTie` lemmas):
* `WOw γw wl w S σ`: the open WAL at the handle `wl` (the keep's pin `opened wl w S` at the open's snapshot pair,
  code half), its abstract state `w` with last read `σ = walLastRead w`, raft's restart state `S` (kept, moved only
  at `RestartNode`);
* `WOs γw wl w S σ md`: `WOw` just after arm B's snapshot record of `md` (the raw history ends with it: the next
  `Save` at `md`'s index reads at the new snapshot, `walRead_snoc_snap_save`);
* `WCc γw w S`: the WAL closed (the pin `closed w S`, `keepClosed`'s code side), synced to its whole raw history,
  with the handle to reopen. -/
structure CatchUpWI [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] (GF : BundledGFunctors) where
  WOw : GName → Loc → Robust.WalAbs → RaftState → StorContents → IProp GF
  WOs : GName → Loc → Robust.WalAbs → RaftState → StorContents → SnapshotMetadataM → IProp GF
  WCc : GName → Robust.WalAbs → RaftState → IProp GF

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-! Temporary copies (`RestartTmp`, delete on merge): kveq's `dsRt`/`dbCert`/`kvPin` (`skel/DbCert.lean`, kveq-data
`e22ee64f1e`, ledger `b7fca40e8a`; `kvPin` added 2026-12-11 for D1), here until kveq's definitions reach this branch; then every `RestartTmp.x` becomes
kveq's `x` and this namespace goes. -/
namespace RestartTmp

/-- **The raft-term row of a backend's data** (I-B, I-S; kveq's text, copied): the stored index is 0, or the raft-term
key holds `(metaIdx D, rt)` with `rt ≠ 0` certified for the index (`srvRtCert`), or `D` is the image renamed at the
provenance `r` (`WDOk`'s: the WAL's durable commit is at least `metaIdx D`). -/
def dsRt (cl : Cluster) (r : Option Nat) (D : backend.Data) : IProp GF :=
  iprop(⌜metaIdx D = W64 0⌝ ∨
    (∃ rt : w64, ⌜rt ≠ W64 0 ∧ metaRaftTermOf D = some (metaIdx D, rt)⌝ ∗ □ srvRtCert cl (metaIdx D) rt) ∨
    ⌜r = some (uint.nat (metaIdx D))⌝)

instance dsRt_persistent (cl : Cluster) (r : Option Nat) (D : backend.Data) :
    Persistent (dsRt (GF := GF) cl r D) := by
  unfold dsRt; infer_instance

/-- (M2) **A durable backend's image certificate** (I-B, I-L, I-CU; persistent; kveq's text, copied): the network's
image certificate at its stored index (`srvImageOn`), the membership row (`confAt`/`confRowW`), and the raft-term row
`dsRt` at the provenance `r`. -/
def dbCert (γ : SrvRaft) (r : Option Nat) (D : backend.Data) : IProp GF :=
  iprop(srvImageOn γ (metaIdx D) D ∗
    (∃ m : Membership, confAt γ.cl (uint.nat (metaIdx D)) m ∗ confRowW γ.cl (metaIdx D) D m) ∗
    RestartTmp.dsRt γ.cl r D)

instance dbCert_persistent (γ : SrvRaft) (r : Option Nat) (D : backend.Data) :
    Persistent (dbCert (GF := GF) γ r D) := by
  unfold dbCert; infer_instance

/-- **The KV names an image certificate is pinned at** (kveq's `kvPin`, `skel/DbCert.lean` on kveq-data, copied):
the start's claim number, alarm chain, empty start log and the cluster's lease-time mode. -/
def kvPin (γ : SrvRaft) (γk : KVNames) : Prop :=
  γk.c0 = W64 0 ∧ γk.ch0 = apply.alarmChain true false false ∧ γk.log0 = [[], []] ∧ γk.lt.mt = γ.mt

end RestartTmp

end ifaces

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`wal.Exist(cfg.WALDir())` at an image** (I-W; `bootstrap.go:75`, `wal/util.go` `Exist`): a read; `true`, the
WAL keep's code handle back. At an image the WAL has a `Save` (`walOpen`'s premise `mhist (αw w) ≠ []`), so its
directory is durably named. -/
abbrev walR.Exist.spec (R : ImgR GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    Prop :=
  ∀ γw γf : GName,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ R.CodeW hG.goose_localGS γw γf }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #cfg.DedicatedWALDir'))
  {{ (b : Bool), RET #b; ⌜b = true⌝ ∗ R.CodeW hG.goose_localGS γw γf }}

/-- **`wal.Unsaved(cfg.Logger, cfg.WALDir())` at an image** (I-W; `bootstrap.go:89`, `unsaved.go`): a read; never
`(true, nil)` (the WAL has a `Save`), so `bootstrap` keeps it (`haveWAL` stays `true`); the handle back. -/
abbrev walR.Unsaved.spec (R : ImgR GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    Prop :=
  ∀ γw γf : GName,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
      R.CodeW hG.goose_localGS γw γf }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #cfg.Logger'))
      (Val #cfg.DedicatedWALDir'))
  {{ (b : Bool) (err : GoInterface), RET (PairV #b #err);
      ⌜¬ (b = true ∧ err = GoInterface.nil)⌝ ∗ R.CodeW hG.goose_localGS γw γf }}

/-- **`wal.ValidSnapshotEntries(cfg.Logger, cfg.WALDir())` at an image** (I-W, I-S; `bootstrap.go:527` in
`recoverSnapshot`): a read; on success the slice of the WAL's valid snapshot records, each with its persistent fact
`recR`, and of the **newest** pair `s` (`walNewestPair`, `recoverSnapshot`'s `newestSnapshotEntry`, the only record Go
uses; the list is never empty, `walKeepR_vse`'s zero pair, so there is no empty arm) the data store's certificate `SD` of its index (C9, ruling (B): the WAL keep holds every read's base, at the
certificates `sdAt` names), or, on a torn WAL, the bound `s.1 ≤ m` by the opened backend's index `m` (the data side's
D1 turns it into `SD` with its floor `γf`; ledger 2026-12-12 "VSE (V1)"), or, torn, the bare saved fact `Sv s.1` (the
member's `snapSaved` of its snapshot directory: its `.snap.db` saved, with no receipt; ledger 2026-12-13 "W06's VSE torn
arm widened by the bare saved fact": the recovery's take needs only it, `bornOpen_savedAbove`). `m` is a value: the pre
has the backend's boot-window meta reads at it (`bootMetaAt`, what the torn law reads), not the data store's ghost. An
error is returned by `recoverSnapshot` and `bootstrap` (an exit arm). The handle back. -/
abbrev walR.ValidSnapshotEntries.spec (R : ImgR GF) (W : RestartWI GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Sv : w64 → IProp GF) : Prop :=
  ∀ (γw γd γf : GName) (m : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
      W.sdAt γw γd γf ∗ R.CodeW hG.goose_localGS γw γf ∗
      □ (∃ (γA : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl : Loc) (be : GoInterface),
          ⌜γA.m0.1 = m⌝ ∗ bootMetaAt γA γB P bl be) }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #cfg.Logger'))
      (Val #cfg.DedicatedWALDir'))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err); R.CodeW hG.goose_localGS γw γf ∗
      (⌜err ≠ GoInterface.nil⌝ ∨
        ⌜err = GoInterface.nil⌝ ∗ ∃ ps : List Loc, sl ↦*□ ps ∗
          ∃ l : List (w64 × w64), □ (W.snapsR γw l ∨ W.tornR γw) ∗
          ([∗list] p; it ∈ ps; l, W.recR γw p it.1 it.2) ∗
          ∃ s : w64 × w64, ⌜walNewestPair l = some s⌝ ∗
            (□ R.SD hG.goose_localGS γd γf (uint.nat s.1) ∨
             □ W.tornR γw ∗ (⌜uint.nat s.1 ≤ uint.nat m⌝ ∨ □ Sv s.1))) }}

/-- `walR.ValidSnapshotEntries.spec` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`): at `errNe` it is that text (p2-su-err). -/
abbrev walR.ValidSnapshotEntries.specErr (Er : GoInterface → IProp GF) (R : ImgR GF) (W : RestartWI GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Sv : w64 → IProp GF) : Prop :=
  ∀ (γw γd γf : GName) (m : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
      W.sdAt γw γd γf ∗ R.CodeW hG.goose_localGS γw γf ∗
      □ (∃ (γA : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl : Loc) (be : GoInterface),
          ⌜γA.m0.1 = m⌝ ∗ bootMetaAt γA γB P bl be) }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #cfg.Logger'))
      (Val #cfg.DedicatedWALDir'))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err); R.CodeW hG.goose_localGS γw γf ∗
      (Er err ∨
        ⌜err = GoInterface.nil⌝ ∗ ∃ ps : List Loc, sl ↦*□ ps ∗
          ∃ l : List (w64 × w64), □ (W.snapsR γw l ∨ W.tornR γw) ∗
          ([∗list] p; it ∈ ps; l, W.recR γw p it.1 it.2) ∗
          ∃ s : w64 × w64, ⌜walNewestPair l = some s⌝ ∗
            (□ R.SD hG.goose_localGS γd γf (uint.nat s.1) ∨
             □ W.tornR γw ∗ (⌜uint.nat s.1 ≤ uint.nat m⌝ ∨ □ Sv s.1))) }}

/-- **`fileutil.IsDirWriteable(cfg.WALDir())` at an image** (I-W; `bootstrap.go:107`): no error arm (the store's
no-error premise, `Fs.FsNoErr`/`FsNoErrOn`, coordinator 2026-12-11 for raftcrash's F3); the handle back. -/
abbrev walR.dirW.spec (R : ImgR GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    Prop :=
  ∀ γw γf : GName,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ R.CodeW hG.goose_localGS γw γf }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #cfg.DedicatedWALDir'))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ R.CodeW hG.goose_localGS γw γf }}

/-- **`openWALFromSnapshot(cfg, sp)` at an image** (I-W, I-R, I-CU; `bootstrap.go:848-889`; `openWALFromSnapshot.spec`
at `hard = false`, which raftcrash's realization applies to the keep's files): from the code handle and a snapshot
argument `sp` holding `so` whose `(index, term)` is zero (`nil`: no valid record) or one of the WAL's valid records
(`recoverSnapshot`'s newest, `bootstrap.go:536-545`), it returns the open WAL `WO` at `w`, the read-back `readR`, and
the snapshot argument back. `Open`'s, `ReadAll`'s (after `Repair`), `Repair`'s and `RecordSnapshotDrop`'s failures are
`Fatal` (`AngelicExit`): no arm. `cfg.UnsafeNoFsync` is false (R8, the deployment's configuration). The flag `nr`
(I-S; ledger "T3 restart consumer", "The open's flag"): at `nr = true` the caller holds the non-return witness
`ImgR.NRB` at the generation's boot pin, and the open does not return (`⌜nr = false⌝` in the post): `ReadAll` at a torn
incarnation fails. -/
abbrev walR.open.spec (R : ImgR GF) (W : RestartWI GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ (γw γf : GName) (sp : Loc) (dq : DFrac) (so : Option SnapC) (nr : Bool),
  cfg.UnsafeNoFsync' = false →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      snapOptCC sp dq so ∗ R.CodeW hG.goose_localGS γw γf ∗
      □ (W.newestR γw (snapPairOf (so.map SnapC.model)) ∨ W.tornR γw) ∗
      (if nr then ImgR.NRB R hG.goose_localGS γf else True) }}
    (App (App (Val (@! openWALFromSnapshot)) (Val #cfg)) (Val #sp))
  {{ (w hp : Loc) (esl : GoSlice) (sp' mp : Loc),
      RET (PairV (PairV (PairV (PairV #w #hp) #esl) #sp') #mp);
      ⌜sp' = sp⌝ ∗ ⌜nr = false⌝ ∗ snapOptCC sp dq so ∗
      ∃ md : Robust.WalMeta, W.WO γw w (snapPairOf (so.map SnapC.model)) md ∗ W.readR γw w hp esl mp md }}

/-- **`bwal.w.Close()` on the catch-up's error path** (I-W; `bootstrap.go:707`): the open WAL closed; `bootstrap`
returns the catch-up's error (an exit arm), so nothing comes back to the walk (the keep holds the crash's share). -/
abbrev walR.close.spec (W : RestartWI GF) : Prop :=
  ∀ (γw : GName) (w : Loc) (p : w64 × w64) (md : Robust.WalMeta),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ W.WO γw w p md }}
    (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"Close")) (Val #()))
  {{ (err : GoInterface), RET #err; True }}

/-- **C12, `bwal.catchUpWithBackend(cfg, be)` at a restart** (I-CU, I-W, I-R; walcu's provisional text, 2026-12-11,
via the coordinator; walcu `6943b2ee1c` proves its pieces; `bootstrap.go:782-839`): on the open WAL `WO γw v.w' w S`
(walcu's form: the WAL's abstract state `w` and raft's restart state `S`, which stays in it and moves at `RestartNode`
through `codeR_restart.law`), the open backend `BR γd be D` with its certificate `dbCert` and the data store's record
`SD` at its index, it returns `nil` (the write errors are excluded by etcd's fsync model, the pre-write ones by
`dbCert`'s `dsRt` and F2; a `Fatal` is an exit), the backend back, and the WAL either unchanged or grown by the
catch-up's write (`CR`, walcu's `catchUpRelR`) to the raised state's records, read-back certified. Parameters until
the owners' names reach this branch: `WOc` (raftcrash's keep arm, `[P]`), `BR` (kveq's open backend), `CR`
(`catchUpRelR`, `robust/WalCatchUpRel.lean` on walcu), and `MR`, the open backend's read view (walcu `aa95aa23f9`:
`schema.ReadConsistentIndexRaftTerm` is proved over `metaReadTxR`, `MetaReadR.lean`: `metaReadTx` with the raft-term
read under the same token; so `BR`'s contract hands out `MR γd be D` := `metaReadTxR` of `be`'s `ReadTx()`, persistent;
who discharges it, kveq's `dataOpen` or the walk, is settled at the D10 merge). `RestartText.catchUp` is this at the
member once they do. -/
abbrev walCatchUp.spec (R : ImgR GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF)
    (BR : GName → GoInterface → backend.Data → IProp GF)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop)
    (MR : GName → GoInterface → backend.Data → IProp GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bw : Loc) (v : bootstrappedWAL) (γ : SrvRaft)
    (γw γd γf : GName) (w : Robust.WalAbs) (S : RaftState) (be : GoInterface) (D : backend.Data) (r : Option Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      bw ↦ v ∗ WOc γw v w S ∗ BR γd be D ∗ MR γd be D ∗ RestartTmp.dbCert γ r D ∗
      □ R.SD hG.goose_localGS γd γf (uint.nat (metaIdx D)) }}
    (App (App (Val (bw @!! go.GoType.PointerType bootstrappedWAL.ty @!! go!"catchUpWithBackend")) (Val #cfg))
      (Val #be))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ BR γd be D ∗
      ∃ (v' : bootstrappedWAL) (w' : Robust.WalAbs), bw ↦ v' ∗ WOc γw v' w' S ∗
        (⌜w' = w⌝ ∨ ∃ σ0 σ' : StorContents, ⌜CR σ0 σ' w w'⌝ ∗ Robust.bootFixOf γ.cl S σ' ∗
          walReadOk γ.cl (fun i => R.SD hG.goose_localGS γd γf (uint.nat i)) σ0 ∗
          walReadOk γ.cl (fun i => R.SD hG.goose_localGS γd γf (uint.nat i)) σ') }}

/-- **The data store's restart mode at its names** (I-B, I-S, I-L; DRAFT for kveq, re-cut of 2026-12-11 approved by
the coordinator): the families, fixed by the store's names `γd γf` before `bootstrap` runs (no data read), that D1's
post is at and that the member's seam `KS L γw γd γf` is built from:
* `Qd γd γf γB i Dn`: the open data store's rows after `bootstrapBackend`, beyond `bootOkRK`'s, at the opened backend's
  names `γB` (ledger "The install ticket indexed by the backend's names"), the backend file's inode `i` and the data `Dn` now open (what the seam's `Qb` carries; I-B);
* `RD`, `Tk`, `Mem`, `Rm`: the crash-aware start mode's rows (`SrvLent`) at the names (I-B, I-S), `Tk` the ticket as
  the facts law hands it (before `NewServer` allocates the server);
* `TkS`: the mode's ticket at the server `s` and raft's restart commit `c0` (ledger 2026-12-12 (a) change 1: the mode
  indexed by `(s, c0)`, `RestartSeam.modeAt`; I-B, I-S);
* `dFacts`: the store's part of `restartFactsLaw` (I-S): from `Qd`, code's share of the backend path at `J`, the
  install ticket at `(i, J)` and the applied index, the start mode's directory row and the snapshot directory's
  invariant at the removal facts. -/
structure RestartDM [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] (GF : BundledGFunctors) where
  Qd : GName → GName → backend.BNames → Fs.Ino → backend.Data → IProp GF
  RD : GName → GName → IProp GF
  Tk : GName → GName → backend.BNames → Fs.Ino → Fs.Ino → w64 → IProp GF
  TkS : GName → GName → Loc → Nat → backend.BNames → Fs.Ino → Fs.Ino → w64 → IProp GF
  Mem : GName → GName → Loc → ReadNames → w64 → Nat → Prop
  Rm : GName → GName → w64 → IProp GF
  /-- I-W. The restart mode's durable WAL commit receipt (`SrvLent.Cb`; at the born store the generation's WAL bound;
  ledger "The restart mode's commit receipt is the generation's WAL bound"). -/
  Cb : GName → GName → Nat → IProp GF

/-- **The backend constructor's post with idle tracked-bucket ownership (`rbOwnIn`) preserved** (I-B, I-CU, W68):
exact twin of `bootBackendNewM` keeping `rbOwnIn` (which `NewAlloc.lean:840` allocates as `rbPartF ... (fun _ => false)`)
before weakening to `rbOwn`, so `catchUpWithBackend`'s `buildConfStateFromV3store` can read the idle `members` /
`members_removed` buckets with a single borrowed reader slot (before `cluster.Finalize`).
`bootBackendNewIn_to_M` converts it to `bootBackendNewM` via `bootNewPostIn_newPostK`. -/
def bootBackendNewIn (cl : Cluster) (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data)
    (tg : Option Fs.Ino) (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(bootNewPostIn d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) (bootLeft N) d.be D tg
      (fun _ => Pr) (fun _ => Hk) ∗
    backend.rbClaimToks d.γB d.P membership.memberBkts ∗
    dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (claimOfP d.P D))

/-- Converting `bootBackendNewIn` to `bootBackendNewM` (1-line wrapper around `bootNewPostIn_newPostK`). -/
theorem bootBackendNewIn_to_M (cl : Cluster) (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data)
    (tg : Option Fs.Ino) (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) :
    bootBackendNewIn (GF := GF) cl N γA d D tg Ir Q Pr Hk ⊢ bootBackendNewM cl N γA d D tg Ir Q Pr Hk := by
  unfold bootBackendNewIn
  iintro ⟨Hn, Hcm, Hck⟩
  iunfold bootBackendNewM
  iframe Hck
  iapply (bootNewPostIn_newPostK (Pr := fun _ => Pr) (Hk := fun _ => Hk))
  iframe Hn Hcm

/-- (I-B, W06) Converting `newPostKMIn` (preserving idle `rbOwnIn`) to `bootBackendNewIn`. -/
theorem bootBackendNewIn_of_newPostKMIn (cl : Cluster) (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data)
    (tg : Option Fs.Ino) (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) :
    backend.newPostKMIn (GF := GF) d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
      (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) (bootLeft N) d.be D tg
      (fun _ => Pr) (fun _ => Hk) ∗
      dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (claimOfP d.P D) ⊢
      bootBackendNewIn cl N γA d D tg Ir Q Pr Hk := by
  iintro ⟨Hn, Hck⟩
  iunfold bootBackendNewIn
  iframe Hck
  iapply (newPostKMIn_to_bootNewPostIn (Pr := fun _ => Pr) (Hk := fun _ => Hk)) $$ Hn

/-- I-S, I-W. Recovery constructs a concrete snapshot at its chosen pair. -/
def recoveredSnapShape (so : Option SnapC) : Prop :=
  ∃ co : Option CSC, so = some ⟨none, some ⟨co, some (snapPairOf (so.map SnapC.model)).1,
    some (snapPairOf (so.map SnapC.model)).2, []⟩, []⟩

/-- **D1, `bootstrapBackend(cfg, true)` at an image, as one call** (I-B, I-S, I-W, I-CU; DRAFT for kveq; re-cut of
`RestartHyps` 2026-12-11, approved by the coordinator: the twin of M1's `dataU.bootstrapBackend.spec`; replaces the
placeholders `dExist` … `dCi`, `dMembers`). `bootstrap.go:322-381` with `recoverSnapshot` (`:525-583`): kveq's
realization proves it from `bootstrapBackend.wp_proofRestartAt` (generic in the backend's open mode) at the data
store's mode at `γd γf` after the snapshot probe, with `walR.ValidSnapshotEntries.spec` as `recoverSnapshot`'s WAL callee (the code's WAL
handle `CodeW` and `sdAt` in, back out).

The mode is **not** existential: the post is at `DM`'s families at the names `γd γf` the call takes. Existential is
only what `bootstrapBackend` reads: the backend's inode `i`, its data `Dn` (the image, or the `.snap.db` renamed over
it at the newest valid record's index), the provenance `r`, the snapshot argument's pair.

Post on success: the WAL handle back; the record `bk` (`specRestartAtM`'s rows `bootBackendRowsRX` with the path row
at the crash tag `some i` already taken by the store's path law, and `bootBackendNewIn`); the snapshot argument `so`
that `walR.open.spec` takes (zero, or a valid record's pair with its `recR`); the image's certificate `dbCert`,
the data store's record `SD` at its index, and `bootMetaAtRT0`; the image facts
`bootContractRC` states at the stopped incarnation's names `ρo` (pinned, `kvPin`, in the pre), with `imageRestAtOn`
and the membership row `confRowW`; and the store's rows `DM.Qd γd γf d.γB i Dn` at the backend it opened. (kveq's settled text, 2026-12-11: no
`bootLen ≤ metaIdx Dn`, false of a backend committed inside the bootstrap batch.) On an error: an exit arm (`Panic`s are `AngelicExit`). -/
abbrev dataR.bootstrapBackend.spec (R : ImgR GF) (W : RestartWI GF) (DM : RestartDM GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft)
    (S : GName → GName → IProp GF) (rd : Bool) : Prop :=
  -- (2026-12-12, audit #92 7653374664 (3)) at the walk's cluster names `γ` (`RestartHyps`'), not under the `∀`
  ∀ (ρo : ReqNames) (N : Nat) (γw γd γf : GName) (Lk : TLink GF) (Ir : backend.BNames → IProp GF),
  -- (W06 C2, 2026-12-13) the budget the opened backend's write buffer has room for (`bootstrapBackend`'s
  -- `N + 7 + bootWB ≤ wbInit`); the walk carries it, `restart_linked` checks it at `N = 2^48 - 1`
  N + 7 + bootWB ≤ backend.wbInit →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      ⌜bootCfgOk cfg⌝ ∗ (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos γ.cl ∗ ⌜RestartTmp.kvPin γ ρo.rd.kv⌝ ∗
      □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗ □ kvInv ⟨γ, [], W64 0⟩ ρo.rd.kv ∗ £ 7 ∗
      S γd γf ∗ R.CodeW hG.goose_localGS γw γf ∗ W.sdAt γw γd γf ∗ memberReceipt R hG.goose_localGS γw γd ∗
      Lk.B ∗ □ (∀ γB : backend.BNames, Ir γB) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      ⌜err ≠ GoInterface.nil⌝ ∨
      (⌜err = GoInterface.nil⌝ ∗ R.CodeW hG.goose_localGS γw γf ∗
        ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data)
          (i : Fs.Ino) (r : Option Nat) (so : Option SnapC) (A : List EntryModel) (u : Bool),
          bkl ↦ bk ∗ ⌜bk.beExist' = true ∧ bootBackendDataR γA Dn ∧ γA.m0.1 = metaIdx Dn⌝ ∗
          -- the snapshot argument `walR.open.spec` takes
          snapOptCC bk.snapshot' (DFrac.own 1) so ∗ ⌜recoveredSnapShape so⌝ ∗
          □ (W.newestR γw (snapPairOf (so.map SnapC.model)) ∨ W.tornR γw) ∗
          ⌜uint.nat (snapPairOf (so.map SnapC.model)).1 ≤ uint.nat (metaIdx Dn)⌝ ∗
          -- the record's backend rows at the crash tag `some i`, its path row taken
          backend.wbTok d.γB ∗
          bootBackendRowsRX cfg bk γA cil d γ.cl
            (∃ J : Fs.Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J) (Lk := Lk)
            -- (I-R; D67 lead 12) at the meta-read mode `rd` the caller fixes (theorem A's restart: `!au = true`)
            (rd := rd) ∗
          bootBackendNewIn γ.cl N γA d Dn (some i) (Ir := Ir) ∗
          -- the certificate, the store's record at the index, and the pre-`SetRaftTerm` meta-read observation
          -- (W68 2026-12-12: `realBRAt` is borrowed from `bootBackendRowsRX ∗ bootBackendNewIn` inside
          -- `walFromSnapR_wp` and returned intact, never duplicated beside `bootBackendNewIn`'s `bOpen 1`)
          □ RestartTmp.dbCert γ r Dn ∗ (□ ∀ j, ⌜r = some j⌝ → R.WLb hG.goose_localGS γf j ∨ ImgR.NRB R hG.goose_localGS γf) ∗
          □ R.SD hG.goose_localGS γd γf (uint.nat (metaIdx Dn)) ∗
          bootMetaAtRT0 γA d.γB d.P d.be bk.be' ∗
          -- the image facts `bootContractRC` states, at the open index and the stopped incarnation's names (kveq's
          -- settled text, 2026-12-11: `imageRestAtOn` in place of `imageRestAt`; the membership as the data stores it,
          -- `confRowW`: matching, one conf change ahead, or inside the boot prefix)
          ⌜uint.nat (metaIdx Dn) = A.length ∧
            imageRestAtOn ρo.rd.kv γ.boot (metaIdx Dn) A A Dn ∧ imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) ∧
            (claimNum (backend.dget Dn go_etcd_io.etcd.server.v3.storage.schema.metaName
              go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρo.rd.kv A ∧ mvcc.svKeyOk Dn) ∧
            -- (walk port, 2026-12-11) the image's members (`wp_restartKeptG`'s `Hpure` image facts, F12): the applied
            -- boot prefix's peer URLs the boot members', every member a voter, the cluster version's log and the
            -- tracked buckets an image of the members, and the full model's peer URLs the boot's (`bootContractRC`'s)
            (∀ f, ((restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem.lookup f).map
                apply.MemberM.peerURLs =
              ((memBoot (γ.boot.take (min (uint.nat (metaIdx Dn)) γ.boot.length))).lookup f).map
                apply.MemberM.peerURLs) ∧
            membership.allVoters (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem ∧
            clusterVerLogOk A ∧
            membership.clusterImageOk (restModel (W64 0) γ.boot A).bk
              (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem ∧
            (∀ f, ((restModel (W64 0) γ.boot A).mem.lookup f).map apply.MemberM.peerURLs =
              ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs)⌝ ∗
          srvRLogLb ⟨γ, [], W64 0⟩ A ∗ mvcc.api.mvccImage Dn (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) u ∗
          (⌜metaIdx Dn = W64 0⌝ ∨ srvCIPair γ.cl (metaIdx Dn) (metaTermOf Dn)) ∗
          (∃ mb : Membership, confAt γ.cl (uint.nat (metaIdx Dn)) mb ∗ confRowW γ.cl (metaIdx Dn) Dn mb) ∗
          DM.Qd γd γf d.γB i Dn) }}

/-- (I-B, I-L, I-S, I-W; W06 `hBootOpen`) **`dataR.bootstrapBackend.spec` at caller lock resource `Pr`,
link certificate `LkP`, and existential hook certificate `Hk`**: replaces `Pr := True, Hk := True` with
real `srvPr` + `openCertBR` (exact restart twin of `dataU.bootstrapBackend.spec`'s `openLinkU` + `openCertU`). -/
abbrev dataR.bootstrapBackend.specPr (R : ImgR GF) (W : RestartWI GF) (DM : RestartDM GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft)
    (S : GName → GName → IProp GF) (rd : Bool)
    (Pr : ReqNames → ApplyNames → GMap GoString backend.BktData → IProp GF)
    (LkP : ReqNames → TLink GF → IProp GF) : Prop :=
  ∀ (ρo : ReqNames) (N : Nat) (γw γd γf : GName) (Lk : TLink GF) (Ir : backend.BNames → IProp GF),
  N + 7 + bootWB ≤ backend.wbInit →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      ⌜bootCfgOk cfg⌝ ∗ (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos γ.cl ∗ ⌜RestartTmp.kvPin γ ρo.rd.kv⌝ ∗
      □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗ □ kvInv ⟨γ, [], W64 0⟩ ρo.rd.kv ∗ £ 7 ∗
      S γd γf ∗ R.CodeW hG.goose_localGS γw γf ∗ W.sdAt γw γd γf ∗ memberReceipt R hG.goose_localGS γw γd ∗
      Lk.B ∗ □ LkP ρo Lk ∗ □ (∀ γB : backend.BNames, Ir γB) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      ⌜err ≠ GoInterface.nil⌝ ∨
      (⌜err = GoInterface.nil⌝ ∗ R.CodeW hG.goose_localGS γw γf ∗
        ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data)
          (i : Fs.Ino) (r : Option Nat) (so : Option SnapC) (A : List EntryModel) (u : Bool)
          (Hk : backend.Data → IProp GF),
          bkl ↦ bk ∗ ⌜bk.beExist' = true ∧ bootBackendDataR γA Dn ∧ γA.m0.1 = metaIdx Dn⌝ ∗
          snapOptCC bk.snapshot' (DFrac.own 1) so ∗ ⌜recoveredSnapShape so⌝ ∗
          □ (W.newestR γw (snapPairOf (so.map SnapC.model)) ∨ W.tornR γw) ∗
          ⌜uint.nat (snapPairOf (so.map SnapC.model)).1 ≤ uint.nat (metaIdx Dn)⌝ ∗
          backend.wbTok d.γB ∗
          bootBackendRowsRX cfg bk γA cil d γ.cl
            (∃ J : Fs.Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J) (Lk := Lk)
            (rd := rd) ∗
          bootBackendNewIn γ.cl N γA d Dn (some i) (Ir := Ir) (Pr := Pr ρo γA) (Hk := Hk) ∗
          □ RestartTmp.dbCert γ r Dn ∗ (□ ∀ j, ⌜r = some j⌝ → R.WLb hG.goose_localGS γf j ∨ ImgR.NRB R hG.goose_localGS γf) ∗
          □ R.SD hG.goose_localGS γd γf (uint.nat (metaIdx Dn)) ∗
          bootMetaAtRT0 γA d.γB d.P d.be bk.be' ∗
          ⌜uint.nat (metaIdx Dn) = A.length ∧
            imageRestAtOn ρo.rd.kv γ.boot (metaIdx Dn) A A Dn ∧ imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) ∧
            (claimNum (backend.dget Dn go_etcd_io.etcd.server.v3.storage.schema.metaName
              go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρo.rd.kv A ∧ mvcc.svKeyOk Dn) ∧
            (∀ f, ((restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem.lookup f).map
                apply.MemberM.peerURLs =
              ((memBoot (γ.boot.take (min (uint.nat (metaIdx Dn)) γ.boot.length))).lookup f).map
                apply.MemberM.peerURLs) ∧
            membership.allVoters (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem ∧
            clusterVerLogOk A ∧
            membership.clusterImageOk (restModel (W64 0) γ.boot A).bk
              (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem ∧
            (∀ f, ((restModel (W64 0) γ.boot A).mem.lookup f).map apply.MemberM.peerURLs =
              ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs)⌝ ∗
          srvRLogLb ⟨γ, [], W64 0⟩ A ∗ mvcc.api.mvccImage Dn (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) u ∗
          (⌜metaIdx Dn = W64 0⌝ ∨ srvCIPair γ.cl (metaIdx Dn) (metaTermOf Dn)) ∗
          (∃ mb : Membership, confAt γ.cl (uint.nat (metaIdx Dn)) mb ∗ confRowW γ.cl (metaIdx Dn) Dn mb) ∗
          DM.Qd γd γf d.γB i Dn) }}

/-- (I-B, I-L, I-S, I-W; W06 selected-owner port) **`dataR.bootstrapBackend.specPr` at split-share
`applyThreadQ ... q`**, returning `bootBackendRowsRXQ ... q` and `bootMetaAtRT0Q ... q` (preserving
plain `dataR.bootstrapBackend.spec` and `specPr` untouched). The store may tie its receipt
to the returned apply names. Directory-only consumers use the default `DM.Qd`. -/
abbrev dataR.bootstrapBackend.specPrQ (R : ImgR GF) (W : RestartWI GF) (DM : RestartDM GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft)
    (S : GName → GName → IProp GF) (rd : Bool) (q : Qp)
    (Pr : ReqNames → ApplyNames → GMap GoString backend.BktData → IProp GF)
    (LkP : ReqNames → TLink GF → IProp GF)
    (HkOk : ReqNames → ApplyNames → backend.BParams → (backend.Data → IProp GF) → Prop := fun _ _ _ _ => True)
    (QdAt : ApplyNames → GName → GName → backend.BNames → Fs.Ino → backend.Data → IProp GF :=
      fun _ => DM.Qd) : Prop :=
  ∀ (ρo : ReqNames) (N : Nat) (γw γd γf : GName) (Lk : TLink GF) (Ir : backend.BNames → IProp GF),
  N + 7 + bootWB ≤ backend.wbInit →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      ⌜bootCfgOk cfg⌝ ∗ (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos γ.cl ∗ ⌜RestartTmp.kvPin γ ρo.rd.kv⌝ ∗
      □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗ □ kvInv ⟨γ, [], W64 0⟩ ρo.rd.kv ∗ £ 8 ∗
      S γd γf ∗ R.CodeW hG.goose_localGS γw γf ∗ W.sdAt γw γd γf ∗ memberReceipt R hG.goose_localGS γw γd ∗
      Lk.B ∗ □ LkP ρo Lk ∗ □ (∀ γB : backend.BNames, Ir γB) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      ⌜err ≠ GoInterface.nil⌝ ∨
      (⌜err = GoInterface.nil⌝ ∗ R.CodeW hG.goose_localGS γw γf ∗
        ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data)
          (i : Fs.Ino) (r : Option Nat) (so : Option SnapC) (A : List EntryModel) (u : Bool)
          (Hk : backend.Data → IProp GF),
          bkl ↦ bk ∗ ⌜bk.beExist' = true ∧ bootBackendDataR γA Dn ∧ γA.m0.1 = metaIdx Dn⌝ ∗
          snapOptCC bk.snapshot' (DFrac.own 1) so ∗ ⌜recoveredSnapShape so⌝ ∗
          □ (W.newestR γw (snapPairOf (so.map SnapC.model)) ∨ W.tornR γw) ∗
          ⌜uint.nat (snapPairOf (so.map SnapC.model)).1 ≤ uint.nat (metaIdx Dn)⌝ ∗
          backend.wbTok d.γB ∗
          bootBackendRowsRXQ cfg bk γA q cil d γ.cl
            (∃ J : Fs.Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J) (Lk := Lk)
            (rd := rd) ∗
          bootBackendNewIn γ.cl N γA d Dn (some i) (Ir := Ir) (Pr := Pr ρo γA) (Hk := Hk) ∗
          ⌜HkOk ρo γA d.P Hk⌝ ∗
          □ RestartTmp.dbCert γ r Dn ∗ (□ ∀ j, ⌜r = some j⌝ → R.WLb hG.goose_localGS γf j ∨ ImgR.NRB R hG.goose_localGS γf) ∗
          □ R.SD hG.goose_localGS γd γf (uint.nat (metaIdx Dn)) ∗
          bootMetaAtRT0Q γA d.γB d.P d.be bk.be' ∗
          ⌜uint.nat (metaIdx Dn) = A.length ∧
            imageRestAtOn ρo.rd.kv γ.boot (metaIdx Dn) A A Dn ∧ imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) ∧
            (claimNum (backend.dget Dn go_etcd_io.etcd.server.v3.storage.schema.metaName
              go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρo.rd.kv A ∧ mvcc.svKeyOk Dn) ∧
            (∀ f, ((restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem.lookup f).map
                apply.MemberM.peerURLs =
              ((memBoot (γ.boot.take (min (uint.nat (metaIdx Dn)) γ.boot.length))).lookup f).map
                apply.MemberM.peerURLs) ∧
            membership.allVoters (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem ∧
            clusterVerLogOk A ∧
            membership.clusterImageOk (restModel (W64 0) γ.boot A).bk
              (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem ∧
            (∀ f, ((restModel (W64 0) γ.boot A).mem.lookup f).map apply.MemberM.peerURLs =
              ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs)⌝ ∗
          srvRLogLb ⟨γ, [], W64 0⟩ A ∗ mvcc.api.mvccImage Dn (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) u ∗
          (⌜metaIdx Dn = W64 0⌝ ∨ srvCIPair γ.cl (metaIdx Dn) (metaTermOf Dn)) ∗
          (∃ mb : Membership, confAt γ.cl (uint.nat (metaIdx Dn)) mb ∗ confRowW γ.cl (metaIdx Dn) Dn mb) ∗
          QdAt γA γd γf d.γB i Dn) }}

/-- **Which directory a restart's `TouchDirAll` probes** (I-F): the data directory (`bootstrap.go:63`) or the member
directory (`:67`, `cfg.MemberDir()`). -/
inductive DataDirSel
  | data
  | member

/-- The selected directory's path under the data directory `dd`. -/
def DataDirSel.path (dd : GoString) : DataDirSel → GoString
  | .data => dd
  | .member => path.joinModel [dd, go!"member"]

/-- I-F. The first successful probe retains the data handle. The second
establishes the member path required by snapshot bootstrap. -/
def DataDirSel.ready (D M : IProp GF) : DataDirSel → IProp GF
  | .data => D
  | .member => M

/-- **`TouchDirAll(cfg.Logger, d)` of the data or member directory at a restart, as a data-store call** (I-F, I-B;
ledger 2026-12-12 "the data store's directory operations at a restart", Data/K1 lead 17; codex-1 #92 7662908908):
`bootstrap.go:63-68`. The data and member directories, their probe names `.touch` included, are the data store's
(the born store's `rest` arm), so the call is served by the store from its invariant, not by claims lent to the
walk. Success returns the handle for the next call. An error needs only be printable for the walk's `%w`. -/
abbrev dataR.touchDir.spec (R : ImgR GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (M : GName → GName → IProp GF) : Prop :=
  ∀ (γd γf : GName) (s : DataDirSel),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
      R.CodeD hG.goose_localGS γd γf }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
      (Val #(s.path cfg.DataDir')))
  {{ (err : GoInterface), RET #err;
      (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err) ∨
        (⌜err = GoInterface.nil⌝ ∗ s.ready (R.CodeD hG.goose_localGS γd γf) (M γd γf)) }}

/-- `dataR.touchDir.spec` with `E` of the error in the place of `fmtErrorOk`: at `fmtErrorOk` it is that text (p2-su-err). -/
abbrev dataR.touchDir.specErr (E : GoInterface → IProp GF) (R : ImgR GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (M : GName → GName → IProp GF) : Prop :=
  ∀ (γd γf : GName) (s : DataDirSel),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
      R.CodeD hG.goose_localGS γd γf }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
      (Val #(s.path cfg.DataDir')))
  {{ (err : GoInterface), RET #err;
      (⌜err ≠ GoInterface.nil⌝ ∗ E err) ∨
        (⌜err = GoInterface.nil⌝ ∗ s.ready (R.CodeD hG.goose_localGS γd γf) (M γd γf)) }}

/-- **`bootstrapSnapshot(cfg)` at a restart, as a data-store call** (I-S, I-F; ledger 2026-12-12 "the data store's
directory operations at a restart", Data/K1 lead 17): `bootstrap.go:214-257` (`TouchDirAll(cfg.SnapDir())`, the
three `RemoveMatchFile`s, `snap.New`). The snapshot directory is the data store's (raw in its arms until `run`), so
the call is served by the store. From the member handle it produces a snapshotter and the handle for backend
bootstrap. (The snapshot directory's invariant is D1's post's, `DM.Qd`, from the `run` arm's handle.) -/
abbrev dataR.bootstrapSnapshot.spec (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (M S : GName → GName → IProp GF) : Prop :=
  ∀ (γd γf : GName),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      M γd γf }}
    (App (Val (@! bootstrapSnapshot)) (Val #cfg))
  {{ (ss : Loc), RET #ss; snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗ S γd γf }}

/-- **`IsDirWriteable(cfg.MemberDir())` after the open, as a data-store call** (I-F, I-B; ledger 2026-12-12 "the
data store's directory operations at a restart", Data/K1 lead 17; codex-1 #92 7662916439): `bootstrapClusterWithWAL`
(`bootstrap.go:90`) probes the member directory, whose `.touch` is the data store's. From the open store's rows
`DM.Qd` (D1's post): `fmtErrorOkOrNil err` and the rows back on every outcome (an error leaves a probe file, which the
store admits). -/
abbrev dataR.memberWritable.spec (DM : RestartDM GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ (γd γf : GName) (γB : backend.BNames) (i : Fs.Ino) (D : backend.Data),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ DM.Qd γd γf γB i D }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable))
      (Val #(path.joinModel [cfg.DataDir', go!"member"])))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ DM.Qd γd γf γB i D }}

/-- `dataR.memberWritable.spec` with `E` of the error in the place of `fmtErrorOk`: at `fmtErrorOk` it is that text (p2-su-err). -/
abbrev dataR.memberWritable.specErr (E : GoInterface → IProp GF) (DM : RestartDM GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ (γd γf : GName) (γB : backend.BNames) (i : Fs.Ino) (D : backend.Data),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ DM.Qd γd γf γB i D }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable))
      (Val #(path.joinModel [cfg.DataDir', go!"member"])))
  {{ (err : GoInterface), RET #err; errOrNil E err ∗ DM.Qd γd γf γB i D }}

/-- **The bootstrapped WAL record's read rows** (I-W, I-R): what `bootstrap`'s cluster, storage and raft steps read of
the record `v` after the catch-up, at the records `σ` and the WAL's member and cluster ids: the snapshot argument at
`σ`'s base pair (owned: `bootstrap` sets its `ConfState`), the metadata (read-only), the hard state and the entries
(read-only, sized). `bootstrapWALFromSnapshot.wp_filesLentG`'s post, on the record's fields. -/
def walRecRows (id cid : w64) (σ : StorContents) (v : bootstrappedWAL) : IProp GF :=
  iprop((∃ co : Option CSC,
      ownSnapCC v.snapshot' (DFrac.own 1) ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩) ∗
    v.meta' ↦□ snapshotMetadata.mk id cid ∗ hsOpt v.st' σ.hs ∗ entsPtsZ true v.ents' DFrac.discard σ.ents)

/-- **The WAL's last read** (I-W; raftcrash's `lastRead`, option (A)): the read-back state of the history's last
record-writing prefix, which is the read of the whole history; `walFresh` when it wrote nothing. -/
def walLastRead (w : Robust.WalAbs) : StorContents :=
  w.contents?.getD walFresh

/-- I-W, I-CU. An opened and synchronized history bearing the ids of the boot record. -/
def walMetaAt (w : Robust.WalAbs) (id cid : w64) : Prop :=
  ∃ H : List StorContents, w = .made (walMetaEnc id cid) H H.length

/-- **The open WAL into C12's form** (I-W, I-R, I-CU; DRAFT for raftcrash, walk port 2026-12-11): the open WAL and its
read-back (`walR.open.spec`'s post) with the snapshot argument, at the record `bootstrapWALFromSnapshot` builds of them,
become the keep's open arm in C12's form `WOc γw v w S` (the WAL's abstract state `w` and raft's restart state `S`),
the metadata read-only at the member's id beside it (the function's log line reads the open's `meta` after the
catch-up, which may replace the record's), and the keep's tie of raft's restart state to the WAL's last read
(`wal.crashImageR`, C12's pre; ledger `b366ee4bed`) and the last read's certificate at the data store's names
(`walReadOk`, G2, ledger `ff60a98f1c`), and the read's base at most the open's snapshot index (G1's amendment,
`a7af6c2420`). The certificates are at the data store's names the keep is tied to (`W.sdAt γw γd γf`, ledger
`0365d995619`, S1: at untied names the law is false from a positive snapshot). A ghost step at any mask holding the WAL
store's invariant (ledger `7a924ef013f`, S4). -/
abbrev walR.toC.law (R : ImgR GF) (W : RestartWI GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF)
    (cl : Cluster) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) : Prop :=
  ∀ (E : CoPset) (γw γd γf : GName) (w hp : Loc) (esl : GoSlice) (sp mp : Loc) (so : Option SnapC) (r : Option Nat) (md : Robust.WalMeta),
    (↑walStoreRN : CoPset) ⊆ E → (↑srvClusterN : CoPset) ⊆ E → (↑walHistKN : CoPset) ⊆ E ∖ ↑walStoreRN → recoveredSnapShape so →
    W.sdAt γw γd γf ∗ W.WO γw w (snapPairOf (so.map SnapC.model)) md ∗ W.readR γw w hp esl mp md ∗
      snapOptCC sp (DFrac.own 1) so ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      £ 1 ∗ isCluster cl srvClusterN ∗ (□ ∀ j, ⌜r = some j⌝ → R.WLb hG.goose_localGS γf j) ⊢ |={E}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      ∃ (wa : Robust.WalAbs) (S : RaftState) (cid : w64),
        WOc γw (bootstrappedWAL.mk cfg.Logger' true w hp esl sp mp) wa S ∗ mp ↦□ snapshotMetadata.mk id cid ∗
        ⌜walMetaAt wa id cid⌝ ∗ ⌜cl.bootLen ≤ (walLastRead wa).commit⌝ ∗
        ⌜∀ j, r = some j → j ≤ (walLastRead wa).commit⌝ ∗ □ wal.crashImageR cl S (walLastRead wa) ∗
        □ walReadOk cl (fun i => R.SD hG.goose_localGS γd γf (uint.nat i)) (walLastRead wa) ∗
        ⌜(walLastRead wa).b ≤ uint.nat (snapPairOf (so.map SnapC.model)).1⌝

/-- **The open WAL's rows after the catch-up** (I-W, I-R, I-CU; DRAFT for raftcrash; re-cut of 2026-12-11, approved
by the coordinator; corrected 2026-12-11 by the coordinator and raftcrash): from the open WAL in C12's form
`WOc γw v w S` at the record `v` (after `catchUpWithBackend` at the backend index `i`, `CU w i`: walcu's catch-up
fact, in C12's post), an open WAL `h` at the record's handle with `wal.restartOkL` at the member's id and some cluster
id, the area's share, the record's read rows `walRecRows`, the read's facts and the hand-off form `WOh` (which keeps
raft's state for `codeR_restart.law`). Every use of the keep's contents is here, so that the `raftOpen`→`walOpen`
merge (E) stays inside this law. A ghost step (no Go call) at any mask holding the WAL store's invariant (ledger
`7a924ef013f`, S4).

The read's facts: `walReadFacts σ`, a zero base term at base 0, a positive term past index 0, and what `CU w i` gives, the backend index within the
records' base and commit. **Not** here (coordinator 2026-12-11): `bootLen ≤ σ.commit` is false of a WAL holding only a
snapshot record (a crash between `SaveSnapshot` and `Save`: `ReadAll` reads an empty log, commit 0), undecided, the
walk's one premise `hBootLen`. `i = 0 ∨ σ.hs.Term' ≠ 0` is the keep's (raftcrash, via the coordinator: `crashImageR`'s
`StorageHoldsHF` and `raftState_termPos`, as `NewServerR.lean:342-353`). -/
abbrev walR.rows.law (W : RestartWI GF) (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF)
    (CU : Robust.WalAbs → w64 → Prop) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (cl : Cluster) :
    Prop :=
  ∀ (E : CoPset) (γw : GName) (v : bootstrappedWAL) (w : Robust.WalAbs) (S : RaftState) (i : w64),
    ∀ cid : w64, (↑walStoreRN : CoPset) ⊆ E → (↑srvClusterN : CoPset) ⊆ E → CU w i →
    WOc γw v w S ∗ v.meta' ↦□ snapshotMetadata.mk id cid ∗ ⌜walMetaAt w id cid⌝ ∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ £ 1 ∗ isCluster cl srvClusterN ⊢
      |={E}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ∃ (h : WalH GF) (σ : StorContents) (Hs : WalHist) (cid : w64),
      wal.restartOkL cfg id cid v.w' h σ Hs ∗ (∃ qp, walAreaHeld h.toWalA qp) ∗ walRecRows id cid σ v ∗
      ⌜walReadFacts σ ∧ (σ.b = 0 → σ.base.term' = W64 0) ∧ σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧
        (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
        -- (ledger `cd060c2ad5`, I-W) the read's hard state commits the boot log (`Bootstrap` commits it; the first
        -- `Ready` saves `Commit = bootLen` with the boot entries in one `Save`)
        cl.bootLen ≤ σ.commit⌝ ∗
      W.WOh γw v.w' h σ Hs i ∗ srvRtCert cl i σ.hs.Term'

/-! C12's handle laws (`CatchUpWI`, walcu's text of 2026-12-12; ledger `b366ee4bed`): the open WAL `WOc` split into
the handle `WOw` and the record's rows at the WAL's last read, and the seven calls `catchUpWithBackend` makes on it. -/

/-- **The bootstrapped WAL record's rows C12 reads and rewrites** (I-W, I-R): `walRecRows` without the metadata
(read-only, beside it; arm B's reopen gives the new pointer at the same ids, `cu.reopen`). -/
def walRecRowsC (σ : StorContents) (v : bootstrappedWAL) : IProp GF :=
  iprop((∃ co : Option CSC,
      ownSnapCC v.snapshot' (DFrac.own 1) ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩) ∗
    hsOpt v.st' σ.hs ∗ entsPtsZ true v.ents' DFrac.discard σ.ents)

/-- **An owned `walpb.Snapshot` at `sp` of metadata `md`, its `ConfState` field at `pc`** (I-W: the catch-up's
snapshot argument, owned by the calling thread, its conf state `csOwnP pc` included; route O with the pointer pinned,
ledger `76f746ec006` and `d04457605bc` (G8)). The caller constructs a literal without AutoLeave,
with a present bounded configuration. Keep the encoding equality across the call. -/
def walSnapOwnInP (sp pc : Loc) (md : SnapshotMetadataM) : IProp GF :=
  walSnapOwnAtP walSrvMr pc sp md false true

/-- **The open WAL's split** (I-W, I-R; ghost): `WOc` is the handle and the record's rows at the last read. -/
abbrev cu.split.law (C : CatchUpWI GF) (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF) :
    Prop :=
  ∀ (γw : GName) (v : bootstrappedWAL) (w : Robust.WalAbs) (S : RaftState),
    WOc γw v w S ⊣⊢ ∃ σ : StorContents, C.WOw γw v.w' w S σ ∗ walRecRowsC σ v ∗ ⌜σ = walLastRead w⌝

/-- **The open WAL is made** (I-W; ghost): C12's handle holds an opened WAL, whose abstract state is `.made` (the
catch-up's write `catchUpRelR` relates made states). -/
abbrev cu.made.law (C : CatchUpWI GF) : Prop :=
  ∀ (γw : GName) (wl : Loc) (w : Robust.WalAbs) (S : RaftState) (σ : StorContents),
    C.WOw γw wl w S σ ⊢ ⌜∃ md H m, w = .made md H m⌝

/-- **Raft's view at the catch-up** (I-R; ghost, one opening of the keep's `raftState S`; raft's
`raftState_bootFixCommit` and `raftState_bootFixLog`): given the committed entry `e` at the backend's index `ci`
and raft's commit certificate at the saved raft term, (a) raft's commit is below `ci` when its log does not hold
`e` there (the boot law's case-(B) premise), and (b) when it does, raft's durable log is committed through `ci`
(arm A's read certificate, E8-CU). -/
abbrev cu.raftView.law (C : CatchUpWI GF) (cl : Cluster) : Prop :=
  ∀ (γw : GName) (wl : Loc) (w : Robust.WalAbs) (S : RaftState) (σ : StorContents) (l : List LogEntry)
    (ci : Nat) (e : LogEntry) (rt c : w64) (E : CoPset),
  ↑srvClusterN ⊆ E → ↑(nroot .@ "etcdWalStoreR") ⊆ E → 0 < ci → ci < 2 ^ 64 → l[ci - 1]? = some e → uint.Z S.base.index' < ci →
  ci ≤ uint.nat c → rt ≠ W64 0 →
  C.WOw γw wl w S σ ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ £ 1 ∗ isCluster cl srvClusterN ∗ isCommittedLogLb cl l ∗ committedAtTerm cl srvClusterN rt c ⊢
    |={E}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ C.WOw γw wl w S σ ∗
      ⌜plogTermAt S.base S.ents (W64 ci) ≠ some e.term → uint.nat S.commit < ci⌝ ∗
      (⌜plogTermAt S.base S.ents (W64 ci) = some e.term⌝ -∗
        ∃ fp : List EntryM, ⌜FullOk S.base fp ∧ ci ≤ (fp ++ S.ents).length⌝ ∗
          isCommittedLogLb cl (strip ((fp ++ S.ents).take ci)))

/-- **Arm A's `Save(st, nil)`** (I-W, I-CU; `bootstrap.go:815-817`): `st` raises the commit above the last read's;
the history gains the read `{σ with hs := st}`, tied by the boot law (`keepTie_save_raise`). `nil` by etcdSQ. -/
abbrev cu.saveRaise.law (R : ImgR GF) (W : RestartWI GF) (C : CatchUpWI GF) (cl : Cluster) : Prop :=
  ∀ (γw γd γf : GName) (wl : Loc) (w : Robust.WalAbs) (S : RaftState) (σ : StorContents) (p : Loc) (st : HardStateM),
  σ.commit < uint.nat st.Commit' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ C.WOw γw wl w S σ ∗
      walHsIn p st ∗ Robust.bootFixOf cl S { σ with hs := st } ∗ W.sdAt γw γd γf ∗
      walReadOk cl (fun i => R.SD hG.goose_localGS γd γf (uint.nat i)) { σ with hs := st } }}
    (App (App (Val (wl @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"Save"))
      (Val #p)) (Val #(slice.nil)))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ walHsIn p st ∗
      ∃ w' : Robust.WalAbs, C.WOw γw wl w' S { σ with hs := st } ∗
        ⌜∀ md H m, w = .made md H m → w' = .made md (H ++ [{ σ with hs := st }]) m⌝ }}

/-- **Arm B's `SaveSnapshot`** (I-W, I-CU; `bootstrap.go:826`): a snapshot record above the commit; the read is
unchanged (`keepTie_snap_above`); `SaveSnapshot` syncs itself. The snapshot is owned, its conf state at `pc`, and given
back at the same `pc` (route O, ledger `76f746ec006`; G8, `d04457605bc`): the catch-up then hands `&cs` to raft's
`EnsureConfState` through `sn`. Realized by the WAL's pinned owned `SaveSnapshot` (pbfrac-2). (WAL lead 18, the
coordinator's ruling after #92 7675654883) The caller's facts of the snapshot, carried for the store's certificate of
its record: valid in the cluster (`catchUp_snapValid`) and its index certified by the member's hook (`R.SD`, at the
store's names `W.sdAt`). -/
abbrev cu.snap.law (R : ImgR GF) (W : RestartWI GF) (C : CatchUpWI GF) (cl : Cluster) : Prop :=
  ∀ (γw γd γf : GName) (wl : Loc) (w : Robust.WalAbs) (S : RaftState) (σ : StorContents) (sp pc : Loc)
    (md : SnapshotMetadataM),
  σ.commit < uint.nat md.Index' → uint.nat md.Index' < 2 ^ 61 →
  (walSrvMr.encSnap md false).length < 2 ^ 40 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ C.WOw γw wl w S σ ∗
      walSnapOwnInP sp pc md ∗ snapshotValid cl (SnapshotM.mk [] md) ∗ W.sdAt γw γd γf ∗
      □ R.SD hG.goose_localGS γd γf (uint.nat md.Index') }}
    (App (Val (wl @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"SaveSnapshot"))
      (Val #sp))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ walSnapOwnInP sp pc md ∗
      ∃ w' : Robust.WalAbs, C.WOs γw wl w' S σ md ∗
        ⌜∀ md' H m, w = .made md' H m → w' = .made md' (H ++ [σ]) (H ++ [σ]).length⌝ }}

/-- **Arm B's `Save(st, nil)` after its snapshot record** (I-W, I-CU; `bootstrap.go:829-831`): `st.Commit = ci`
(the record's index); the history gains the read at the new snapshot, tied by the boot law
(`keepTie_snap_save`), from `cu.snap`'s `WOs`. -/
abbrev cu.saveSnap.law (R : ImgR GF) (W : RestartWI GF) (C : CatchUpWI GF) (cl : Cluster) : Prop :=
  ∀ (γw γd γf : GName) (wl : Loc) (w : Robust.WalAbs) (S : RaftState) (σ : StorContents) (p : Loc) (st : HardStateM)
    (md : SnapshotMetadataM),
  σ.commit < uint.nat md.Index' → st.Commit' = md.Index' →
  let σ' : StorContents := ⟨st, some (SnapshotM.mk [] md), entryID.mk md.Term' md.Index', []⟩
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ C.WOs γw wl w S σ md ∗
      walHsIn p st ∗ Robust.bootFixOf cl S σ' ∗ W.sdAt γw γd γf ∗
      walReadOk cl (fun i => R.SD hG.goose_localGS γd γf (uint.nat i)) σ' }}
    (App (App (Val (wl @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"Save"))
      (Val #p)) (Val #(slice.nil)))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ walHsIn p st ∗
      ∃ w' : Robust.WalAbs, C.WOw γw wl w' S σ' ∗
        ⌜∀ md' H m, w = .made md' H m → w' = .made md' (H ++ [σ']) m⌝ }}

/-- **`Sync()`** (I-W, I-CU; `bootstrap.go:818, 832`): the mark raised to the end (`keepTie_raise`). -/
abbrev cu.sync.law (C : CatchUpWI GF) : Prop :=
  ∀ (γw : GName) (wl : Loc) (w : Robust.WalAbs) (S : RaftState) (σ : StorContents),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ C.WOw γw wl w S σ }}
    (App (Val (wl @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"Sync")) (Val #()))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗
      ∃ w' : Robust.WalAbs, C.WOw γw wl w' S σ ∗ ⌜∀ md H m, w = .made md H m → w' = .made md H H.length⌝ }}

/-- **Arm B's `Close()`** (I-W; `bootstrap.go:835`): a WAL synced to its whole raw history closes into the keep's
closed arm (`keepClosed`, `walFilesK` synced to `|Hs|`). -/
abbrev cu.close.law (C : CatchUpWI GF) : Prop :=
  ∀ (γw : GName) (wl : Loc) (md : Robust.WalMeta) (H : List StorContents) (S : RaftState) (σ : StorContents),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
      C.WOw γw wl (.made md H H.length) S σ }}
    (App (Val (wl @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"Close")) (Val #()))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ C.WCc γw (.made md H H.length) S }}

/-- **Arm B's reopen** (I-W, I-R, I-CU; `openWALFromSnapshot(cfg, sn)`, `bootstrap.go:839, 848-889`): from the
closed WAL at a snapshot argument whose pair is the last read's base, the open WAL at a new handle (the pin
records the new Open pair), the read-back rows of the last read, the metadata pointer at the same ids; the
history unchanged or grown by `RecordSnapshotDrop`'s record (the same read). `Fatal`s are exits. -/
abbrev cu.reopen.law (C : CatchUpWI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ (γw : GName) (w : Robust.WalAbs) (S : RaftState) (σ : StorContents) (sp : Loc) (dq : DFrac) (so : Option SnapC)
    (mp : Loc) (id cid : w64),
  cfg.UnsafeNoFsync' = false → σ = walLastRead w → walMetaAt w id cid →
  snapPairOf (so.map SnapC.model) = (σ.base.index', σ.base.term') →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      snapOptCC sp dq so ∗ C.WCc γw w S ∗ mp ↦□ snapshotMetadata.mk id cid }}
    (App (App (Val (@! openWALFromSnapshot)) (Val #cfg)) (Val #sp))
  {{ (wl hp : Loc) (esl : GoSlice) (sp' mp' : Loc),
      RET (PairV (PairV (PairV (PairV #wl #hp) #esl) #sp') #mp');
      ⌜sp' = sp⌝ ∗ snapOptCC sp dq so ∗ mp' ↦□ snapshotMetadata.mk id cid ∗
      ∃ w' : Robust.WalAbs, C.WOw γw wl w' S σ ∗
        hsOpt hp σ.hs ∗ entsPtsZ true esl DFrac.discard σ.ents ∗
        ⌜w' = w ∨ ∀ md H m, w = .made md H m → w' = .made md (H ++ [σ]) (H ++ [σ]).length⌝ }}

/-- C12's laws together (a field of the walk's hypotheses beside `RestartWI`'s). -/
structure CatchUpLaws (R : ImgR GF) (W : RestartWI GF) (C : CatchUpWI GF) (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF)
    (cl : Cluster) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop where
  split : cu.split.law C WOc
  made : cu.made.law C
  raftView : cu.raftView.law C cl
  saveRaise : cu.saveRaise.law R W C cl
  snap : cu.snap.law R W C cl
  saveSnap : cu.saveSnap.law R W C cl
  sync : cu.sync.law C
  close : cu.close.law C
  reopen : cu.reopen.law C cfg

end specs

section hyps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The restart walk's hypotheses** (I-W, I-R, I-B, I-S, I-CU; pieces 2-4 take them; their owners prove them): the
WAL's calls over the code's handle and the open WAL's rows after the catch-up (raftcrash), the data store's
`bootstrapBackend` at its restart mode `DM` (D1, kveq), C12 (walcu) and `codeR_restart.law` (raftcrash), at the
generation `hG.goose_localGS`, the member's configuration `cfg`, cluster names `γ` and id `id`. -/
structure RestartHyps (R : ImgR GF) (W : RestartWI GF) (DM : RestartDM GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF) (CU : Robust.WalAbs → w64 → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64) (rd : Bool) : Prop where
  wExist : walR.Exist.spec R cfg
  wUnsaved : walR.Unsaved.spec R cfg
  wDirW : walR.dirW.spec R cfg
  wOpen : walR.open.spec R W cfg
  wToC : walR.toC.law R W WOc γ.cl cfg id
  wRows : walR.rows.law W WOc CU cfg id γ.cl
  /-- I-F, I-B. The store chooses the handles for the member and snapshot paths.
  The walk uses them in creation order and retains the same generation names. -/
  dDirs : ∃ (M S : GName → GName → IProp GF),
    dataR.touchDir.spec R cfg M ∧ dataR.bootstrapSnapshot.spec cfg M S ∧
      dataR.bootstrapBackend.spec R W DM cfg γ S rd
  dProbe : dataR.memberWritable.spec DM cfg
  /-- I-S. D61 establishes the live snapshot directory handle when the store begins running. -/
  dSnapDir : ∀ (γd γf : GName) (γB : backend.BNames) (i : Fs.Ino) (D : backend.Data),
    DM.Qd γd γf γB i D ⊢ DM.Qd γd γf γB i D ∗
      ∃ γs : GName, ⌜γ.snapLoc id = some γs⌝ ∗
        snapDirInvH (config.snapDirOf cfg.DataDir') γs (srvImageM γ) (DM.Rm γd γf)

/-- **The restart walk's hypotheses at split-share `q`, installed `Pr`, link cert `LkP`, and hook-cert law `HkOk`**
(selected-owner restart port; exact twin of `RestartHyps` using `dataR.bootstrapBackend.specPrQ`). -/
structure RestartHypsPrQ (R : ImgR GF) (W : RestartWI GF) (DM : RestartDM GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF) (CU : Robust.WalAbs → w64 → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64) (rd : Bool) (q : Qp)
    (Pr : ReqNames → ApplyNames → GMap GoString backend.BktData → IProp GF)
    (LkP : ReqNames → TLink GF → IProp GF)
    (HkOk : ReqNames → ApplyNames → backend.BParams → (backend.Data → IProp GF) → Prop := fun _ _ _ _ => True)
    (QdAt : ApplyNames → GName → GName → backend.BNames → Fs.Ino → backend.Data → IProp GF :=
      fun _ => DM.Qd) : Prop where
  wExist : walR.Exist.spec R cfg
  wUnsaved : walR.Unsaved.spec R cfg
  wDirW : walR.dirW.spec R cfg
  wOpen : walR.open.spec R W cfg
  wToC : walR.toC.law R W WOc γ.cl cfg id
  wRows : walR.rows.law W WOc CU cfg id γ.cl
  dDirs : ∃ (M S : GName → GName → IProp GF),
    dataR.touchDir.spec R cfg M ∧ dataR.bootstrapSnapshot.spec cfg M S ∧
      dataR.bootstrapBackend.specPrQ R W DM cfg γ S rd q Pr LkP HkOk QdAt
  dProbe : ∀ γA, dataR.memberWritable.spec { DM with Qd := QdAt γA } cfg
  dSnapDir : ∀ (γA : ApplyNames) (γd γf : GName) (γB : backend.BNames) (i : Fs.Ino) (D : backend.Data),
    QdAt γA γd γf γB i D ⊢ QdAt γA γd γf γB i D ∗
      ∃ γs : GName, ⌜γ.snapLoc id = some γs⌝ ∗
        snapDirInvH (config.snapDirOf cfg.DataDir') γs (srvImageM γ) (DM.Rm γd γf)

end hyps

end Skel
end etcd_dist
end EtcdGrove
end Perennial
