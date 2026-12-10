/- Lean-first (no Rocq counterpart).

**The laws of `bootstrap`'s plain first start over a first start's leftovers** (#85 route A, steps A2/A3, 2026-12-10;
`wal.bootResLeftD`, `BootLeft.lean`, in place of `wal.bootRes`). Defs tier: law statements, and one lemma over a spec
(`bootLeft.backend_of_spec`). The theorem over them is `bootstrap.wp_proof_distG` (`bootstrapDistG.lean`).

The shapes are `robust/BootFirstG.lean`'s (the crash first start's generic laws) at the **plain** mode (`bootOk`, i.e.
`bootOkK … none`): every piece of the file system between two calls is a generic resource, the start is
`wal.bootResLeftD cfg`, and the WAL side after `wal.Exist`'s `false` (or after `Discard`) is
`bootLeft.walPartU cfg` (`BootLeftWalU.lean`: the plain `bootFs.walPart cfg` with the WAL directory's view one `Exist`
may answer `false` on, which `bootstrapStorage.spec_freshU` takes), the snapshot's outputs the plain rows `bootOk` needs
(`snapFreeAll`, `snap.snapDirOwn`, `srvRestartDirs`, as `bootstrapSnapshot.spec_fresh` gives them). Go at the etcd fork
pin (`server/etcdserver/bootstrap.go:53-130`):

* `TouchDirAll(DataDir)` (`:64`): `bootLeft.touchD.law` on `wal.bootResLeftD cfg` (`bootLeft.touchData.law`, the twin
  of `bootFs.touchData.law`): the data directory exists, its `.touch` is truncated and removed (`IsDirWriteable`);
* `TouchDirAll(MemberDir())` (`:68`): `bootLeft.touchM.law` (the twin of `bootFs.touchMember.law`): `member` made or
  probed; the WAL side `Fw` and the snapshot's input `Fsn`;
* `bootstrapSnapshot` (`:72`): `bootLeft.snap.law`, through `bootstrapSnapshot.spec`'s `.lent` mode at a found
  snapshot directory (`bootSnapPre`'s `some`), the backend file's side `Fx0`;
* `wal.Exist(WALDir())` (`:77`): `bootLeft.walExist.law` (the twin of `bootFs.walExist.law`): `false` (no WAL, or a
  blank WAL whose name is not durable, `walAreaUnnamedA`), or `true` on a blank WAL (`walAreaBlankA`/`walAreaUnnamedA`);
* the blank WAL (`:78-100`): `wal.Unsaved` (`bootLeft.unsaved.law`: `(true, nil)`; its other arms run the `haveWAL`
  path, `bootLeft.haveBackend/haveDirW/haveTorn.law`, which ends in `Fatal` as `BootFirstG` has it),
  `removeBackendDurably` (`bootLeft.rmBackend.law`), `wal.Discard` (`bootLeft.discard.law`): the same state as
  `Exist`'s `false`;
* `bootstrapBackend(cfg, false)` (`:83`): `bootLeft.backend.law` on the open's input `Fx k`, `bootstrapBackend.spec`'s
  first-start post at the plain mode (and its error arm). From `bootstrapBackend.specFirstGen` with the leftover database
  valid (`bootLeft.backend_of_spec`: the open's wand at `.plain`, `newFileM … .plain = fileHolds`); **not** for
  `dbLeft`'s interrupted-`init` arms (`bbolt.initLeft`, `bbolt.fileInitC`): no plain bbolt `Open` spec re-initializes
  a file, so those arms are the separate law `bootLeft.dbInit.law` (trusted item A4 of #85's plan, to be proved over
  bbolt's `Open`/`init` code, `Open/InitRedo.lean`; Go: bbolt `db.go:823-866`'s `needsInit`, `TestOpen_InterruptedInit`,
  `issues/bbolt-init-not-crash-safe.md`).

`bootLeft.fs.law` bundles them: from the leftovers, some intermediate resources at which every law holds, indexed (from `TouchDirAll(MemberDir())` on) by
what the leftovers were (the WAL area and its case: `BootLeftStates.lean`), so that the WAL side and the data side
agree on it.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeft
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapshot
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapFirstStart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftWalU

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`TouchDirAll(lg, cfg.DataDir)` on `F0`**: an error, or `F0` again. -/
abbrev bootLeft.touchD.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (F0 : IProp GF) : Prop :=
  ∀ (lg : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗ F0 }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg))
      (Val #cfg.DataDir'))
  {{ (err : GoInterface), RET #err; ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∨ ⌜err = interface.nil⌝ ∗ F0 }}

/-- **`TouchDirAll(lg, cfg.DataDir)` on a first start's leftovers** (`bootFs.touchData.law`'s twin): an error, or the
leftovers again. True of Go: the data directory is a root (it exists), so `TouchDirAll`
(`client/pkg/fileutil/fileutil.go:49-85`) checks its mode, syncs its parent and probes it (`IsDirWriteable`:
`WriteFile` of `.touch`, which truncates a leftover probe, then `Remove`): `dataLeft`'s `.touch` is gone after it,
every other name as it was. -/
abbrev bootLeft.touchData.law : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster),
    bootLeft.touchD.law cfg (wal.bootResLeftD (GF := GF) cfg cl)

/-- **`TouchDirAll(lg, cfg.MemberDir())` from `F0`** (`bootFs.touchMember.law`'s twin): an error, or, at some index
`p` of the intermediate states (the WAL area and its case, `BootLeftStates.lean`), the WAL side `Fw p` and the
snapshot's input `Fsn p`. -/
abbrev bootLeft.touchM.law {ρ : Type _} (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (F0 : IProp GF)
    (Fw Fsn : ρ → IProp GF) : Prop :=
  ∀ (lg : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗ F0 }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg))
      (Val #(path.joinModel [cfg.DataDir', go!"member"])))
  {{ (err : GoInterface), RET #err;
      ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∨ ⌜err = interface.nil⌝ ∗ ∃ p : ρ, Fw p ∗ Fsn p }}

/-- **`bootstrapSnapshot(cfg)` on `Fsn`** (`bootstrapSnapshot.spec_fresh`'s post at a found snapshot directory): the
snapshotter, every snapshot index's name free, the snapshot directory's right, the two directories' restart rows, and
the backend file's side `Fx0` (in place of `backend.fileFree`: `db` may hold a leftover). -/
abbrev bootLeft.snap.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fsn Fx0 : IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗ Fsn }}
    (App (Val (@! bootstrapSnapshot)) (Val #cfg))
  {{ (ss : Loc), RET #ss;
      snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
      snapFreeAll (snap.snapDBPath (config.snapDirOf cfg.DataDir')) ∗
      snap.snapDirOwn (snap.snapDBPath (config.snapDirOf cfg.DataDir')) ∗
      srvRestartDirs cfg.DataDir' ∗ Fx0 }}

/-- **`wal.Exist(cfg.WALDir())` on `Fw`** (`bootFs.walExist.law`'s twin, with the backend file's side `Fx0`): `false`
(no WAL, or a blank one whose name is not durable and is not at `dir`), giving the WAL part `bootLeft.walPartU cfg`
(`bootstrapStorage.spec_freshU`'s input) and the backend open's input `Fx k`; or `true` (a blank WAL an earlier attempt
left), `Ft`. -/
abbrev bootLeft.walExist.law {κ : Type} (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (Fw Fx0 : IProp GF) (Fx : κ → IProp GF) (Ft : IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ Fw ∗ Fx0 }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #cfg.DedicatedWALDir'))
  {{ (b : Bool), RET #b;
      ⌜b = false⌝ ∗ bootLeft.walPartU cfg ∗ (∃ k, Fx k) ∨ ⌜b = true⌝ ∗ Ft }}

/-- **`wal.Unsaved(cfg.Logger, cfg.WALDir())` on `Ft`** (`bootFirstG.unsaved.law`'s shape): `(true, nil)` and `Fu`; or
`(false, nil)` and `Fh`; or an error and `Fe`. Over a blank WAL (`walFilesRC`, its incarnation clean) Go answers
`(true, nil)` (`unsaved.go:36-94`: `Create`'s three records, then the preallocated zeros read as `io.EOF`); the other
two arms are `BootFirstG`'s, for a prover that wants them. -/
abbrev bootLeft.unsaved.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Ft Fu Fh Fe : IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗ Ft }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #cfg.Logger'))
      (Val #cfg.DedicatedWALDir'))
  {{ (b : Bool) (err : GoInterface), RET (PairV #b #err);
      ⌜b = true ∧ err = GoInterface.nil⌝ ∗ Fu ∨ ⌜b = false ∧ err = GoInterface.nil⌝ ∗ Fh ∨
      ⌜err ≠ GoInterface.nil⌝ ∗ Fe }}

/-- **The `haveWAL` path after `Unsaved`'s other arms, its backend**: `bootstrapBackend(cfg, true)` on `Fh`: an error,
or `Fh1` at the record `bkl` (`bootFirstG.haveBackend.law`'s shape). -/
abbrev bootLeft.haveBackend.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fh : IProp GF)
    (Fh1 : Loc → IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗ Fh }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ Fh1 bkl }}

/-- **The `haveWAL` path, the WAL directory's probe**: `fileutil.IsDirWriteable(cfg.WALDir())` on `Fh1 bkl`. -/
abbrev bootLeft.haveDirW.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fh1 Fh2 : Loc → IProp GF) :
    Prop :=
  ∀ bkl : Loc,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fh1 bkl }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #cfg.DedicatedWALDir'))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ Fh2 bkl }}

/-- **The `haveWAL` path ends in `Fatal`**: `bootstrapWALFromSnapshot(cfg, bkl)` on `Fh2 bkl` does not return. -/
abbrev bootLeft.haveTorn.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fh2 : Loc → IProp GF) : Prop :=
  ∀ bkl : Loc,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗ Fh2 bkl }}
    (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bkl))
  {{ (bw : Loc) (err : GoInterface), RET (PairV #bw #err); False }}

/-- **`removeBackendDurably(cfg)` on `Fu`** (`bootstrap.go:285`): an error, or `Fv` (the backend file gone, the
snapshot directory synced). -/
abbrev bootLeft.rmBackend.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fu Fv : IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗ Fu }}
    (App (Val (@! removeBackendDurably)) (Val #cfg))
  {{ (err : GoInterface), RET #err; ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∨ ⌜err = interface.nil⌝ ∗ Fv }}

/-- **`wal.Discard(cfg.Logger, cfg.WALDir())` on `Fv`** (`unsaved.go:103`: the WAL renamed to `wal.tmp`, synced): an
error, or the state `walExist.law`'s `false` arm gives (the plain WAL part, the open's input). -/
abbrev bootLeft.discard.law {κ : Type} (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fv : IProp GF)
    (Fx : κ → IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗ Fv }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Discard)) (Val #cfg.Logger'))
      (Val #cfg.DedicatedWALDir'))
  {{ (err : GoInterface), RET #err;
      ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∨ ⌜err = interface.nil⌝ ∗ bootLeft.walPartU cfg ∗ (∃ k, Fx k) }}

/-- **`bootstrapBackend(cfg, false)` on the open's input `Fx`** (`bootstrapBackend.spec_fresh`'s post, with the error
arm): an error, or the record `bk` with `bootOk`'s backend rows, the constructor's post over the data `D` it leaves
(plain mode), and one write-back token. -/
abbrev bootLeft.backend.law [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF) (Fx : IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos cl ∗ Fx ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
      ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data),
        bkl ↦ bk ∗ ⌜bk.snapshot' = null ∧ bootBackendData γA d D⌝ ∗
        bootBackendRows cfg bk γA cil d cl (Lk := Lk) ∗ bootBackendNew cl N γA d D (Ir := Ir) ∗
        backend.wbTok d.γB }}

/-- (#85, F12 (D1), bdD3, 2026-12-10) **`bootstrapBackend`'s caller resources** (`bootLeft.backend.law`'s pre less
the open's input): the feature gate, `ETCD_VERIFY` off, the term fact, the caller's link and row. `bootstrap.specDist`'s
pre has them once; the first-start open (`bootLeft.backend.law`) and the `haveWAL` path's `bootstrapBackend(cfg, true)`
(`bootLeft.fs.law`'s `haveBackend` item, case (D)) are exclusive arms, so each is given them whole. (bdT0, 2026-12-10)
Also the claims on every index's `.snap.db` name, free (`snapFreeAll`, `bootstrapSnapshot`'s post): the `haveWAL` path,
which never returns, lends them to `bootstrapBackend(cfg, true)`'s `ValidSnapshotEntries` as `snapNoDbs`
(`walFilesTornF`, `ValidSnapshotEntriesTornFresh.lean`). -/
def bootLeft.haveRes (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF) : IProp GF :=
  iprop((⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
    ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos cl ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗
    snapFreeAll (snap.snapDBPath (config.snapDirOf cfg.DataDir')))

section inst
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **An interrupted bbolt `init`'s leftover at the inode `i`** (`dbLeft`'s first two arms, at any `blank`): the
bytes of an interrupted `init` (`bbolt.initLeft`), given whole and durable, or bbolt's crash record of one
(`bbolt.fileInitC`). -/
def bootLeft.dbInitArms (i : Fs.Ino) : IProp GF :=
  iprop((∃ (m : Fs.OsMeta) (bs : List w8), Fs.osMeta i (DFrac.own 1) m ∗
      Fs.osBytes i 0 (DFrac.own 1) (bs.map Fs.durB) ∗
      ⌜m.maps = ∅ ∧ m.size = bs.length ∧ m.lo = bs.length ∧ m.hi = bs.length ∧ bbolt.initLeft bs⌝) ∨
    bbolt.fileInitC i)

end inst

/-- **The backend's name holds an interrupted `init`'s leftover** (at the program's instances): the claim on the name
`path` naming the file `i` (`backend.nameAtF`, as `backend.fileHolds`'s file case), and `bootLeft.dbInitArms i`. -/
def bootLeft.dbInitAt (path : GoString) : IProp GF :=
  backend.onFs iprop(∃ i : Fs.Ino, backend.nameAtF path i ∗ bootLeft.dbInitArms i)

/-- **LAW (#85 item A4, isolated): `bootstrapBackend(cfg, false)` over an interrupted bbolt `init`'s leftover** at the
backend's path: as over a free name (`bootstrapBackend.spec_fresh`). True of Go: bbolt's writable `Open` sees a file
it must initialize (`needsInit`, bbolt `8ca0aa7` `db.go:823-866`: a short file, or no valid meta page) and runs `init`
again, which writes the empty database (`TestOpen_InterruptedInit`, `issues/bbolt-init-not-crash-safe.md`); a
`fileInitC` file is either re-initialized or is `init`'s whole image, the empty database at txid 1; from there
`bootstrapBackend` is the fresh path (`fileutil.Exist` true only makes `beExist` run `schema.Validate`, which on no
storage version and term 0 warns and returns `nil`, `schema/schema.go:35-44,92-107`). Not provable from today's
specs: bbolt's plain (caller-mode) `Open` takes `nameHolds` (a valid database or an absent name), and has no arm that
re-initializes; a caller-mode re-init arm of the proved `Open` (`Open/InitRedo.lean` has the pieces) would discharge
it through `bootstrapBackend`'s first-start proof at that arm. -/
abbrev bootLeft.dbInit.law : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF),
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  bootLeft.backend.law cfg N cl Lk Ir (bootLeft.dbInitAt (config.backendPathOf cfg.DataDir'))

/-- **The file-system laws of a plain first start over a first start's leftovers**, bundled: at the configurations
`bootstrap.specDist` covers, from `wal.bootResLeftD cfg` some intermediate resources (the WAL side `Fw`, the
snapshot's input `Fsn`, the backend file's side `Fx0`, the open's inputs `Fx k`, the blank WAL's states `Ft`, `Fu`,
`Fv`, and the `haveWAL` path's `Fh`, `Fe`, `Fh1`, `Fh2`) at which each call's law holds (see the file header). -/
abbrev bootLeft.fs.law : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF),
  cfg.UnsafeNoFsync' = false → cfg.DataDir'.length < 2 ^ 60 → Fs.DirFits cfg.DataDir' →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  ∃ (ρ : Type 1) (κ : Type) (Fw Fsn Fx0 Ft Fu Fv Fh Fe : ρ → IProp GF) (Fx : κ → IProp GF) (Fh1 Fh2 : ρ → Loc → IProp GF),
    bootLeft.touchD.law cfg (wal.bootResLeftD (GF := GF) cfg cl) ∧
    bootLeft.touchM.law cfg (wal.bootResLeftD (GF := GF) cfg cl) Fw Fsn ∧
    (∀ p : ρ,
      bootLeft.snap.law cfg (Fsn p) (Fx0 p) ∧
      bootLeft.walExist.law cfg (Fw p) (Fx0 p) Fx (Ft p) ∧
      bootLeft.unsaved.law cfg (Ft p) (Fu p) (Fh p) (Fe p) ∧
      bootLeft.haveBackend.law cfg iprop((Fh p ∨ Fe p) ∗ bootLeft.haveRes cfg cl Lk Ir) (Fh1 p) ∧
      bootLeft.haveDirW.law cfg (Fh1 p) (Fh2 p) ∧
      bootLeft.haveTorn.law cfg (Fh2 p) ∧
      bootLeft.rmBackend.law cfg (Fu p) (Fv p) ∧
      bootLeft.discard.law cfg (Fv p) Fx) ∧
    (∀ k, bootLeft.backend.law cfg N cl Lk Ir (Fx k))

end laws

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open backend in
/-- **`bootLeft.backend.law` from `bootstrapBackend.spec`'s first-start arm (`bootstrapBackend.specFirstGen`) at the
plain mode**: an open's input `Fx`
on which `fileutil.Exist` answers (`b = false` only at `D0 = ∅`), whose data is a first start's pre-image
(`bkPreImage D0`: none, or the meta bucket alone), and which gives the plain open's file (`fileHolds path D0`:
`newFileM … .plain`). The general form of `bootstrapBackend.spec_fresh` (`Fx := fileFree`, `D0 := ∅`). -/
theorem bootLeft.backend_of_spec (h : bootstrapBackend.specFirstGen (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF) (Fx : IProp GF) (D0 : backend.Data) (xb : Prop)
    (h1 : cfg.DataDir'.length < 2 ^ 60) (h2 : bootCfgOk cfg) (h3 : N + 7 + bootWB ≤ backend.wbInit)
    (h4 : storage.dbOpensOk)
    (hEx : {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
      {{ (b : Bool), RET #b; Fx ∗ ⌜(b = false → D0 = ∅) ∧ (b = true → xb)⌝ }})
    (hPre : bkImage.bkPreImage D0)
    (hOpen : Fx ⊢ backend.fileHolds (config.backendPathOf cfg.DataDir') D0) :
    bootLeft.backend.law cfg N cl Lk Ir Fx := by
  iintro %Φ ⟨#Hpkg, #Hzlg, Hfg, #Hvoff, #Htp, HFx, HLB, HIr⟩ HΦ
  wp_apply (h cfg N cl Lk Ir Fx .plain D0
      (fun _ => iprop(True)) (fun _ => iprop(True)) xb h1 h2 h3 h4 hEx)
    $$ [Hfg HFx HLB HIr] as %bkl %err Hr
  · try dsimp only
    iframe Hfg HFx HLB HIr
    try iframe #
    isplitr
    · ipureintro; exact hPre
    isplitr
    · iintro Hf %P %W %Pk
      simp only [backend.newFileM]
      iapply backend.fileHolds_L
      iapply hOpen $$ Hf
    iintro !> %_
    iunfold bootIcLaw
    iintro !> %_ %_ %_ %_ %_
    simp only [BModeF.at, backend.kbIcM]
    itrivial
  iapply HΦ
  icases Hr with (⟨%hx, -⟩ | ⟨%Herr, %bk, %γA, %cil, %d, %D, %i0, Hbk, %hpure, Hrows, Hnew, Hwb⟩)
  · ileft; ipureintro; exact hx
  iright
  isplitr
  · ipureintro; exact Herr
  iexists bk, γA, cil, d, D
  iframe Hbk Hwb
  isplitr
  · ipureintro; exact ⟨hpure.1, hpure.2.1⟩
  isplitl [Hrows]
  · iapply bootBackendRows_mono
    iframe Hrows
    simp only [storage.openOutM]
    iintro ⟨Hp, -⟩
    iexact Hp
  rw [bootBackendNew_M]
  iExactEq Hnew
  simp [BModeF.at, BMode.tagOf]

end lemmas

end EtcdGrove
end Perennial
