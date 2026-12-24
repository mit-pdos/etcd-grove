/- Lean-first (no Rocq counterpart).

**The fresh path's operations, as hypotheses** (skeleton K2-boot, etcd-grove-d4 hSC, 2026-12-11; design
`notes/crash-dev/design.md` §3, §7 Tasks 1-2, with Task 1's findings F1-F5 (`m1-walu-handoff.md`) and Task 2's drafts
(`m1-datau-handoff.md`), shape S2). Each Go call of `bootstrap`'s fresh branches (fork `ffcd2bf6`, `bootstrap.go:52-158`)
that moves the member's abstract state is an `abbrev … .spec : Prop` over the components' interfaces, which are opaque
records here (`WalUI`, `DataUI`: Tasks 1 and 2 realize them). Where a call moves an abstract state it takes the
client's update in `osAUncX`'s shape (opened with `notCrashed`, committed without it; `Proof/os/SharedAuX.lean`) at the
component's client mask `M`, which holds the member invariant's namespace; `skel/MemberU.lean`'s accessors serve them.

Deployment premise (F3, `BootFirstComp`'s): the file system does not fail on the member's directories, carried by
the components' handles (`isWalStoreU`, `isDataStoreU`), so most calls below have no error arm. Exceptions (batch 3,
2026-12-11): `wal.Discard`, `wal.Create` (the WAL package's specs have unconditional error arms; DECISIONS.md "WAL
Discard/Create error arms", option (b)) and the two `TouchDirAll`s (coordinator's F-D4-1) have error arms, each leaving
the store's invariant intact; `bootstrap` returns the error and `MainBootOnly` returns on `NewServer`'s error without
panicking (`examples/etcd/dist/server/server.go:107-128`).

Defs tier: hypotheses (`abbrev … : Prop`), no proof. -/
module

public import Spec.errors.ErrPred
public import Spec.errors.ErrOf
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MemberU
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrap
public import Spec.fmt.ErrorOk

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section ifaces

/-- **The unborn WAL component's interface** (I-W, I-F; design §3 "the unborn representation", Task 1; `wal.go`,
`unsaved.go` at the fork). Opaque here; Task 1's `isWalStoreU` realizes it.
* `walProbeU γw` (WAL r2's finding 3, lead 2026-12-11): the store as `alloc` hands it out, not yet examined: the
  WAL may already be created (a crashed generation's `made md [] _`), so `Create` cannot take it (Go's `Create`
  fails at `wal.go:105-107`, `Exist(dir)`, and `bootstrapNewWAL` panics). `Exist` takes it and answers
  `isWalStoreU` (`false`) or `walSeenU` (`true`);
* `isWalStoreU γw`: the store at `γw`, examined and not created (after `Exist`'s `false`, or `Discard`'s success),
  exclusive: the invariant `inv ((∃ w, walAbsU γw ½ w ∗ walRepU w) ∨ crashed ∗ tok)`
  and the area's per-call resources (F2 (i): `osPathS`, `walAreaRes`, `osCallPerm`, `walUnlockedTok`);
* `walInvU γw`: its persistent part (the invariant), what the run keeps for a crash;
* `walSeenU γw`: `Exist`'s `true` answer (F1: a WAL directory is there, durably named or not), exclusive: it replaces
  `isWalStoreU γw` (F5, 2026-12-11: a duplicable answer let a client `Discard` and then call `Unsaved` on the stale
  answer, which Go answers `(false, ENOENT)`, `unsaved.go`'s `readWALNames`); `Unsaved` keeps it, `Discard` turns it
  back into `isWalStoreU γw`;
* `walHandleU γw h`: what `Create` gives at the handle `h` (the persistent `walHanded γw h` and the handle's volatile
  points-to, design §3);
* `walHandleHoU γw h`: the handover part of the handle (WAL helper's option (i), 2026-12-11): G2's
  `walU.serverRows.law` consumes `walHandleU γw h`, hands out the one-shot `walHistLendU` and returns this, which
  `ImgR.walHandover.spec` takes at `Start` (so the lend cannot be taken twice);
* `walHandedU γw`: the store's mark that `Create` committed (design §3's `walHanded`), handed to the client at the
  commit, which deposits it in the member invariant's arm `R`: from then on the store's abstract state is `made`,
  and a crash leaves it `made md [] _`;
* `walHistLendU γw hw`: the created WAL's empty history `walHistH hw [] true` as the store lends it to raft's durable
  invariant at `StartNode`'s durability allocation (`newRaftNode`, `bootstrap.go:677-681` at the fork pin `ffcd2bf6`; G2: `walU.histLend.law`,
  `walU.serverRows.law`, stated in G2's own specs file), the store keeping its files and `walAbsU ½` for its crash
  (I-W, I-R);
* `walHardU γw` (ledger 2026-12-11, "the fresh walk's torn first `Save`"): the store at a WAL whose first `Save` a
  crash tore, after `Unsaved` answered other than `(true, nil)` (robust case (D), WT-1, the mid-sector cut): Go keeps
  the WAL and takes `bootstrap`'s `haveWAL` path (`bootstrap.go:89-113`), which ends in an error or `Fatal`; with the
  data store's handle, `walU.backendHard.spec` takes it;
* `walHardBU γw bkl`: the same once `bootstrapBackend(cfg, true)` returned the record `bkl`
  (`walU.dirWHard.spec`, `walU.openHard.spec`);
* `M`: the mask the store serves its clients' updates at, holding `memberUN`. -/
structure WalUI [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] (GF : BundledGFunctors) where
  walProbeU : GName → IProp GF
  isWalStoreU : GName → IProp GF
  walInvU : GName → IProp GF
  walSeenU : GName → IProp GF
  walHandleU : GName → Loc → IProp GF
  walHandleHoU : GName → Loc → IProp GF
  walHandedU : GName → IProp GF
  walHistLendU : GName → WalH GF → IProp GF
  walHardU : GName → IProp GF
  walHardBU : GName → Loc → IProp GF
  M : CoPset

/-- **The data component's interface at boot stages** (I-B, I-F; design §7 Task 2, shape S2; `bootstrap.go:302-345`,
`backend.go`). Opaque here; Task 2's `isDataStoreU` realizes it.
* `isDataStoreU γd`: the store at `γd`, exclusive (the invariant over `dataAbsU γd ½` with `□ ∀ D ∈ db ∪ pend,
  bootStage D`, and the directories' per-call claims), **before the backend's open** (batch 3 item 5, the data helper's D2 finding):
  what `removeBackendDurably`, the two `TouchDirAll`s and `bootstrapSnapshot` take and give back (Go calls
  `removeBackendDurably` only before the open, `bootstrap.go:89-96` vs `:102`);
* `isDataStoreO γd`: the store **after the open** (`bootstrapBackend` turns `isDataStoreU` into it): its invariant's
  opened/moved arms, without the database file's claim, which the open backend holds; what `Finalize`, the backend's
  `Close` and `dataHandover` take and give back (one `isDataStoreU` cannot serve both sides: after the open,
  `removeBackendDurably`'s commit `d ↦ d.removed` could not close the opened arms);
* `isDataStoreUD γd`: the store's handle once the data directory is touched (data D3-12, lead 2026-12-11: the handles
  chain in Go's order, `TouchDirAll(DataDir)` → `TouchDirAll(MemberDir)` → `bootstrapSnapshot` → `bootstrapBackend`,
  `bootstrap.go:63` → `:67` → `:69` → `:101`, so the data directory's probe is known gone): `touchData`'s success gives
  it, `touchMember` takes it;
* `isDataStoreUS γd`: the store's handle once `bootstrapSnapshot` has run (data D3-14, lead 2026-12-11; Go's order
  `bootstrap.go:69` → `:75` → `:101`): `bootstrapSnapshot` gives it, `removeBackendDurably` takes and returns it,
  `bootstrapBackend` takes it (its snapshot directory is made and both probes are gone);
* `isDataStoreUM γd`: the store's handle once the member directory is made (data F-D4-6, lead 2026-12-11):
  `touchMember`'s success gives it, `bootstrapSnapshot` takes it (whose layer-1 modes need `member` made; Go's walk
  calls `TouchDirAll(cfg.MemberDir())` first, `bootstrap.go:67` before `:69`) and gives `isDataStoreU` back;
* `dataInvU γd`: its persistent part, what the run keeps for a crash;
* `backendU γd bk Lk γr k0 Ir cfg fin`: (indexed by the open's `cfg`, data's finding 2026-12-11: the rows are built at
  `bootstrapBackend(cfg, …)`'s `cfg` and read more than its directories, `storage.openLimit`, `UnsafeNoFsync`, the
  logger; Go passes `NewServer`'s one `cfg` through, `bootstrap(cfg)`; as `Lk`/`Ir`) (staged by `Finalize`, `fin`; data D3-3, lead 2026-12-11: an unstaged `Finalize` returning
  its own pre is unprovable, its callee spending a write-back token from a finite budget) the open backend's record `bk` (`isBackend` in crash mode at the payload `bootStage`), after
  `bootstrapBackend`, at the link `Lk` and row `Ir` its open allocated the consistent index's and the commit
  invariants at (batch 3 item 8, G2's F-Lk: G2's `serverRows` must say at which link/row the backend's rows are);
* `backendHoU γd bk Lk Ir cfg γB i0`: the open backend's handover part (data helper's D3 finding, lead 2026-12-11; the WAL's
  `walHandleHoU` precedent): G2's `dataU.serverRows.law` consumes `backendU` and returns this, handing the backend's
  open token `bOpen γB 1` to `NewServer`'s core (its reader pool, its error paths' `Close`, the built rows); it keeps
  the store's view and crash pieces, not `bOpen`, and `ImgR.dataHandover.spec` takes it at `Start`. `backendClose` and
  `Finalize` stay on `backendU` (which holds `bOpen`): they run before `NewServer`'s core, as in Go;
* `snapU γd ss`: the snapshotter `ss` over the member's `snap` directory, after `bootstrapSnapshot`;
* `finU γd bk be Lk Ir`: what `Finalize` (`bootstrap.go:584-599`) leaves of the open backend `bk` at its real backend `be`:
  the membership buckets it created (`members`, `members_removed`, `cluster`; `MustCreateBackendBuckets`,
  `schema/membership.go:171-178`) and the cluster's tie to `be` (`SetBackend`, `:588`), with the backend's exclusive
  rows the server needs, which G2's `dataU.serverRows.law` consumes (`backendU` keeps only the store's crash and
  `Close` pieces, for `dataHandover` and the error arms);
* `preFinU γd` (I-F, D3-13, lead 2026-12-11): **`Finalize` has not run in this generation**, exclusive and timeless.
  `alloc` mints it, the member invariant's arm `U` holds it (`memberInvU`'s `FU`), `Create`'s commit hands it to the
  code (`memberU_createUpd`), and `dataU.Finalize.spec` consumes it; `crashU` takes it from arm `U`. `Finalize` is the
  first write beyond the pre-`Create` image: Go runs `bootstrap`'s `cluster.Finalize` (`bootstrap.go:126`,
  `MustCreateBackendBuckets`, `schema/membership.go:171-178`) after `wal.Create` (`bootstrap.go:118`,
  `bootstrapNewWAL`) and before `NewServer`'s constructors (`NewAuthStore`'s auth revision, `server/auth/store.go:998-1020`,
  in `NewServer` after `bootstrap` returns); before it the backend holds only `bootstrapBackend`'s meta bucket
  (`bootstrap.go:322-345`). So while the store holds no `preFinU` back, a crash leaves a pre-`Create` backend
  (`dataCrashPU`);
* `cl`: the apply protocol's cluster the store's open is at (its certificate's `bootIcLaw cl`, the rows' `metaTMR cl`;
  data D3-5', lead 2026-12-11): `bootstrapBackend`'s callee needs `srvTermPos` at exactly it;
* `openCertU γd`: the opener's certificate law at the backend's fresh names (Task 2's Finding 1: `kbIcLaw … KB
  (fun _ S => ⌜bootStage S⌝)`, `InvBackend.lean:2217`), which `bootstrapBackend`'s open takes (`bootCert.law`);
* `M`: the client mask, holding `memberUN`. -/
structure DataUI [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] (GF : BundledGFunctors) where
  isDataStoreU : GName → IProp GF
  isDataStoreUD : GName → IProp GF
  isDataStoreUM : GName → IProp GF
  isDataStoreUS : GName → IProp GF
  isDataStoreO : GName → IProp GF
  dataInvU : GName → IProp GF
  backendU : GName → Loc → TLink GF → ReadNames → Nat → (backend.BNames → IProp GF) → go_etcd_io.etcd.server.v3.config.ServerConfig → Bool → IProp GF
  backendHoU : GName → Loc → TLink GF → (backend.BNames → IProp GF) → go_etcd_io.etcd.server.v3.config.ServerConfig → backend.BNames → Fs.Ino → IProp GF
  snapU : GName → Loc → IProp GF
  finU : GName → Loc → Loc → TLink GF → (backend.BNames → IProp GF) → go_etcd_io.etcd.server.v3.config.ServerConfig → IProp GF
  openCertU : GName → IProp GF
  preFinU : GName → IProp GF
  /-- `preFinU` is timeless (a ghost token: arm `U` hands it to the code at `Create`'s commit, under no credit). -/
  preFinU_timeless : ∀ γd, Timeless (preFinU γd)
  /-- `Finalize` has fired (data D3-16, lead 2026-12-11, provisional pending E on #92 7633786493): persistent; given by
  `Finalize`'s post on both arms. The open's certificate (`bootCert.law`) certifies at each commit a boot stage and either
  this shot or a pre-`Create` payload (`bkPreImageU`): before `Finalize` (`bootstrap.go:126`) the only writes are
  `CreateMetaBucket` (`:269-270`) and the ci-0 hook, which writes nothing (`schema/cindex.go:101-104`). -/
  finShotU : GName → IProp GF
  finShotU_persistent : ∀ γd, Persistent (finShotU γd)
  /-- (I-S, P0; ledger "P0: one snapshot-directory invariant at a first start") **The floor the store's names `γd` pin**:
  persistent and agreeing (one `γf` per `γd`). The server's snapshot directory handle (`dataU.serverRows.law`) is at
  the removal facts `Rm γd γf` at that floor, the threshold the store's own invariant keeps. -/
  pinF : GName → GName → IProp GF
  pinF_persistent : ∀ γd γf, Persistent (pinF γd γf)
  pinF_agree : ∀ γd γf1 γf2, ⊢ pinF γd γf1 -∗ pinF γd γf2 -∗ ⌜γf1 = γf2⌝
  /-- (I-S, P0) **The store's removal facts at the floor `γf`** (`snapDirInvH`'s `Rm`): the first start's snapshot
  directory invariant and the restart mode's `Rm` at the same floor are one invariant. -/
  Rm : GName → GName → w64 → IProp GF
  /-- (I-L; ledger "`dataU.bootstrapBackend.spec` takes the link certificate", Data/K1 lead 36) **What the store's open
  needs of the caller's link `Lk`** (persistent): `bootstrapBackend`'s batch lock commits through `Lk`, and the store's
  certificate of the stored view is the link's. The caller's (it chooses `Lk`), not the store's. -/
  openLinkU : TLink GF → ReadNames → Nat → IProp GF
  openLinkU_persistent : ∀ Lk γr k0, Persistent (openLinkU Lk γr k0)
  cl : Cluster
  M : CoPset

end ifaces

/-- (P0) `DataUI.pinF` is persistent (its field, as an instance). -/
instance DataUI.pinF_persistentI [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {GF : BundledGFunctors}
    (D : DataUI GF) (γd γf : GName) : Persistent (D.pinF γd γf) := D.pinF_persistent γd γf

/-- `DataUI.openLinkU` is persistent (its field, as an instance). -/
instance DataUI.openLinkU_persistentI [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {GF : BundledGFunctors}
    (D : DataUI GF) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) : Persistent (D.openLinkU Lk γr k0) :=
    D.openLinkU_persistent Lk γr k0

/-- **What `bootstrapBackend` does to the data directory's abstract state** (I-B, S2; `bootstrap.go:322-345`): a missing
backend becomes the empty one, made durable by `syncBackendDir`'s fsync (`:333-337`); an existing one is opened and the
abstract state stays frozen at it (its later commits move only the payload). -/
def openStep [GooseExts] (d : DA) : DA :=
  match d.db with
  | .none => { d with db := some ∅ }
  | .some _ => d

/-- **A pre-`Create` backend** (I-F, D3-13; `bootstrap.go:322-345`: `OpenBackend` and `CreateMetaBucket` only): `∅` or
the meta bucket alone. The text of `bkImage.bkPreImage` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/BootLeft.lean:572`,
what the low-level `bootstrapBackend.spec`'s first-start arm takes), restated so that the skeleton does not import
`BootLeft`; the two are equal by `rfl`. -/
def bkPreImageU [GooseExts] (D : backend.Data) : Prop :=
  D = ∅ ∨ D = (∅ : backend.Data).insert go_etcd_io.etcd.server.v3.storage.schema.metaName ∅

/-- The opened directory has a backend (what `Create`'s commit needs of the code's pin, `IF_createMOk.law`). -/
theorem openStep_db [GooseExts] (d : DA) : (openStep d).db ≠ .none := by
  unfold openStep
  cases h : d.db <;> simp [h]

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`wal.Exist(cfg.WALDir())`** (I-F; `bootstrap.go:75`, `wal/util.go` Exist): a read; `true` turns the store's handle
into `walSeenU` (F1: at abstract `none` a named blank WAL may be there, so the answer says nothing of `w` the boot path
needs; F5: linear). -/
abbrev walU.Exist.spec (W : WalUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ γw : GName,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ W.walProbeU γw }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #cfg.DedicatedWALDir'))
  {{ (b : Bool), RET #b; (⌜b = false⌝ ∗ W.isWalStoreU γw) ∨ (⌜b = true⌝ ∗ W.walSeenU γw) }}

/-- **`wal.Unsaved(cfg.Logger, cfg.WALDir())`** (I-F; `bootstrap.go:89`, `unsaved.go`): after `Exist`'s `true`,
`(true, nil)` on a blank WAL (with no file-system error, F3), or another answer, `walHardU`, only on a WAL whose first
`Save` a crash tore (ledger 2026-12-11, "the fresh walk's torn first `Save`": a `Type`-0 record after an entry, WT-1,
gives `(false, nil)`; a cut inside a sector, an error). A read. -/
abbrev walU.Unsaved.spec (W : WalUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ γw : GName,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
      W.walSeenU γw }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #cfg.Logger'))
      (Val #cfg.DedicatedWALDir'))
  {{ (b : Bool) (err : GoInterface), RET (PairV #b #err);
      (⌜b = true ∧ err = GoInterface.nil⌝ ∗ W.walSeenU γw) ∨
      (⌜¬ (b = true ∧ err = GoInterface.nil)⌝ ∗ W.walHardU γw) }}

/-- **`bootstrapBackend(cfg, true)` at a torn first `Save`** (`bootstrap.go:101`; robust `bootFirstG.haveBackend.law`):
on `walHardU` and the data store's handle (with the snapshotter, certificate, link, bounds, configuration, disk premises
and credits mirroring `dataU.bootstrapBackend.spec`), an error, or `walHardBU` at the record `bkl`. -/
abbrev walU.backendHard.spec (W : WalUI GF) (D : DataUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (γw γd : GName) (ss : Loc) (Q : DA → Unit → IProp GF) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      ⌜bootCfgOk cfg ∧ cfg.DataDir'.length < 2 ^ 60 ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
        storage.dbOpensOk ∧ storage.snapOpensOk⌝ ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos D.cl ∗ £ 3 ∗
      W.walHardU γw ∗ D.isDataStoreUS γd ∗ D.snapU γd ss ∗ D.openCertU γd ∗
      Fs.osAUncX (L := hG.goose_localGS) (fun d => dataAbsU (GF := GF) γd (1 : Qp).half d)
        (fun d _ => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q D.M ∗
      D.openLinkU Lk γr k0 ∗ Lk.B ∗
      (∀ γB : backend.BNames, Ir γB) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ W.walHardBU γw bkl }}

/-- `spec` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`): at `errNe` it is `spec` (p2-su-err). -/
abbrev walU.backendHard.specErr (Er : GoInterface → IProp GF) (W : WalUI GF) (D : DataUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (γw γd : GName) (ss : Loc) (Q : DA → Unit → IProp GF) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      ⌜bootCfgOk cfg ∧ cfg.DataDir'.length < 2 ^ 60 ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
        storage.dbOpensOk ∧ storage.snapOpensOk⌝ ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos D.cl ∗ £ 3 ∗
      W.walHardU γw ∗ D.isDataStoreUS γd ∗ D.snapU γd ss ∗ D.openCertU γd ∗
      Fs.osAUncX (L := hG.goose_localGS) (fun d => dataAbsU (GF := GF) γd (1 : Qp).half d)
        (fun d _ => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q D.M ∗
      D.openLinkU Lk γr k0 ∗ Lk.B ∗
      (∀ γB : backend.BNames, Ir γB) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      Er err ∨ ⌜err = GoInterface.nil⌝ ∗ W.walHardBU γw bkl }}

/-- **`fileutil.IsDirWriteable(cfg.WALDir())` at a torn first `Save`** (`bootstrap.go:107`; robust
`bootFirstG.haveDirW.law`): `walHardBU` back, with an error `fmt` can format, or `nil`. -/
abbrev walU.dirWHard.spec (W : WalUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ (γw : GName) (bkl : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ W.walHardBU γw bkl }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #cfg.DedicatedWALDir'))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ W.walHardBU γw bkl }}

/-- `spec` with `E` of the error in the place of `fmtErrorOk`: at `fmtErrorOk` it is `spec` (p2-su-err). -/
abbrev walU.dirWHard.specErr (E : GoInterface → IProp GF) (W : WalUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ (γw : GName) (bkl : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ W.walHardBU γw bkl }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #cfg.DedicatedWALDir'))
  {{ (err : GoInterface), RET #err; errOrNil E err ∗ W.walHardBU γw bkl }}

/-- **`bootstrapWALFromSnapshot(cfg, bkl)` at a torn first `Save` does not return** (`bootstrap.go:111`, `:861-869`;
robust `bootFirstG.haveTorn.law`): `openWALFromSnapshot`'s `ReadAll` fails at the torn tail (a `Type`-0 record or a
hard stop), and the call `Fatal`s (`AngelicExit`), also after `Repair`. The post is `False` as `haveTorn.law`'s: a
realization proves it from `openWALFromSnapshot.spec` at `hard`. (Ledger W45 Addendum 11) At `cfg.UnsafeNoFsync`
off (`bootCfgOk`'s), as `walR.open.spec`: `openWALFromSnapshot` calls `SetUnsafeNoFsync` before `ReadAll` otherwise. -/
abbrev walU.openHard.spec (W : WalUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  cfg.UnsafeNoFsync' = false → ∀ (γw : GName) (bkl : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      W.walHardBU γw bkl }}
    (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bkl))
  {{ (bw : Loc) (err : GoInterface), RET (PairV #bw #err); False }}

/-- **`wal.Discard(cfg.Logger, cfg.WALDir())`** (I-F; `bootstrap.go:96`, `unsaved.go:107-120`): the client's update
`w ↦ none` (from `made md [] 0`, or `none → none`, F1), committed at the first rename (`unsaved.go:114`); a crash
before `syncDir` (`:117`) may bring the named WAL back, which abstract `none` admits (F1). It takes `Exist`'s answer
`walSeenU` and gives the store's handle back (F5). Error arms (batch 3): `RemoveAll` failed (`unsaved.go:108-110`):
nothing done, but the answer is not given back (the client's update comes back unfired and its frame, the store's pin
half, cannot be recovered: the WAL successor's C4 proof); `syncDir` failed after the rename (`:117`): the update committed, the handle not given
back (the walk exits). -/
abbrev walU.Discard.spec (W : WalUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ (γw : GName) (Q : WalAbs → Unit → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
      W.walSeenU γw ∗
      Fs.osAUncX (L := hG.goose_localGS) (fun w => walAbsU (GF := GF) γw (1 : Qp).half w)
        (fun _ _ => walAbsU (GF := GF) γw (1 : Qp).half .none) Q W.M }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Discard)) (Val #cfg.Logger'))
      (Val #cfg.DedicatedWALDir'))
  {{ (err : GoInterface), RET #err;
      (⌜err = GoInterface.nil⌝ ∗ W.isWalStoreU γw ∗ ∃ w, Q w ()) ∨
      (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err) ∨
      (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err ∗ ∃ w, Q w ()) }}

/-- `spec` with `E` of the error in the place of `fmtErrorOk`: at `fmtErrorOk` it is `spec` (p2-su-err). -/
abbrev walU.Discard.specErr (E : GoInterface → IProp GF) (W : WalUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ (γw : GName) (Q : WalAbs → Unit → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
      W.walSeenU γw ∗
      Fs.osAUncX (L := hG.goose_localGS) (fun w => walAbsU (GF := GF) γw (1 : Qp).half w)
        (fun _ _ => walAbsU (GF := GF) γw (1 : Qp).half .none) Q W.M }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Discard)) (Val #cfg.Logger'))
      (Val #cfg.DedicatedWALDir'))
  {{ (err : GoInterface), RET #err;
      (⌜err = GoInterface.nil⌝ ∗ W.isWalStoreU γw ∗ ∃ w, Q w ()) ∨
      (⌜err ≠ GoInterface.nil⌝ ∗ E err) ∨
      (⌜err ≠ GoInterface.nil⌝ ∗ E err ∗ ∃ w, Q w ()) }}

/-- **`wal.Create(lg, cfg.WALDir(), md)`** (I-W, I-F; `bootstrap.go` `bootstrapNewWAL`, `wal.go:102-283`): the client's
update `w ↦ made md [] 0`, committed at `pdir.Close`'s success after the parent's fsync (`wal.go:269-283`; F5: a crash
before it leaves a durable named WAL at abstract `none`, which F1's `none` admits), handing the client the store's
mark `walHandedU γw` with the new state. The store's exclusive part goes
into the handle (`walHandleU γw h`, with `walHanded`); the store keeps `walAbsU ½ (made md [] 0)` and the durable
blank WAL's representation for the crash (M1: no live representation). At the member's WAL directory
`cfg.DedicatedWALDir'` (batch 3 item 2: `bootstrapNewWAL` calls `wal.Create(cfg.Logger, cfg.WALDir(), …)`; a store is
one directory). No error arm (lead, 2026-12-11, superseding batch 3 item 1 for `Create` only):
`bootstrapNewWAL` panics on `Create`'s error (`bootstrap.go:722-724`, `cfg.Logger.Panic`), so a robust boot needs
`Create` not to fail; it does not under the store's own no-error premise (`FsNoErr`, as the data store's) and the
walk's `Exist(dir) = false`. The WAL package's `wal.Create.spec` must give its error arms a witness for that
(re-proof, DECISIONS.md "Create: error-free (a)"). -/
abbrev walU.Create.spec (W : WalUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ (lg : Loc) (mp : GoSlice) (id cid : w64) (γw : GName) (Q : WalAbs → Unit → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      mp ↦*□ walMetaEnc id cid ∗ W.isWalStoreU γw ∗
      Fs.osAUncX (L := hG.goose_localGS) (fun w => walAbsU (GF := GF) γw (1 : Qp).half w)
        (fun _ _ => iprop(walAbsU (GF := GF) γw (1 : Qp).half (.made (walMetaEnc id cid) [] 0) ∗ W.walHandedU γw))
        Q W.M }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Create)) (Val #lg))
      (Val #cfg.DedicatedWALDir')) (Val #mp))
  {{ (h : Loc) (err : GoInterface), RET (PairV #h #err);
      ⌜err = GoInterface.nil⌝ ∗ W.walHandleU γw h ∗ ∃ w, Q w () }}

/-- **`removeBackendDurably(cfg)`** (I-F, I-B; `bootstrap.go:302-320`): the client's update `d ↦ d.removed`,
committed at the directory's fsync (`:314`); before it the abstract state is unchanged (the unlink alone may not
survive a crash). No error (F3). It takes the snapshotter's handle `snapU γd ss` (batch 3 item 6, the data helper's D2
finding: the snapshot directory's path and its claim on `member/snap/db`, without which Go's `ENOENT` path,
`bootstrap.go:304-307`, is not covered; `bootstrapSnapshot`'s post, `bootstrap.go:69`, which runs before `:93`) and
gives it back. -/
abbrev dataU.removeBackendDurably.spec (D : DataUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ (γd : GName) (ss : Loc) (Q : DA → Unit → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      D.isDataStoreUS γd ∗ D.snapU γd ss ∗
      Fs.osAUncX (L := hG.goose_localGS) (fun d => dataAbsU (GF := GF) γd (1 : Qp).half d)
        (fun d _ => dataAbsU (GF := GF) γd (1 : Qp).half d.removed) Q D.M }}
    (App (Val (@! removeBackendDurably)) (Val #cfg))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ D.isDataStoreUS γd ∗ D.snapU γd ss ∗ ∃ d, Q d () }}

/-- **`bootstrapBackend(cfg, false)`** (I-B, I-F, S2; `bootstrap.go:322-345`: `fileutil.Exist`, `OpenBackend`,
`syncBackendDir` when the file was missing, `CreateMetaBucket` batched): the client's update `d ↦ openStep d`, committed
at `syncBackendDir`'s fsync (missing backend) or at the open (existing one, no change); the open backend `backendU`
in crash mode at the payload `bootStage`. Its premise `openCertU γd` is the open's certificate law (Task 2's Finding 1),
given by `bootCert.law`, not by the store.
The link `Lk` and row `Ir` the consistent index's invariant and the commit invariant are allocated at
(`consInv … Lk`, `batchLockInv`'s `metaTMR … (Ir γB)`) are the caller's, chosen before the open (lead, 2026-12-11).
The defrag threshold is 0 (deployment premise), so `maybeDefragBackend` does not run. The callee's own premises
(data D3-5, lead 2026-12-11, option (a)): `bootCfgOk cfg`, the feature gate, `EtcdVerifyOff` and `srvTermPos` at the
apply protocol's cluster, all persistent and held by the walk; and three later credits (data D3-7: the opened body's
`dataDbOpened` holds `£ 1 ∗ £ 1` for its crash, and one opens the registry), which the walk takes from its pure steps
before the call; the snapshotter `snapU` (data D3-8, lead 2026-12-11: `bootstrapBackend` runs after `bootstrapSnapshot`,
`bootstrap.go:69` → `:101`, and the callee's `db` claim needs `member/snap` made; Go panics at `bolt.Open`'s ENOENT
otherwise, `backend.go:236-238`), given back on success. Error arm (lead, 2026-12-11,
data D3 finding, option (b)): at an existing backend the layer-1 spec has `err ≠ nil` from `schema.Validate`, whose spec
says nothing of its error (Go returns nil at a boot-stage meta, `schema.go:35-43`, `:95-109`: an over-approximation,
not strengthened since `storageVersion`'s writer is behind `monitorStorageVersion`'s axiom); `bootstrap` returns it
(`bootstrap.go:78-80`), so the walk exits; nothing comes back. Otherwise no error (F3). The store's
handle comes back as the opened store's `isDataStoreO` (F4, 2026-12-11; batch 3 item 5: the handover at `Start`,
`ImgR.dataHandover.spec`, takes it with `backendU`). The client's update also says, at its opening, that the backend
the directory holds, durable or pending (D3-15), is a pre-`Create` image (`bkPreImageU`; I-F, D3-13, lead 2026-12-11): Go calls
`bootstrapBackend(cfg, false)` only with no WAL (`Exist`'s false, or after `removeBackendDurably` and `Discard`,
`bootstrap.go:75-96` before `:101`), and while no WAL exists the backend is pre-`Create` (`bootstrap.go:118` before
every other boot writer); the low-level callee's first-start arm needs it (`BootLeft.lean:343`). (I-L; Data/K1 lead 36)
The caller's link `Lk` with what the store's open needs of it, `D.openLinkU Lk γr k0` (the link certificate). -/
abbrev dataU.bootstrapBackend.spec (D : DataUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ (γd : GName) (ss : Loc) (Q : DA → Unit → IProp GF) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      ⌜bootCfgOk cfg⌝ ∗ (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos D.cl ∗ £ 3 ∗ D.isDataStoreUS γd ∗ D.snapU γd ss ∗ D.openCertU γd ∗ D.openLinkU Lk γr k0 ∗ Lk.B ∗
      (∀ γB : backend.BNames, Ir γB) ∗
      Fs.osAUncX (L := hG.goose_localGS)
        (fun d => iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗ ⌜∀ D0, (d.db = some D0 ∨ d.pend = some D0) → bkPreImageU D0⌝))
        (fun d _ => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q D.M }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
  {{ (bk : Loc) (err : GoInterface), RET (PairV #bk #err);
      (⌜err = GoInterface.nil⌝ ∗ D.isDataStoreO γd ∗ D.snapU γd ss ∗ D.backendU γd bk Lk γr k0 Ir cfg false ∗ ∃ d, Q d ()) ∨
      ⌜err ≠ GoInterface.nil⌝ }}

/-- `spec` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`): at `errNe` it is `spec` (p2-su-err). -/
abbrev dataU.bootstrapBackend.specErr (Er : GoInterface → IProp GF) (D : DataUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ (γd : GName) (ss : Loc) (Q : DA → Unit → IProp GF) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      ⌜bootCfgOk cfg⌝ ∗ (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos D.cl ∗ £ 3 ∗ D.isDataStoreUS γd ∗ D.snapU γd ss ∗ D.openCertU γd ∗ D.openLinkU Lk γr k0 ∗ Lk.B ∗
      (∀ γB : backend.BNames, Ir γB) ∗
      Fs.osAUncX (L := hG.goose_localGS)
        (fun d => iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗ ⌜∀ D0, (d.db = some D0 ∨ d.pend = some D0) → bkPreImageU D0⌝))
        (fun d _ => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q D.M }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
  {{ (bk : Loc) (err : GoInterface), RET (PairV #bk #err);
      (⌜err = GoInterface.nil⌝ ∗ D.isDataStoreO γd ∗ D.snapU γd ss ∗ D.backendU γd bk Lk γr k0 Ir cfg false ∗ ∃ d, Q d ()) ∨
      Er err }}

/-- **`bootstrapSnapshot(cfg)`** (I-S; `bootstrap.go:69`, after the two `TouchDirAll`s, `:62-68`, which change no
abstract state): the snapshotter over the member's `snap` directory; no abstract change (M1: no `.snap.db` is
received, `snaps = ∅`). -/
abbrev dataU.bootstrapSnapshot.spec (D : DataUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ γd : GName,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      D.isDataStoreUM γd }}
    (App (Val (@! bootstrapSnapshot)) (Val #cfg))
  {{ (ss : Loc), RET #ss; D.isDataStoreUS γd ∗ D.snapU γd ss }}

/-! ### The walk's other data-store calls (F2 of the walk helper, 2026-12-11): no abstract change -/

/-- **`fileutil.TouchDirAll(cfg.Logger, cfg.DataDir)`** (I-F; `bootstrap.go:63`, `fileutil.go:36-84`): the data
directory exists after it (it is probed, `IsDirWriteable`, and left empty); no abstract change of the data directory's
state (`DA` names no file of the data directory itself). The store's handle is given back. Error arm (batch 3, F-D4-1): `TouchDirAll`'s errors come from `MkdirAll`,
`syncDir` and `IsDirWriteable` (`fileutil.go:49-84`), and `bootstrap` returns them (`bootstrap.go:63-68`); nothing
comes back (data D3-10, lead 2026-12-11: a failed `IsDirWriteable` may leave `.touch` behind, so the store cannot
hand back a handle that promises no `.touch`; the walk exits on the error and needs none). -/
abbrev dataU.touchData.spec (D : DataUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ γd : GName,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
      D.isDataStoreU γd }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
      (Val #cfg.DataDir'))
  {{ (err : GoInterface), RET #err;
      (⌜err = GoInterface.nil⌝ ∗ D.isDataStoreUD γd) ∨ (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err) }}

/-- `spec` with `E` of the error in the place of `fmtErrorOk`: at `fmtErrorOk` it is `spec` (p2-su-err). -/
abbrev dataU.touchData.specErr (E : GoInterface → IProp GF) (D : DataUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ γd : GName,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
      D.isDataStoreU γd }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
      (Val #cfg.DataDir'))
  {{ (err : GoInterface), RET #err;
      (⌜err = GoInterface.nil⌝ ∗ D.isDataStoreUD γd) ∨ (⌜err ≠ GoInterface.nil⌝ ∗ E err) }}

/-- **`fileutil.TouchDirAll(cfg.Logger, cfg.MemberDir())`** (I-F; `bootstrap.go:67`, `fileutil.go:36-84`): the member
directory exists after it (made if absent, `MkdirAll` and the parent's fsync); no abstract change (`DA`'s backend,
pending file and received images are below it and untouched). The store's handle is given back. Error arm (batch 3, F-D4-1): `TouchDirAll`'s errors come from `MkdirAll`,
`syncDir` and `IsDirWriteable` (`fileutil.go:49-84`), and `bootstrap` returns them (`bootstrap.go:63-68`); nothing
comes back (data D3-10, lead 2026-12-11: a failed `IsDirWriteable` may leave `.touch` behind, so the store cannot
hand back a handle that promises no `.touch`; the walk exits on the error and needs none). -/
abbrev dataU.touchMember.spec (D : DataUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ γd : GName,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
      D.isDataStoreUD γd }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
      (Val #(path.joinModel [cfg.DataDir', go!"member"])))
  {{ (err : GoInterface), RET #err;
      (⌜err = GoInterface.nil⌝ ∗ D.isDataStoreUM γd) ∨ (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err) }}

/-- `spec` with `E` of the error in the place of `fmtErrorOk`: at `fmtErrorOk` it is `spec` (p2-su-err). -/
abbrev dataU.touchMember.specErr (E : GoInterface → IProp GF) (D : DataUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ γd : GName,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
      D.isDataStoreUD γd }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
      (Val #(path.joinModel [cfg.DataDir', go!"member"])))
  {{ (err : GoInterface), RET #err;
      (⌜err = GoInterface.nil⌝ ∗ D.isDataStoreUM γd) ∨ (⌜err ≠ GoInterface.nil⌝ ∗ E err) }}

/-- **`c.Finalize(cfg, s)` at a first start, its data-store part** (I-B, I-F; `bootstrap.go:584-599`: `SetID`, then
`SetBackend(NewMembershipBackend(…, s.backend.be))`, `:588`, whose `MustCreateBackendBuckets` commits the membership
buckets in one batch, at consistent index 0, so the payload stays a boot stage (`bootCert.law`); then
`ValidateMaxLearnerConfig`, `:598`, which may fail). The open backend `bk` (`s.backend`) and the store's handle are
given back on both arms (the error arm closes the backend, `bootstrap.go:126-128`); on success, also the cluster's
rows at the real backend `be` (`bootClusterDone`, `BootParts.lean:463`, from `bootstrapCluster`'s `clusterBuilt`) and
the buckets' part `finU`. Both arms give the stage `true` (data D3-4: the only first-start error, `ValidateMaxLearnerConfig`, comes after the buckets' commit; Go then only closes the backend). No abstract change (S2: the abstract state is frozen at the open; the commit moves only the
payload). It consumes the store's `preFinU γd` (I-F, D3-13: from here on the backend may hold more than the
pre-`Create` image; `bootstrap.go:126` after `:118`). -/
abbrev dataU.Finalize.spec (D : DataUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ (U : BootURLs) (c s : Loc) (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bw : bootstrappedWAL)
    (γd : GName) (bkl : Loc) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF),
  sto.backend' = bkl → bw.haveWAL' = false → bootGo.membersOk cfg U →
  bootGo.initMapOk U cfg.InitialClusterToken' → bc.nodeID' = bootGo.id cfg U →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      c ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗ clusterBuilt bc.cl' U cfg ∗ D.isDataStoreO γd ∗ D.backendU γd bkl Lk γr k0 Ir cfg false ∗
      D.preFinU γd }}
    (App (App (Val (c @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"Finalize")) (Val #cfg)) (Val #s))
  {{ (err : GoInterface), RET #err; c ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗ D.isDataStoreO γd ∗ D.finShotU γd ∗
      ((⌜err ≠ GoInterface.nil⌝ ∗ D.backendU γd bkl Lk γr k0 Ir cfg true) ∨
       ⌜err = GoInterface.nil⌝ ∗ D.backendU γd bkl Lk γr k0 Ir cfg true ∗
         ∃ be : Loc, bootClusterDone U cfg bc.cl' be ∗ D.finU γd bkl be Lk Ir cfg) }}

/-- `spec` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`): at `errNe` it is `spec` (p2-su-err). -/
abbrev dataU.Finalize.specErr (Er : GoInterface → IProp GF) (D : DataUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ (U : BootURLs) (c s : Loc) (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bw : bootstrappedWAL)
    (γd : GName) (bkl : Loc) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF),
  sto.backend' = bkl → bw.haveWAL' = false → bootGo.membersOk cfg U →
  bootGo.initMapOk U cfg.InitialClusterToken' → bc.nodeID' = bootGo.id cfg U →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      c ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗ clusterBuilt bc.cl' U cfg ∗ D.isDataStoreO γd ∗ D.backendU γd bkl Lk γr k0 Ir cfg false ∗
      D.preFinU γd }}
    (App (App (Val (c @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"Finalize")) (Val #cfg)) (Val #s))
  {{ (err : GoInterface), RET #err; c ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗ D.isDataStoreO γd ∗ D.finShotU γd ∗
      ((Er err ∗ D.backendU γd bkl Lk γr k0 Ir cfg true) ∨
       ⌜err = GoInterface.nil⌝ ∗ D.backendU γd bkl Lk γr k0 Ir cfg true ∗
         ∃ be : Loc, bootClusterDone U cfg bc.cl' be ∗ D.finU γd bkl be Lk Ir cfg) }}

/-- **`backend.Close()` on `bootstrap`'s error arms** (I-B, I-F; `bootstrap.go:113`, `:120`, `:127`;
`bootstrappedBackend.Close`, `:180-182`, `s.be.Close()`, its error dropped): the backend's open token goes back to the
store, whose abstract state is unchanged (S2; a crash-mode backend's `Close` commits nothing new: its pending batch is
at consistent index 0, a boot stage). The opened store's handle `isDataStoreO` is given back. -/
abbrev dataU.backendClose.spec (D : DataUI GF) : Prop :=
  ∀ (γd : GName) (bk : Loc) (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (fin : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ D.isDataStoreO γd ∗
      D.backendU γd bk Lk γr k0 Ir cfg fin }}
    (App (Val (bk @!! go.GoType.PointerType bootstrappedBackend.ty @!! go!"Close")) (Val #()))
  {{ RET #(); D.isDataStoreO γd }}

/-- **The snapshotter `bootstrapSnapshot` returns is etcd's** (I-S; `bootstrap.go:252`, `snap.New(cfg.Logger,
cfg.SnapDir())`): the store's snapshotter handle gives `isSnapshotter` at the member's snapshot directory (what
`NewServer`'s later code, `snap.Snapshotter`'s methods, need), and is kept. -/
abbrev dataU.snapIs.law (D : DataUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  ∀ (γd : GName) (ss : Loc),
  ⊢ D.snapU γd ss -∗ □ snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗ D.snapU γd ss

end specs

/-! ## The laws `bootstrapBackend` uses -/

/-- (K1, through the maps) **Opening keeps arm `U`'s pure part** (I-F, I-B; `bootstrap.go:322-345`): the empty backend
is a `bootStage` (K1's `bootStage_img`, with `αd` of the empty backend a boot stage) and an existing one is unchanged. -/
abbrev IF_open.law [GooseExts] {GF : BundledGFunctors} (K : SkelK GF) : Prop := IF_step.law K openStep

/-- (K1, through the maps) **No WAL: every backend held, durable or pending, is a pre-`Create` image** (I-F, D3-13,
D3-15: a crashed first start can leave `member/snap/db` as the pending commit, `removeBackendDurably` running only on the
unsaved-WAL path, `bootstrap.go:89-96`; `bootstrap.go:118` before
`:126`, reset at `:75-96`): arm `U`'s pure part at `none` gives `bootstrapBackend`'s client fact. K1: `IF`'s `none` arm
(`preCreate`), with `αw none = none` and `αd`'s `dataOf` taking `preCreate` to `bkPreImageU`. -/
abbrev IF_preImage.law [GooseExts] {GF : BundledGFunctors} (K : SkelK GF) : Prop :=
  ∀ C d, K.armU C .none d → ∀ D0, (d.db = some D0 ∨ d.pend = some D0) → bkPreImageU D0

/-- I-F, I-B. The generation opened by bootstrapSnapshot determines which
backend certificate the caller needs. Keep its handle for bootstrapBackend.
The hook must establish the actual certificate at that generation. -/
abbrev bootCert.law [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {GF : BundledGFunctors} (D : DataUI GF) : Prop :=
  ∀ γd, D.isDataStoreUS γd ⊢ D.isDataStoreUS γd ∗ D.openCertU γd

/-- (K3, the WAL store's) **An examined, uncreated store is at no WAL** (I-F, D3-13, lead 2026-12-11; `wal/util.go`
`Exist`, `bootstrap.go:75`: `Exist`'s `false` means no WAL directory, and `isWalStoreU` is what `Exist`'s `false` and
`Discard`'s success, `unsaved.go:114-117`, give; only `Create`, which takes it, makes the WAL): the client's half of the
WAL's abstract state agrees with `none`, at the mask `E` (`bootstrapBackend`'s update, inside the member invariant:
`D.M \ ↑memberUN`). -/
abbrev walU.isNone.law [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {GF : BundledGFunctors}
    [hG : HeapGS HasLC.hasLC GF] (W : WalUI GF) (E : CoPset) : Prop :=
  ∀ (γw : GName) (w : WalAbs),
  ⊢ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ W.isWalStoreU γw -∗ walAbsU (GF := GF) γw (1 : Qp).half w ={E}=∗
    ⌜w = .none⌝ ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ W.isWalStoreU γw ∗
    walAbsU (GF := GF) γw (1 : Qp).half w

end Skel
end etcd_dist
end EtcdGrove
end Perennial
