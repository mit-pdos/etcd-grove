/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4 BtF-ASM; branch `robust-m4-btf/2026-12-09`, not for landing).** The concrete contract `BtF`
of `compK` (`RestartComp.lean`): `bootstrap(cfg)`'s first-start branch over the two stores at `compK`'s `.fresh` arm,
and its proof `bootFirstS_holds : bootFirstK.law (bootFirstS S)` from the callee specs and the named laws (defs tier:
they are hypotheses).

`bootFirstS S R cfg U γ id N dir cs` is FCORE's `bootstrap.wp_firstG` (`BootFirstG.lean`) at
* **the WAL store** at its fresh arm (code's witness `walRWF … w none`, `compK`'s, the store at `walRepR a γk γhw ∗ X`,
  `walAreaInv a`, the area's rows `compLeftAK a dd`): `wal.Exist`, and on a named blank WAL `wal.Unsaved` and
  `wal.Discard`, on the store are the parameter `T : BtFWal GF` with its laws `walExistF.law`, `walUnsavedF.law`, `walDiscardF.law` (named hypotheses: the unpinned →
  checked step on the existing store; proving-3's WAL helper's), `Create`'s client updates are the
  store's (`walStoreF_rename` with the payload's update, `walStoreF_createEnd`), so `Q2 h := walCreatedF γw γhw h md`;
* **the data store** at `.first` (`dataCodeF dc g`, `isDataStore dc cl g γt`): its first-start side is the parameter
  `S : BtFData GF` (the touches' and snapshot's resources, `removeBackendDurably` on a named blank WAL, the open's mode
  and frames) with its laws `S.ok`
  (named hypothesis; n2os's or ours: no first-start data op exists yet). Generic in the data `D0` the open finds (lead,
  #92 7562290602: `dataCodeF c g d` with `d.db = none ∨ preCreate D` is coming).
Lk := TLink.triv, Ir := True (as `bootRestartS`); the frame `R` is unused (as `bootRestartS`'s).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartComp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.BootFirstG
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalCreateOps

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The data store's first-start side** (a parameter of `bootFirstS` until the data helper's first open lands), at
the configuration and the data store's names `dc cl g γt`: the data side's start `Fd` (from `dataCodeF`), the
snapshot's input `Fsn`, the backend file's side after the snapshot `Fx0` and the open's file input `Fx` (after
`wal.Exist`'s `false`, or after `removeBackendDurably` on a named blank WAL), the rest `Fr`, the open's mode `mf`, the data it finds `D0`, its
frames `Qc0 Qo0`, what an existing file means `xb`, and the path law's rest `Qk`. -/
structure BtFData (GF : BundledGFunctors) [hG : HeapGS HasLC.hasLC GF] where
  Fd : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → IProp GF
  Fsn : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → IProp GF
  Fx0 : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → IProp GF
  Fx : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → IProp GF
  Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → IProp GF
  mf : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → BModeF HasLC.hasLC GF
  D0 : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → backend.Data
  Qc0 : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName →
    Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF
  Qo0 : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName →
    Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF
  xb : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → Prop
  Qk : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → Fs.Ino → IProp GF
  /-- WT-1's `haveWAL` path (`walTornF.law`, joint with the WAL store's `T.Wh/Wh1/Wh2`, proving-3 #92 7562868393,
  7562874649): after `bootstrapBackend(cfg, true)` from `Fx0` (no `bkPreImage` assumed: a named WAL can sit beside a
  live backend, F12), the opened backend's record at `bkl` and leftovers; after `IsDirWriteable`, exactly the data
  side's half of `bootstrapWALFromSnapshot.wp_filesLentG`'s pre (`bkl ↦ bb`, `snapOptCC`, `isMetaBackend`, the
  View/RT/BL rows, the cindex view and rows). -/
  Fxh : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → Loc → IProp GF
  Fxh2 : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → Loc → IProp GF

/-- **The data side's laws** (named hypothesis of `bootFirstS_holds`; the data helper's): from the store and code's
side at `first`, the start `Fd`; the two touches with the WAL area's rows passing through; the snapshot; the open's
`Exist`, wand, pre-image, certificate law, crash tag and path law. -/
structure BtFData.ok (S : BtFData GF) : Prop where
  /-- (applied by H7, 2026-12-09: `dataCodeF` at the crash's `d` with compK `.fresh`'s tie, 4345ac7522) -/
  hFd : ∀ cfg dc cl g γt (a : WalA GF) (d : DataAbs), dc.dd = cfg.DataDir' → d.pend = none →
    ⊢ (⌜d.db = none ∨ ∃ D, d.db = some D ∧ bkImage.bkPreImage D⌝ ∨
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(∃ i : Nat, WalFs.walNamed a.dir i))) -∗
      isDataStore dc cl g γt -∗ dataCodeF dc g d ==∗ S.Fd cfg dc cl g γt
  hTD : ∀ cfg dc cl g γt (a : WalA GF), dc.dd = cfg.DataDir' →
    bootFirstG.touchD.law cfg iprop(compLeftAK a dc.dd ∗ S.Fd cfg dc cl g γt)
  hTM : ∀ cfg dc cl g γt (a : WalA GF), dc.dd = cfg.DataDir' →
    bootFirstG.touchM.law cfg iprop(compLeftAK a dc.dd ∗ S.Fd cfg dc cl g γt) (compLeftAK a dc.dd)
      (S.Fsn cfg dc cl g γt)
  hSS : ∀ cfg dc cl g γt, dc.dd = cfg.DataDir' →
    bootFirstG.snap.law cfg (S.Fsn cfg dc cl g γt) (S.Fx0 cfg dc cl g γt) (S.Fr cfg dc cl g γt)
  /-- no WAL (`wal.Exist`'s `false`): the backend file's side is the open's input (OPEN: the custody's tie, a backend
  that is `∅` or meta-only when no WAL is named) -/
  hNoWal : ∀ cfg dc cl g γt, dc.dd = cfg.DataDir' → S.Fx0 cfg dc cl g γt ⊢ |==> S.Fx cfg dc cl g γt
  hBEx : ∀ cfg dc cl g γt, dc.dd = cfg.DataDir' →
    bootFirstG.backendExist.law cfg (S.Fx cfg dc cl g γt) (S.D0 cfg dc cl g γt) (S.xb cfg dc cl g γt)
  hPre : ∀ cfg dc cl g γt, bkImage.bkPreImage (S.D0 cfg dc cl g γt)
  hOpen : ∀ cfg dc cl g γt, dc.dd = cfg.DataDir' →
    ⊢ S.Fx cfg dc cl g γt -∗ ∀ (P : backend.BParams) (W Pk : backend.BNames → IProp GF),
      backend.newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' (S.D0 cfg dc cl g γt)
        (S.Qc0 cfg dc cl g γt) (S.Qo0 cfg dc cl g γt) P W Pk (S.mf cfg dc cl g γt)
  hIc : ∀ cfg dc cl g γt (clr : Cluster),
    ⊢ □ (∀ i0 : Fs.Ino, bootIcLaw clr (bootP (storage.openLimit cfg)) ((S.mf cfg dc cl g γt).at i0))
  hmd : ∀ cfg dc cl g γt (i : Fs.Ino), ((S.mf cfg dc cl g γt).at i).tagOf = some i
  hPath : ∀ cfg dc cl g γt, dc.dd = cfg.DataDir' →
    ⊢ ∀ i0 : Fs.Ino, bootPathLaw cfg (S.Qo0 cfg dc cl g γt) i0 (S.mf cfg dc cl g γt) (S.Qk cfg dc cl g γt i0)

/-- **`removeBackendDurably` on the fresh data store** (named hypothesis `dataRemoveF.law`; the data helper's, lead
#92: `dataCodeF … d` to `dataCodeF … {d with db := none}`, here at the data side's resources after the snapshot): on a
named blank WAL, `removeBackendDurably(cfg)` takes the backend file's side `Fx0` to the open's input `Fx` (the file
gone, durably), or errs. -/
abbrev dataRemoveF.law (S : BtFData GF) : Prop :=
  ∀ cfg dc cl g γt, dc.dd = cfg.DataDir' →
    bootFirstG.rmBackend.law cfg (S.Fx0 cfg dc cl g γt) (S.Fx cfg dc cl g γt)

/-- **The WAL store's first-start side on a named blank WAL** (a parameter of `bootFirstS` until proving-3's WAL helper
states it): at the configuration, the area, the store's extra body and names, the state after `wal.Exist`'s `true`
(`Wt`) and after `wal.Unsaved`'s `true` (`Wu`). -/
structure BtFWal (GF : BundledGFunctors) [hG : HeapGS HasLC.hasLC GF] where
  Wt : go_etcd_io.etcd.server.v3.config.ServerConfig → WalA GF → (WalAbs → IProp GF) → GName → GName → GName → GName →
    IProp GF
  Wu : go_etcd_io.etcd.server.v3.config.ServerConfig → WalA GF → (WalAbs → IProp GF) → GName → GName → GName → GName →
    IProp GF
  /-- WT-1 (`Unsaved` not `(true, nil)`): the `haveWAL` path's resources, then after its backend (at the record) and
  after the WAL directory's probe. -/
  Wh : go_etcd_io.etcd.server.v3.config.ServerConfig → WalA GF → (WalAbs → IProp GF) → GName → GName → GName → GName →
    IProp GF
  Wh1 : go_etcd_io.etcd.server.v3.config.ServerConfig → WalA GF → (WalAbs → IProp GF) → GName → GName → GName → GName →
    Loc → IProp GF
  Wh2 : go_etcd_io.etcd.server.v3.config.ServerConfig → WalA GF → (WalAbs → IProp GF) → GName → GName → GName → GName →
    Loc → IProp GF

/-- **The WAL store's first-start laws** (named hypotheses `walExistF.law`, `walUnsavedF.law`, `walDiscardF.law`; pending
proving-3's WAL helper, #92 7562496710; proving-3's WAL helper's, asked for 2026-12-09), on the
store at its fresh arm with code's unpinned witness `walRWF … w none` and the area's rows `compLeftAK`:
* `hEx`: `wal.Exist` answers `false` (no WAL, or a WAL whose name is not durable), pinning the store's fresh arm at the
  checked phase (`walBootFC`'s arm, on the existing store) and giving `bootstrapStorage`'s `bootFs.walPartK`; or
  `true` (a named blank WAL a crashed earlier attempt left), `Wt`;
* `hUn`: `wal.Unsaved` on `Wt`: `(true, nil)` and `Wu`; or `false`/an error and `Wh` (WT-1,
  `nonissues/etcd-wal-torn-type-byte-unbootable.md`: a state frame whose type byte is torn to 0; first stated one-armed,
  false there, #92 7562655228);
* `hTorn` (`walTornF.law S T`, joint with the data side, which `Wt`'s arm carries as `Fx0` beside `Wt`/`Wh`): on
  WT-1's arm, the `haveWAL` path (`bootstrapBackend(cfg, true)`, `IsDirWriteable`) reaches
  `bootstrapWALFromSnapshot`, which does not return (`ReadAll` fails on type 0; `Fatal`);
* `hDis`: `wal.Discard` on `Wu`: an error, or the checked phase and `bootFs.walPartK`, as `hEx`'s `false`. -/
abbrev walExistF.law (T : BtFWal GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    [∀ w, Timeless (X w)] (γw γk γhw γtw : GName) (w : WalAbs),
    a.dir = srvWalDirOf cfg.DataDir' → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' →
    -- (proving-3 #92 7563038108) no file-system error at the area's semantics: `wal.Unsaved`'s `(true, nil)` at a clean
    -- blank WAL and `wal.Discard` need it (the WAL helper carries it in `Wt`/`Wu`/`Wh`)
    (letI := a.ext; Fs.FsNoErr) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ compLeftAK a cfg.DataDir' ∗
        walRWF γw γk γhw w none ∗
        walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗
        walAreaInv a }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #cfg.DedicatedWALDir'))
    {{ (b : Bool), RET #b;
        ⌜b = false⌝ ∗ bootFs.walPartK cfg a ∗
          (∃ (i : Nat) (ic : w64 × w64), walRWF γw γk γhw .none (some (i, true, ic))) ∨
        ⌜b = true⌝ ∗ T.Wt cfg a X γw γk γhw γtw }}

/-- `hUn` (see `walExistF.law`). -/
abbrev walUnsavedF.law (T : BtFWal GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    [∀ w, Timeless (X w)] (γw γk γhw γtw : GName),
    a.dir = srvWalDirOf cfg.DataDir' → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' →
    bootFirstG.unsaved.law cfg (T.Wt cfg a X γw γk γhw γtw) (T.Wu cfg a X γw γk γhw γtw) (T.Wh cfg a X γw γk γhw γtw)

/-- `hTorn` (see `walExistF.law`): WT-1's `haveWAL` path ends in `Fatal` (`tornTail_storeR`'s pattern), stated jointly
over the WAL store `T` and the data side `S` (one data frame through the three steps, proving-3 #92 7562868393,
7562874649; the data helper proves the backend step, over the WAL helper's `ValidSnapshotEntries` fact on `Wh`):
`Wh ∗ Fx0` → (`bootstrapBackend(cfg, true)`) `Wh1 bkl ∗ Fxh bkl` → (`IsDirWriteable`) `Wh2 bkl ∗ Fxh2 bkl` →
(`bootstrapWALFromSnapshot`) no return. -/
abbrev walTornF.law (S : BtFData GF) (T : BtFWal GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    [∀ w, Timeless (X w)] (γw γk γhw γtw : GName) (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName),
    a.dir = srvWalDirOf cfg.DataDir' → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' → dc.dd = cfg.DataDir' →
    bootFirstG.haveBackend.law cfg iprop(T.Wh cfg a X γw γk γhw γtw ∗ S.Fx0 cfg dc cl g γt)
      (fun bkl => iprop(T.Wh1 cfg a X γw γk γhw γtw bkl ∗ S.Fxh cfg dc cl g γt bkl)) ∧
    bootFirstG.haveDirW.law cfg (fun bkl => iprop(T.Wh1 cfg a X γw γk γhw γtw bkl ∗ S.Fxh cfg dc cl g γt bkl))
      (fun bkl => iprop(T.Wh2 cfg a X γw γk γhw γtw bkl ∗ S.Fxh2 cfg dc cl g γt bkl)) ∧
    bootFirstG.haveTorn.law cfg (fun bkl => iprop(T.Wh2 cfg a X γw γk γhw γtw bkl ∗ S.Fxh2 cfg dc cl g γt bkl))

/-- `hDis` (see `walExistF.law`). -/
abbrev walDiscardF.law (T : BtFWal GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    [∀ w, Timeless (X w)] (γw γk γhw γtw : GName),
    a.dir = srvWalDirOf cfg.DataDir' → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
        T.Wu cfg a X γw γk γhw γtw }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Discard)) (Val #cfg.Logger'))
        (Val #cfg.DedicatedWALDir'))
    {{ (err : GoInterface), RET #err;
        ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∨
        ⌜err = interface.nil⌝ ∗ bootFs.walPartK cfg a ∗
          (∃ (i : Nat) (ic : w64 × w64), walRWF γw γk γhw .none (some (i, true, ic))) }}

/-- **`compK`'s `BtF`**: the first-start branch over the stores (see the file header), at the data side `S`. Inside the
`□ ∀`: the WAL store's area, extra body and names (`a X γw γk γhw γtw`), code's phase `w`, and the data store's names
(`dc cl g γt`). -/
def bootFirstS (S : BtFData GF) (T : BtFWal GF) (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (cs : List (List w8)) : IProp GF :=
  letI : MemStorReg GF := ⟨γ.reg⟩
  iprop(□ ∀ (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γtw : GName) (w : WalAbs)
      (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName),
    ⌜-- `bootstrap.spec`'s premises
      bootCfgOk cfg ∧ bootCfgFresh cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk ∧
      bootGo.idRaftOk cfg U ∧ bootGo.urlsNe U ∧ bootGo.bootURLsPlain U ∧ crypto.fips140.GodebugFips140Off ∧
      bootGo.initMapOk U cfg.InitialClusterToken' ∧ γ.vs = bootGo.ps U cfg.InitialClusterToken' ∧
      (∃ bl : List LogEntry, BootLog (bootGo.ps U cfg.InitialClusterToken')
        (bootGo.ctxs U cfg.InitialClusterToken') bl ∧ γ.boot = LogEntry.toEntries bl 0) ∧
      memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken' ∧
      threadBound GF ≤ 2 ^ 29 ∧ receiptBound GF ≤ 2 ^ 60 ∧
      -- the call's shape: the member's id, contexts and directory are the configuration's
      id = bootGo.id cfg U ∧ cs = bootGo.ctxs U cfg.InitialClusterToken' ∧
      dir = bootGo.dir U cfg.InitialClusterToken' ∧
      -- the stores at the member's directories
      a.dir = srvWalDirOf cfg.DataDir' ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧ dc.dd = cfg.DataDir' ∧
      (∀ w, Timeless (X w)) ∧
      -- the area's semantics is the file extension's (`compLeft_split`'s `a.ext = Sf`)
      a.ext = (inferInstance : ExtSemantics Fs.fsExt)⌝ -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        -- the WAL: the area's rows, code's witness, the store and the area's invariants, the payload's update at
        -- `Create`'s rename
        compLeftAK a dc.dd ∗ walRWF γw γk γhw w none ∗
        walStore walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗ walAreaInv a ∗
        (∀ md : WalMeta, X .none ==∗ X (.made md [] 0)) ∗
        -- the data: code's side at `first` and the store's invariant
        -- (applied by H7, 2026-12-09) compK `.fresh`'s row: code's side at the crash's `d`, with its tie
        (∃ d : DataAbs, ⌜d.pend = none⌝ ∗
          (⌜d.db = none ∨ ∃ D, d.db = some D ∧ bkImage.bkPreImage D⌝ ∨
            (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
             iprop(∃ i : Nat, WalFs.walNamed a.dir i))) ∗
          dataCodeF dc g d) ∗ isDataStore dc cl g γt ∗
        srvTermPos γ.cl ∗ (∃ H : http.HttpNet GF, bootNetOk H cfg U) ∗
        threadTok }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ (i0 : Fs.Ino) (h : WalH GF), bootOkK cfg γ id cs N dir b (some i0) (hw := some h) ∗
            ⌜h.toWalA = a⌝ ∗ walCreatedF γw γhw h (walMetaEnc id (bootGo.cid U cfg.InitialClusterToken')) ∗
            S.Qk cfg dc cl g γt i0 ∗ S.Fr cfg dc cl g γt) }})

instance bootFirstS_persistent (S : BtFData GF) (T : BtFWal GF) (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (cs : List (List w8)) :
    Persistent (bootFirstS (GF := GF) S T R cfg U γ id N dir cs) := by
  unfold bootFirstS; infer_instance

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **`wal.createUs` at the store's fresh arm** (`walStoreF_rename`, `walStoreF_createEnd`): from the checked phase, the
store, the area's invariant and the payload's update, the client of `bootstrapStorage` with `Q1` the renamed phase and
`Q2` the created WAL (`walCreatedF`). -/
theorem walCreateUsF (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γtw : GName)
    (i : Nat) (ic : w64 × w64) (id cid : w64) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗
      walAreaInv a ∗ walRWF γw γk γhw .none (some (i, true, ic)) ∗
      (∀ md : WalMeta, X .none ==∗ X (.made md [] 0)) ⊢
    wal.createUs a id cid
      (fun i' => walRWF γw γk γhw (.made (walMetaEnc id cid) [] 0) (some (i', false, (id, cid))))
      (fun h => walCreatedF γw γhw h (walMetaEnc id cid)) := by
  iintro ⟨#Hs, #Hai, Hw, Hu⟩
  unfold wal.createUs
  isplitl [Hw Hu]
  · iapply (walStoreF_rename a X (token γtw) γw γk γhw i ic id cid) $$ Hs Hw
    iexact Hu
  · iintro %i' %h %hh HQ1 Hnc
    iapply (walStoreF_createEnd a X (token γtw) γw γk γhw id cid i' h hh) $$ Hs Hai HQ1 Hnc

theorem bootFirstG.touchD.frame (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (F0 E : IProp GF)
    (h : bootFirstG.touchD.law cfg F0) : bootFirstG.touchD.law cfg iprop(F0 ∗ E) := by
  intro lg
  iintro %Φ ⟨Hp, Hz, H0, HE⟩ HΦ
  wp_apply (h lg) $$ [Hp Hz H0] as %err Hq
  · iframe Hp Hz H0
  iapply HΦ
  icases Hq with (⟨%Hne, Hf⟩ | ⟨%Heq, H0⟩)
  · ileft; iframe Hf; ipureintro; exact Hne
  · iright; iframe H0 HE; ipureintro; exact Heq

theorem bootFirstG.touchM.frame (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (F0 Fw Fsn E : IProp GF)
    (h : bootFirstG.touchM.law cfg F0 Fw Fsn) : bootFirstG.touchM.law cfg iprop(F0 ∗ E) iprop(Fw ∗ E) Fsn := by
  intro lg
  iintro %Φ ⟨Hp, Hz, H0, HE⟩ HΦ
  wp_apply (h lg) $$ [Hp Hz H0] as %err Hq
  · iframe Hp Hz H0
  iapply HΦ
  icases Hq with (⟨%Hne, Hf⟩ | ⟨%Heq, Hw, Hs⟩)
  · ileft; iframe Hf; ipureintro; exact Hne
  · iright; iframe Hw HE Hs; ipureintro; exact Heq

theorem bootFirstG.unsaved.frame (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Ft Fu Fh E1 E2 : IProp GF)
    (h : bootFirstG.unsaved.law cfg Ft Fu Fh) :
    bootFirstG.unsaved.law cfg iprop(Ft ∗ E1 ∗ E2) iprop(Fu ∗ E1 ∗ E2) iprop(Fh ∗ E2) := by
  iintro %Φ ⟨Hp, Hz, Ht, H1, H2⟩ HΦ
  wp_apply h $$ [Hp Hz Ht] as %b %err Hq
  · iframe Hp Hz Ht
  iapply HΦ
  icases Hq with (⟨%Hb, Hu⟩ | ⟨%Hb, Hh⟩)
  · ileft; iframe Hu H1 H2; ipureintro; exact Hb
  · iright; iframe Hh H2; ipureintro; exact Hb

theorem bootFirstG.rmBackend.frame (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fu Fv E1 E2 : IProp GF)
    (h : bootFirstG.rmBackend.law cfg Fu Fv) :
    bootFirstG.rmBackend.law cfg iprop(E1 ∗ E2 ∗ Fu) iprop((E1 ∗ E2) ∗ Fv) := by
  iintro %Φ ⟨Hp, Hz, HE1, HE2, Hu⟩ HΦ
  wp_apply h $$ [Hp Hz Hu] as %err Hq
  · iframe Hp Hz Hu
  iapply HΦ
  icases Hq with (⟨%Hne, Hf⟩ | ⟨%Heq, Hv⟩)
  · ileft; iframe Hf; ipureintro; exact Hne
  · iright; iframe HE1 HE2 Hv; ipureintro; exact Heq

/-- **`BtF` holds** (`bootstrap.wp_firstG` at the stores): from the callees, the data side's laws `hS` and the WAL
store's `hEx`, `hUn`, `hTorn`, `hDis` (named hypotheses). -/
theorem bootFirstS_holds (S : BtFData GF) (T : BtFWal GF)
    (hC : ∀ [MemStorReg GF], bootFirstG.callees (GF := GF) (hG := hG))
    (hS : BtFData.ok (GF := GF) S) (hRm : dataRemoveF.law (GF := GF) S) (hEx : walExistF.law (GF := GF) T) (hUn : walUnsavedF.law (GF := GF) T)
    (hTorn : walTornF.law (GF := GF) S T) (hDis : walDiscardF.law (GF := GF) T)
    -- no file-system error (`etcdFsNoErr`; `hcS ▸ cx.ne`, CompCrash:290)
    (hnf : backend.FsNoErrAll) :
    bootFirstK.law (GF := GF) (hG := hG) (fun R cfg U γ id N dir cs => bootFirstS S T R cfg U γ id N dir cs) := by
  intro R cfg U γ id N dir cs
  letI : MemStorReg GF := ⟨γ.reg⟩
  unfold bootFirstS
  iintro #Hpkg
  iintro !> %a %X %γw %γk %γhw %γtw %w %dc %cl %g %γt %Hp
  obtain ⟨Hcok, Hfresh, Hwb, Hdb, Hidr, Hune, HU, Hfips, HiOk, Hvs, Hlog, Hmem, Htb, Hrb, hid, hcs, hdir, Hadir, Hwd,
    hdd, hXt, hext⟩ := Hp
  have hfe : (letI := a.ext; Fs.FsNoErr) := by
    show @Fs.FsNoErr a.ext
    rw [hext]
    obtain ⟨Sio, h1, h2, h3, h4⟩ := hnf.ok
    exact ⟨Sio, h1, h3, h4, h2⟩
  haveI := hXt
  haveI : ThreadBoundLe GF (2 ^ 29) := ⟨Htb⟩
  haveI : ReceiptBoundLe GF (2 ^ 60) := ⟨Hrb⟩
  subst hid hcs hdir
  have hnf : cfg.UnsafeNoFsync' = false := Hcok.2.2.2.2.2.2
  have hTD := bootFirstG.touchD.frame cfg _ iprop(walRWF γw γk γhw w none ∗ iprop((∀ md : WalMeta, X .none ==∗ X (.made md [] 0)) ∗ walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗ walAreaInv a)) (hS.hTD cfg dc cl g γt a hdd)
  have hTM := bootFirstG.touchM.frame cfg _ _ _ iprop(walRWF γw γk γhw w none ∗ iprop((∀ md : WalMeta, X .none ==∗ X (.made md [] 0)) ∗ walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗ walAreaInv a)) (hS.hTM cfg dc cl g γt a hdd)
  have hSS := hS.hSS cfg dc cl g γt hdd
  have hTo := hTorn cfg a X γw γk γhw γtw dc cl g γt Hadir Hwd hdd
  have hUn' := bootFirstG.unsaved.frame cfg _ _ _ iprop((∀ md : WalMeta, X .none ==∗ X (.made md [] 0)) ∗ walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗ walAreaInv a) (S.Fx0 cfg dc cl g γt) (hUn cfg a X γw γk γhw γtw Hadir Hwd)
  have hRm' := bootFirstG.rmBackend.frame cfg _ _ (T.Wu cfg a X γw γk γhw γtw) (iprop((∀ md : WalMeta, X .none ==∗ X (.made md [] 0)) ∗ walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗ walAreaInv a)) (hRm cfg dc cl g γt hdd)
  -- `wal.Exist` at the store: `false` pins the checked phase (`createUs`), `true` keeps the kit
  have hEx' : bootFirstG.walExist.law cfg iprop(compLeftAK a dc.dd ∗ iprop(walRWF γw γk γhw w none ∗ iprop((∀ md : WalMeta, X .none ==∗ X (.made md [] 0)) ∗ walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗ walAreaInv a))) (S.Fx0 cfg dc cl g γt)
      (S.Fx cfg dc cl g γt) iprop(T.Wt cfg a X γw γk γhw γtw ∗ iprop((∀ md : WalMeta, X .none ==∗ X (.made md [] 0)) ∗ walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗ walAreaInv a) ∗ S.Fx0 cfg dc cl g γt) a (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken') (fun i' => walRWF γw γk γhw (.made (walMetaEnc (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken')) [] 0) (some (i', false, (bootGo.id cfg U, bootGo.cid U cfg.InitialClusterToken')))) (fun h => walCreatedF γw γhw h (walMetaEnc (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken'))) := by
    iintro %Φ ⟨#Hwp, ⟨Hl, Hw, Hu, #Hs, #Hai⟩, Hx0⟩ HΦ
    iapply wp_fupd
    wp_apply (hEx cfg a X γw γk γhw γtw w Hadir Hwd hfe) $$ [Hl Hw] as %b Hq
    · rw [hdd]; iframe Hl Hw Hs Hai
    icases Hq with (⟨%Hb, Hpk, %i, %ic, Hc⟩ | ⟨%Hb, Ht⟩)
    · imod (hS.hNoWal cfg dc cl g γt hdd) $$ Hx0 with Hx
      imodintro
      iapply HΦ
      ileft
      iframe Hpk Hx
      isplitr
      · ipureintro; exact Hb
      iapply walCreateUsF a X γw γk γhw γtw i ic (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken')
      iframe Hs Hai Hc Hu
    · imodintro
      iapply HΦ
      iright
      iframe Ht Hu Hs Hai Hx0
      ipureintro; exact Hb
  have hDis' : bootFirstG.discard.law cfg iprop((T.Wu cfg a X γw γk γhw γtw ∗ iprop((∀ md : WalMeta, X .none ==∗ X (.made md [] 0)) ∗ walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗ walAreaInv a)) ∗ S.Fx cfg dc cl g γt)
      (S.Fx cfg dc cl g γt) a (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken') (fun i' => walRWF γw γk γhw (.made (walMetaEnc (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken')) [] 0) (some (i', false, (bootGo.id cfg U, bootGo.cid U cfg.InitialClusterToken')))) (fun h => walCreatedF γw γhw h (walMetaEnc (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken'))) := by
    iintro %Φ ⟨#Hwp, Hz, ⟨Hwu, Hu, #Hs, #Hai⟩, Hx⟩ HΦ
    wp_apply (hDis cfg a X γw γk γhw γtw Hadir Hwd) $$ [Hz Hwu] as %err Hq
    · iframe Hz Hwu
    iapply HΦ
    icases Hq with (⟨%Hne, Hf⟩ | ⟨%Heq, Hpk, %i, %ic, Hc⟩)
    · ileft; iframe Hf; ipureintro; exact Hne
    · iright
      iframe Hpk Hx
      isplitr
      · ipureintro; exact Heq
      iapply walCreateUsF a X γw γk γhw γtw i ic (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken')
      iframe Hs Hai Hc Hu
  have hcore := bootstrap.wp_firstG hC cfg U γ N TLink.triv (fun _ => iprop(True))
    iprop((compLeftAK a dc.dd ∗ S.Fd cfg dc cl g γt) ∗ iprop(walRWF γw γk γhw w none ∗ iprop((∀ md : WalMeta, X .none ==∗ X (.made md [] 0)) ∗ walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗ walAreaInv a))) iprop(compLeftAK a dc.dd ∗ iprop(walRWF γw γk γhw w none ∗ iprop((∀ md : WalMeta, X .none ==∗ X (.made md [] 0)) ∗ walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗ walAreaInv a)))
    (S.Fsn cfg dc cl g γt) (S.Fx0 cfg dc cl g γt) (S.Fx cfg dc cl g γt) (S.Fr cfg dc cl g γt)
    iprop(T.Wt cfg a X γw γk γhw γtw ∗ iprop((∀ md : WalMeta, X .none ==∗ X (.made md [] 0)) ∗ walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗ walAreaInv a) ∗ S.Fx0 cfg dc cl g γt)
    iprop(T.Wu cfg a X γw γk γhw γtw ∗ iprop((∀ md : WalMeta, X .none ==∗ X (.made md [] 0)) ∗ walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗ walAreaInv a) ∗ S.Fx0 cfg dc cl g γt)
    iprop((T.Wu cfg a X γw γk γhw γtw ∗ iprop((∀ md : WalMeta, X .none ==∗ X (.made md [] 0)) ∗ walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw w ∗ X w)) (token γtw) ∗ walAreaInv a)) ∗ S.Fx cfg dc cl g γt)
    iprop(T.Wh cfg a X γw γk γhw γtw ∗ S.Fx0 cfg dc cl g γt)
    (fun bkl => iprop(T.Wh1 cfg a X γw γk γhw γtw bkl ∗ S.Fxh cfg dc cl g γt bkl))
    (fun bkl => iprop(T.Wh2 cfg a X γw γk γhw γtw bkl ∗ S.Fxh2 cfg dc cl g γt bkl))
    hTD hTM hSS a (fun i' => walRWF γw γk γhw (.made (walMetaEnc (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken')) [] 0) (some (i', false, (bootGo.id cfg U, bootGo.cid U cfg.InitialClusterToken')))) (fun h => walCreatedF γw γhw h (walMetaEnc (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken'))) hEx' hUn' hTo.1 hTo.2.1 hTo.2.2 hRm' hDis'
    (S.mf cfg dc cl g γt) (S.D0 cfg dc cl g γt) (S.Qc0 cfg dc cl g γt) (S.Qo0 cfg dc cl g γt) (S.xb cfg dc cl g γt)
    (S.Qk cfg dc cl g γt) (hS.hBEx cfg dc cl g γt hdd) (hS.hmd cfg dc cl g γt)
    hnf Hidr Hune HU Hfips HiOk Hvs Hlog Hmem Hwd
  iintro %Φ !> ⟨Hzap, Hfg, Hvoff, Hro, Hreg, Hl, Hw, #Hs, #Hai, Hu, Hdc, Hds, #Htp, Hnet, Htok⟩ HΦ
  iapply wp_fupd
  icases Hdc with ⟨%d, %hpend, Htie, Hdc⟩
  imod (hS.hFd cfg dc cl g γt a d hdd hpend) $$ Htie Hds Hdc with Hd
  ihave #Hic := hS.hIc cfg dc cl g γt γ.cl
  ihave #Hpl := hS.hPath cfg dc cl g γt hdd
  ihave Hop := hS.hOpen cfg dc cl g γt hdd
  wp_apply hcore $$ [Hzap Hfg Hvoff Hro Hreg Hl Hw Hu Hd Hop Hnet] as %b %err Hb
  · iframe Hzap Hfg Hvoff Hro Hreg Hop Hic Hpl Htp Hnet; try iframe Hpkg
    isplitr
    · ipureintro; exact ⟨Hcok, Hfresh, Hwb, Hdb, hS.hPre cfg dc cl g γt⟩
    isplitl [Hl Hw Hu Hd]
    · iframe Hl Hd Hw Hu Hs Hai
    try simp only [TLink.triv]
    iintro %_; itrivial
  try imodintro
  iapply HΦ
  iframe Htok
  iexact Hb

end proof

end Robust
end etcd_dist
end EtcdGrove
end Perennial
