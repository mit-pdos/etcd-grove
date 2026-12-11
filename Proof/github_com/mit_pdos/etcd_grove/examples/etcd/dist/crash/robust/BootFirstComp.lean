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
  store's (`walStoreF_renameC` with the payload's accessor `btfCreUpd X`, `walStoreF_createEndA` with the keep slot's
  accessor `btfSlotAcc a γhw`: `BtFCreateC.lean`), so `Q2 h := walCreatedS γw γhw h md`;
* **the data store** at `.first` (`dataCodeF dc g`, `isDataStore dc cl g γt`): its first-start side is the parameter
  `S : BtFData GF` (the touches' and snapshot's resources, `removeBackendDurably` on a named blank WAL, the open's mode
  and frames) with its laws `S.ok`
  (named hypothesis; n2os's or ours: no first-start data op exists yet). Generic in the data `D0` the open finds (lead,
  #92 7562290602: `dataCodeF c g d` with `d.db = none ∨ preCreate D` is coming).
(#92 7607355847) The link and row `Lk`, `Ir` are the caller's (quantified, as `bootstrapContractF`'s, so that the
contract fits the core's `bootContractL`; `bootstrap` does not use them); the frame `R` is unused (as
`bootRestartS`'s).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartComp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.BootFirstG
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalCreateOps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFCreateC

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
the configuration, the data store's names `dc cl g γt` and (#92 7563300177) the data state `d` code's `dataCodeF`
holds at compK's `.fresh` arm: the data side's start `Fd`, the snapshot's input `Fsn`, the backend file's side after
the snapshot `Fx0` and the open's file input `Fx` (after `wal.Exist`'s `false` at the same `d`, or after
`removeBackendDurably` on a named blank WAL at the state it leaves), the rest `Fr`, the open's mode `mf`, the data it
finds `D0`, its frames `Qc0 Qo0`, what an existing file means `xb`, the path law's rest `Qk`, and the member's
persistent fact `Pm` (#92 7563300177: `memberInvX` once compK `.fresh` carries it) at the WAL store's payload `X`, the
coupling context and the data store's names. -/
structure BtFData (GF : BundledGFunctors) [hG : HeapGS HasLC.hasLC GF] where
  Fd : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → IProp GF
  /-- (X3) the start after `TouchDirAll(cfg.DataDir)`: `touchD`'s success post, `touchM`'s pre -/
  Fd' : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → IProp GF
  Fsn : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → IProp GF
  Fx0 : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → IProp GF
  Fx : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → IProp GF
  Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → IProp GF
  /-- (#92 D28 (2), E #92 7610301042) at the open's inputs `fo` (`DataFO`: the certificate, output and their saved
  predicates' names, allocated by the caller once the run's names exist) -/
  mf : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataFO GF →
    BModeF HasLC.hasLC GF
  D0 : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → backend.Data
  Qc0 : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs →
    Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF
  Qo0 : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs →
    Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF
  xb : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → Prop
  Qk : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → Fs.Ino →
    IProp GF
  /-- WT-1's `haveWAL` path (`walTornF.law`, joint with the WAL store's `T.Wh/Wh1/Wh2`, proving-3 #92 7562868393,
  7562874649), and `Unsaved`'s error arm's (`walHaveErrF.law`, with `T.We/We1/We2`, #92 7563477428): after
  `bootstrapBackend(cfg, true)` from `Fx0` (no `bkPreImage` assumed: a named WAL can sit beside a
  live backend, F12), the opened backend's record at `bkl` and leftovers; after `IsDirWriteable`, exactly the data
  side's half of `bootstrapWALFromSnapshot.wp_filesLentG`'s pre (`bkl ↦ bb`, `snapOptCC`, `isMetaBackend`, the
  View/RT/BL rows, the cindex view and rows). -/
  Fxh : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → Loc → IProp GF
  Fxh2 : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → Loc → IProp GF
  /-- (#92 7563300177) the member's persistent fact, `memberInvX X cl dc g` once compK `.fresh` carries it -/
  Pm : (WalAbs → IProp GF) → DataCl GF → DataN → DataG → GName → GName → GName → IProp GF

/-- **The data side's laws** (named hypothesis of `bootFirstS_holds`; the data helper's): `Pm` persistent; from the
store and code's side at `first` at the state `d`, the start `Fd`; the two touches with the WAL area's rows passing
through; the snapshot; `wal.Exist`'s `false` (joint with the WAL side's output); the open's `Exist`, wand, pre-image,
certificate law, crash tag and path law, at every data state. -/
structure BtFData.ok (S : BtFData GF) : Prop where
  hPm : ∀ X C dc g γnm γhw γds, Persistent (S.Pm X C dc g γnm γhw γds)
  /-- (applied by H7, 2026-12-09: `dataCodeF` at the crash's `d` with compK `.fresh`'s tie, 4345ac7522; #92 H7-gnm,
  applied by H7 2026-12-09: the tie's WAL disjunct is the WAL store's named mark at `γnm`) -/
  hFd : ∀ cfg dc cl g γt (a : WalA GF) (γnm γds : GName) (d : DataAbs), dc.dd = cfg.DataDir' → d.pend = none →
    -- (#92 F14, E OK 7618348864) the data directory's fit and the client's step and fresh laws (`bootFirstS`'s
    -- premises), and code's first payload's input `cl.Rk0` (`bootFirstS`'s pre): the open's inputs `Fx0` holds
    Fs.DirFits dc.dd → (⊢ kbStepI cl.KBc cl.IC) → (⊢ □ (cl.KBown ∗ cl.Rk0 ==∗ cl.KBc ∅ ∅)) →
    ⊢ (⌜d.db = none ∨ ∃ D, d.db = some D ∧ bkImage.bkPreImage D⌝ ∨
        iprop(∃ i : Nat, Perennial.EtcdGrove.Robust.walNamedMark γnm i)) -∗
      isDataStore dc cl g γt -∗ dataCodeF dc cl g d -∗ cl.Rk0 ==∗ S.Fd cfg dc cl g γt d
  hTD : ∀ cfg dc cl g γt (a : WalA GF) (d : DataAbs), dc.dd = cfg.DataDir' →
    bootFirstG.touchD.law cfg iprop(compLeftAK a dc.dd ∗ S.Fd cfg dc cl g γt d)
      iprop(compLeftAK a dc.dd ∗ S.Fd' cfg dc cl g γt d)
  hTM : ∀ cfg dc cl g γt (a : WalA GF) (d : DataAbs), dc.dd = cfg.DataDir' →
    bootFirstG.touchM.law cfg iprop(compLeftAK a dc.dd ∗ S.Fd' cfg dc cl g γt d) (compLeftAK a dc.dd)
      (S.Fsn cfg dc cl g γt d)
  /-- (#92 7607355847, the snapshot map) `bootstrapSnapshot`: its `TouchDirAll(cfg.SnapDir())` is the data store's
  `member/snap` mkdir, the step that sets the snapshot directory's pin `g.γps` on a first start, the only point where
  the member's snapshot map can be taken out of the member invariant's not-born arm (`compX_takeSnapMap`,
  `CompLendFresh.lean`: both unset halves `dataPinNone` refute an earlier take, which `dataPin`, persistent, cannot).
  So the step hands the map out, whole and empty, at the data store's name `dc.γd` (the member's, `C.γ.snapLoc id =
  some N.c.γd`, `compDiskI`), for `bootstrap`'s post and `NewServer`'s `snapDir_init`. Lent to it, and given back:
  the member's fact `Pm` and the WAL store (to open the member invariant and refute a born member) and code's WAL
  witness at the fresh phase `walRWF … w none` (its half of the store's state, at a fresh phase). -/
  hSS : ∀ cfg dc cl g γt (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds γtw : GName) (w : WalAbs)
      (d : DataAbs), dc.dd = cfg.DataDir' →
    bootFirstG.snap.law cfg
      iprop(S.Fsn cfg dc cl g γt d ∗ S.Pm X cl dc g γnm γhw γds ∗
        walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w))
          (token γtw) ∗
        walRWF γw γk γhw γhw2 w none)
      iprop(S.Fx0 cfg dc cl g γt d ∗ walRWF γw γk γhw γhw2 w none)
      -- (#92 P17 route (A), 7608668884) the map stays in the store's snapshot-directory invariant, allocated at the
      -- mkdir: the post no longer hands it out
      iprop(S.Fr cfg dc cl g γt)
  /-- no WAL, or one whose name is not durable (`wal.Exist`'s `false`), joint with the WAL side's output (#92
  7563300177: the custody's tie `tie ∨ walNamed` is decided by refuting `walNamed` with the WAL's `false` output):
  the backend file's side is the open's input at the same state `d`. (#92 7564015274) With the WAL store's invariant
  (the checked fresh state refutes `walNamed`) and the member's fact, under the crash token's update. -/
  hNoWal : ∀ cfg dc cl g γt (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds γtw : GName) (d : DataAbs) (w' : WalAbs)
      (i : Nat) (ic : w64 × w64), dc.dd = cfg.DataDir' → a.dir = srvWalDirOf cfg.DataDir' →
      (w' = .none ∨ ∃ md, w' = .made md [] 0) →
      -- (#92 H7-gnm, applied by H7 2026-12-09) an `Exist` pin (`walCheckedF_noMark` refutes the mark there)
      ic.2 = W64 0 →
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
      S.Pm X cl dc g γnm γhw γds ∗
      -- (#92 7565228978 item 1) compK `.fresh`'s tie at this `a` (`hFd`'s premise, kept; #92 H7-gnm, applied by H7
      -- 2026-12-09: its WAL disjunct is the store's named mark)
      (⌜d.db = none ∨ ∃ D, d.db = some D ∧ bkImage.bkPreImage D⌝ ∨
        iprop(∃ i : Nat, Perennial.EtcdGrove.Robust.walNamedMark γnm i)) ∗
      bootFs.walPartK cfg a ∗ walRWF γw γk γhw γhw2 w' (some (i, true, ic)) ∗ S.Fx0 cfg dc cl g γt d ⊢
      |NC={⊤}=> (bootFs.walPartK cfg a ∗ walRWF γw γk γhw γhw2 w' (some (i, true, ic)) ∗ S.Fx cfg dc cl g γt d)
  hBEx : ∀ cfg dc cl g γt (d : DataAbs), dc.dd = cfg.DataDir' →
    bootFirstG.backendExist.law cfg (S.Fx cfg dc cl g γt d) (S.D0 cfg dc cl g γt d) (S.xb cfg dc cl g γt d)
  /-- (#92 7563300177) the pre-image at the open's input (no longer at every name: `D0` is code's data) -/
  hPre : ∀ cfg dc cl g γt (d : DataAbs), dc.dd = cfg.DataDir' →
    S.Fx cfg dc cl g γt d ⊢ ⌜bkImage.bkPreImage (S.D0 cfg dc cl g γt d)⌝
  /-- (#92 P14, 7608654309) at `fsync` on: `--unsafe-no-fsync` is outside theorem A, and the consumer has it
  (`bootCfgOk`'s last conjunct). -/
  hOpen : ∀ cfg dc cl g γt (fo : DataFO GF), dc.dd = cfg.DataDir' → cfg.UnsafeNoFsync' = false →
    -- (#92 P15 (iv), E #92 7615595371) every pre-image is admitted before `wal.Create` (`bootFirstS`'s premise, P20)
    (∀ D, bkImage.bkPreImage D → cl.C.preCreate D) →
    -- (#92 P15 KBsync, E #92 7615595371) the client's resync law (`DataClF.KBsync` at the generation's names)
    (⊢ backend.kbSyncI cl.KBc cl.Out) →
    -- (#92 D32) at the client's certificate and output: the open's step and sync laws are the client's
    fo.IC = cl.IC → fo.Out = cl.Out →
    -- (#92 P15 F-d, E #92 7615595371) the crash-mode open's three credits (as the restart's `dataOpenIn`), from
    -- `bootFirstS`'s pre; (#92 D28 (2)) with the open's saved predicates
    ⊢ £ 3 -∗ dataFOIn g fo -∗ ∀ (d : DataAbs), S.Fx cfg dc cl g γt d -∗ ∀ (P : backend.BParams) (W Pk : backend.BNames → IProp GF),
      backend.newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' (S.D0 cfg dc cl g γt d)
        (S.Qc0 cfg dc cl g γt d) (S.Qo0 cfg dc cl g γt d) P W Pk (S.mf cfg dc cl g γt fo)
  hmd : ∀ cfg dc cl g γt fo (i : Fs.Ino), ((S.mf cfg dc cl g γt fo).at i).tagOf = some i
  hPath : ∀ cfg dc cl g γt fo, dc.dd = cfg.DataDir' →
    ⊢ ∀ (d : DataAbs) (i0 : Fs.Ino), bootPathLaw cfg (S.Qo0 cfg dc cl g γt d) i0 (S.mf cfg dc cl g γt fo)
      (S.Qk cfg dc cl g γt d i0)

/-- **The WAL store's first-start side on a named blank WAL** (a parameter of `bootFirstS` until proving-3's WAL helper
states it): at the configuration, the area, the store's extra body and names, the state after `wal.Exist`'s `true`
(`Wt`) and after `wal.Unsaved`'s `true` (`Wu`). -/
structure BtFWal (GF : BundledGFunctors) [hG : HeapGS HasLC.hasLC GF] where
  Wt : go_etcd_io.etcd.server.v3.config.ServerConfig → WalA GF → (WalAbs → IProp GF) → GName → GName → GName → GName → GName → GName → GName →
    IProp GF
  Wu : go_etcd_io.etcd.server.v3.config.ServerConfig → WalA GF → (WalAbs → IProp GF) → GName → GName → GName → GName → GName → GName → GName →
    IProp GF
  /-- WT-1 (`Unsaved` at `(false, nil)`): the `haveWAL` path's resources, then after its backend (at the record) and
  after the WAL directory's probe. -/
  Wh : go_etcd_io.etcd.server.v3.config.ServerConfig → WalA GF → (WalAbs → IProp GF) → GName → GName → GName → GName → GName → GName → GName →
    IProp GF
  Wh1 : go_etcd_io.etcd.server.v3.config.ServerConfig → WalA GF → (WalAbs → IProp GF) → GName → GName → GName → GName → GName → GName → GName →
    Loc → IProp GF
  Wh2 : go_etcd_io.etcd.server.v3.config.ServerConfig → WalA GF → (WalAbs → IProp GF) → GName → GName → GName → GName → GName → GName → GName →
    Loc → IProp GF
  /-- (#92 7563477428) `Unsaved`'s error (Go keeps the WAL, bootstrap.go:89-101): the `haveWAL` path's resources, then
  after its backend and after the WAL directory's probe. -/
  We : go_etcd_io.etcd.server.v3.config.ServerConfig → WalA GF → (WalAbs → IProp GF) → GName → GName → GName → GName → GName → GName → GName →
    IProp GF
  We1 : go_etcd_io.etcd.server.v3.config.ServerConfig → WalA GF → (WalAbs → IProp GF) → GName → GName → GName → GName → GName → GName → GName →
    Loc → IProp GF
  We2 : go_etcd_io.etcd.server.v3.config.ServerConfig → WalA GF → (WalAbs → IProp GF) → GName → GName → GName → GName → GName → GName → GName →
    Loc → IProp GF

/-- **The payload's update at `wal.Discard`'s commit** (gap 6, #92 7563495989; mask per #92 7563938717 (B)): from a
blank WAL back to `none`, as a fancy update at the mask `wal.Discard`'s store commit fires at (`walAuMask` less the
store's own `walStoreN`), so that the member's half of `walFresh`, inside `inv memberN` (`memberN` is disjoint from
both), can be taken and put back within it. (C, #92 7564003783) It borrows the frame `Fd` (the data side's `S.Fx`,
whose code half reads the backend `.absent`) and the generation's `notCrashed` (the commit's accessor's), and gives
both back. -/
abbrev btfDiscUpd (X : WalAbs → IProp GF) (Fd : IProp GF) : IProp GF :=
  iprop(∀ md : WalMeta, notCrashed -∗ Fd -∗ X (.made md [] 0) ={WalFs.walAuMask \ ↑walStoreN}=∗
    notCrashed ∗ Fd ∗ X .none)

/-- **`removeBackendDurably` on the fresh data store, joint with the WAL side** (named hypothesis `dataRemoveF.law`;
the data helper's, #92 7563300177, the removal window between the unlink and the sync: the generation's
`walNoPendG` half-lent from the WAL store's `compPendK` to the window and returned at the sync, the store's phase read
through `walUnsavedLensF.law`): on a named blank WAL, from the WAL store's invariant, the member's persistent fact
`Pm`, the WAL side `Wu` and the backend file's side `Fx0` at `d`, `removeBackendDurably(cfg)` gives `Wu` back and the
open's input `Fx` at the state it leaves (the file gone, durably), or errs. -/
abbrev dataRemoveF.law (S : BtFData GF) (T : BtFWal GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName) (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName)
    (d : DataAbs),
    a.dir = srvWalDirOf cfg.DataDir' → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' → dc.dd = cfg.DataDir' →
    bootFirstG.rmBackend.law cfg
      iprop(walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
        S.Pm X cl dc g γnm γhw γds ∗ T.Wu cfg a X γw γk γhw γhw2 γnm γds γtw ∗ S.Fx0 cfg dc cl g γt d)
      -- (F12 T6, F2; #84 7579284874) and the generation's backend-removed flag shot (for `wal.Discard`'s pre)
      iprop(T.Wu cfg a X γw γk γhw γhw2 γnm γds γtw ∗ walRmShot γds ∗ ∃ d' : DataAbs, ⌜d'.db = none⌝ ∗ S.Fx cfg dc cl g γt d')

/-- **The payload's update at `Discard`'s commit** (named hypothesis `dataDiscardUpdF.law`, the data helper's; #92
7563495989, gap 6): after the removal (the backend `.absent`), the member's fact and the open's input give the update
`wal.Discard`'s commit runs on the store's payload, from a blank WAL back to `none`. -/
abbrev dataDiscardUpdF.law (S : BtFData GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (X : WalAbs → IProp GF) (dc : DataN) (cl : DataCl GF)
    (g : DataG) (γt γnm γhw γds : GName) (d : DataAbs), dc.dd = cfg.DataDir' → d.db = none →
    S.Pm X cl dc g γnm γhw γds ⊢ btfDiscUpd X (S.Fx cfg dc cl g γt d)

/-- **The WAL store's first-start laws** (named hypotheses `walExistF.law`, `walUnsavedF.law`, `walDiscardF.law`,
`walUnsavedLensF.law`; proving-3's WAL helper's, #92 7562496710), on the store at its fresh arm with code's unpinned
witness `walRWF … w none` and the area's rows `compLeftAK`:
* `hEx`: `wal.Exist` answers `false` (no WAL, or a WAL whose name is not durable), pinning the store's fresh arm at the
  checked phase at `.none` or (gap 4, #92 7563300177: a crash between `Create`'s rename and its directory sync) an
  unnamed `.made md [] 0`, and giving `bootstrapStorage`'s `bootFs.walPartK`; or `true` (a named blank WAL a crashed
  earlier attempt left), `Wt`;
* `hUn`: `wal.Unsaved` on `Wt`: `(true, nil)` and `Wu`; `(false, nil)` and `Wh` (WT-1,
  `nonissues/etcd-wal-torn-type-byte-unbootable.md`: a state frame whose type byte is torn to 0); or an error and `We`
  (#92 7563477428);
* `hTorn` (`walTornF.law S T`, joint with the data side, which `Wt`'s arm carries as `Fx0` beside `Wt`/`Wh`): on
  WT-1's arm, the `haveWAL` path (`bootstrapBackend(cfg, true)`, `IsDirWriteable`) reaches
  `bootstrapWALFromSnapshot`, which does not return (`ReadAll` fails on type 0; `Fatal`); `hHErr` (`walHaveErrF.law
  S T`) the same on `Unsaved`'s error arm;
* `hDis`: `wal.Discard` on `Wu` and the payload's update back to `none` (gap 6): an error, or the checked phase and
  `bootFs.walPartK`, as `hEx`'s `false`;
* `walUnsavedLensF.law` (the data helper's premise for `dataRemoveF.law`, not `bootFirstS_holds`'): `Wu` exposes
  code's witness at a phase that is not pending. -/
abbrev walExistF.law (T : BtFWal GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName) (w : WalAbs),
    a.dir = srvWalDirOf cfg.DataDir' → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' →
    -- (#92 7563550892, gap 7) the area's row for the data directory (`bootFs.walPartK`'s pure part)
    (∃ jd, (cfg.DataDir', jd) ∈ a.R ∧ cfg.DataDir' ≠ a.r) →
    -- (proving-3 #92 7563038108) no file-system error at the area's semantics: `wal.Unsaved`'s `(true, nil)` at a clean
    -- blank WAL and `wal.Discard` need it (the WAL helper carries it in `Wt`/`Wu`/`Wh`)
    (letI := a.ext; Fs.FsNoErr) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ compLeftAK a cfg.DataDir' ∗
        walRWF γw γk γhw γhw2 w none ∗
        walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
        walAreaInv a }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #cfg.DedicatedWALDir'))
    {{ (b : Bool), RET #b;
        ⌜b = false⌝ ∗ bootFs.walPartK cfg a ∗
          (∃ (w' : WalAbs) (i : Nat) (ic : w64 × w64), ⌜w' = .none ∨ ∃ md, w' = .made md [] 0⌝ ∗
            -- (#92 H7-gnm, applied by H7 2026-12-09) an `Exist` pin
            ⌜ic.2 = W64 0⌝ ∗ walRWF γw γk γhw γhw2 w' (some (i, true, ic))) ∨
        ⌜b = true⌝ ∗ T.Wt cfg a X γw γk γhw γhw2 γnm γds γtw }}

/-- `hUn` (see `walExistF.law`). -/
abbrev walUnsavedF.law (T : BtFWal GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName),
    a.dir = srvWalDirOf cfg.DataDir' → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' →
    bootFirstG.unsaved.law cfg (T.Wt cfg a X γw γk γhw γhw2 γnm γds γtw) (T.Wu cfg a X γw γk γhw γhw2 γnm γds γtw) (T.Wh cfg a X γw γk γhw γhw2 γnm γds γtw)
      (T.We cfg a X γw γk γhw γhw2 γnm γds γtw)

/-- **The WAL side's lens on `Wu`** (#92 7563300177, H7-d11 (T1); weakened to admit `.none`, #92 7563530235): after
`wal.Unsaved`'s `true`, code's witness `walRWF … w p` at a phase that is not pending (`none`, a clean nothing-saved
WAL, or `unsaved`), lent out and returned; nothing changes custody. The data helper's premise for `dataRemoveF.law`. -/
abbrev walUnsavedLensF.law (T : BtFWal GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName),
    a.dir = srvWalDirOf cfg.DataDir' → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' →
    T.Wu cfg a X γw γk γhw γhw2 γnm γds γtw ⊢
      ∃ w : WalAbs, ghostVar γw (1 : Qp).half w ∗
        ⌜w.fresh? = some .none ∨ ∃ md, w.fresh? = some (.unsaved md)⌝ ∗
        (ghostVar γw (1 : Qp).half w -∗ T.Wu cfg a X γw γk γhw γhw2 γnm γds γtw)

/-- `hTorn` (see `walExistF.law`): WT-1's `haveWAL` path ends in `Fatal` (`tornTail_storeR`'s pattern), stated jointly
over the WAL store `T` and the data side `S` (one data frame through the three steps, proving-3 #92 7562868393,
7562874649; the data helper proves the backend step, over the WAL helper's `ValidSnapshotEntries` fact on `Wh`):
`Wh ∗ Fx0` → (`bootstrapBackend(cfg, true)`) `Wh1 bkl ∗ Fxh bkl` → (`IsDirWriteable`) `Wh2 bkl ∗ Fxh2 bkl` →
(`bootstrapWALFromSnapshot`) no return. -/
abbrev walTornF.law (S : BtFData GF) (T : BtFWal GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName) (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName)
    (d : DataAbs),
    a.dir = srvWalDirOf cfg.DataDir' → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' → dc.dd = cfg.DataDir' →
    -- (#92, H7 2026-12-09, applied by H7) the torn path's one config fact (openWALFromSnapshot's SetUnsafeNoFsync)
    cfg.UnsafeNoFsync' = false →
    bootFirstG.haveBackend.law cfg iprop(T.Wh cfg a X γw γk γhw γhw2 γnm γds γtw ∗ S.Fx0 cfg dc cl g γt d)
      (fun bkl => iprop(T.Wh1 cfg a X γw γk γhw γhw2 γnm γds γtw bkl ∗ S.Fxh cfg dc cl g γt d bkl)) ∧
    bootFirstG.haveDirW.law cfg (fun bkl => iprop(T.Wh1 cfg a X γw γk γhw γhw2 γnm γds γtw bkl ∗ S.Fxh cfg dc cl g γt d bkl))
      (fun bkl => iprop(T.Wh2 cfg a X γw γk γhw γhw2 γnm γds γtw bkl ∗ S.Fxh2 cfg dc cl g γt d bkl)) ∧
    bootFirstG.haveTorn.law cfg
      (fun bkl => iprop(T.Wh2 cfg a X γw γk γhw γhw2 γnm γds γtw bkl ∗ S.Fxh2 cfg dc cl g γt d bkl))

/-- `hHErr` (see `walExistF.law`; #92 7563477428, an open named hypothesis until M5, beside `tornLawF`): on
`Unsaved`'s error arm Go keeps the WAL (bootstrap.go:89-101) and the `haveWAL` path ends in `Fatal` (`ReadAll` meets
the decoder error `Unsaved` met: same bytes, same decoder), as `walTornF.law`'s three steps from `We` (the data side's
frames `Fxh`/`Fxh2` shared with it). -/
abbrev walHaveErrF.law (S : BtFData GF) (T : BtFWal GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName) (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName)
    (d : DataAbs),
    a.dir = srvWalDirOf cfg.DataDir' → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' → dc.dd = cfg.DataDir' →
    -- (#92, H7 2026-12-09, applied by H7) the torn path's one config fact (openWALFromSnapshot's SetUnsafeNoFsync)
    cfg.UnsafeNoFsync' = false →
    bootFirstG.haveBackend.law cfg iprop(T.We cfg a X γw γk γhw γhw2 γnm γds γtw ∗ S.Fx0 cfg dc cl g γt d)
      (fun bkl => iprop(T.We1 cfg a X γw γk γhw γhw2 γnm γds γtw bkl ∗ S.Fxh cfg dc cl g γt d bkl)) ∧
    bootFirstG.haveDirW.law cfg (fun bkl => iprop(T.We1 cfg a X γw γk γhw γhw2 γnm γds γtw bkl ∗ S.Fxh cfg dc cl g γt d bkl))
      (fun bkl => iprop(T.We2 cfg a X γw γk γhw γhw2 γnm γds γtw bkl ∗ S.Fxh2 cfg dc cl g γt d bkl)) ∧
    bootFirstG.haveTorn.law cfg
      (fun bkl => iprop(T.We2 cfg a X γw γk γhw γhw2 γnm γds γtw bkl ∗ S.Fxh2 cfg dc cl g γt d bkl))

/-- `hDis` (see `walExistF.law`; gap 6, #92 7563495989: the payload's update back to `none` at the commit). -/
abbrev walDiscardF.law (T : BtFWal GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds γtw : GName) (Fd : IProp GF),
    a.dir = srvWalDirOf cfg.DataDir' → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' →
    -- (#92 7563550892, gap 7) the area's row for the data directory
    (∃ jd, (cfg.DataDir', jd) ∈ a.R ∧ cfg.DataDir' ≠ a.r) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
        T.Wu cfg a X γw γk γhw γhw2 γnm γds γtw ∗ Fd ∗ btfDiscUpd X Fd ∗
        -- (F12 T6, F2) the generation's backend removed (`removeBackendDurably`'s commit, before `Discard`)
        walRmShot γds }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Discard)) (Val #cfg.Logger'))
        (Val #cfg.DedicatedWALDir'))
    {{ (err : GoInterface), RET #err;
        ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∨
        ⌜err = interface.nil⌝ ∗ Fd ∗ bootFs.walPartK cfg a ∗
          (∃ (i : Nat) (ic : w64 × w64), walRWF γw γk γhw γhw2 .none (some (i, true, ic))) }}

/-- **What the WAL store's side carries through the first start** beside code's witness: `Create`'s two accessors
(#92 7607355847: P3, the payload's at the rename, `btfCreUpd X`; P2, the run's keep slot's at the end, `btfSlotAcc`,
which gives the quarter of the handle's one-shot `Create`'s end shoots), the store's and the area's invariants and the
member's fact `Pm`. -/
def btfKit (S : BtFData GF) (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds γtw : GName) (dc : DataN)
    (cl : DataCl GF) (g : DataG) (d : DataAbs) : IProp GF :=
  iprop(btfCreUpd X ∗ btfCreShoot γhw ∗ btfSlotAcc a γhw ∗
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
    walAreaInv a ∗ S.Pm X cl dc g γnm γhw γds ∗
    -- (#92 7565228978 item 1) compK `.fresh`'s tie at the area `a`, for `hNoWal` (persistent; #92 H7-gnm, applied by
    -- H7 2026-12-09: the store's named mark)
    (⌜d.db = none ∨ ∃ D, d.db = some D ∧ bkImage.bkPreImage D⌝ ∨
        iprop(∃ i : Nat, Perennial.EtcdGrove.Robust.walNamedMark γnm i)))

/-- **`compK`'s `BtF`**: the first-start branch over the stores (see the file header), at the data side `S`. Inside the
`□ ∀`: the WAL store's area, extra body and names (`a X γw γk γhw γnm γtw`), code's phase `w`, the data store's names
(`dc cl g γt`), and (#92 7607355847) the caller's link and row `Lk`, `Ir`, which `bootstrap` passes through
(`bootContractL`'s shape: `Lk.B ∗ (∀ γB, Ir γB)` in the pre, `bootOkK … (Lk := Lk) (Ir := Ir)` in the post).
Changed by #92 7607355847: P3, the pre's payload update at `Create`'s rename is the accessor `btfCreUpd X` (a basic
update `X w0 ==∗ X (.made md [] 0)` is unprovable at the member's payload, D3); P2, the keep slot's quarter `walHdlQ
γhw` is the slot's accessor `btfSlotAcc a γhw` (D2: the quarter is the slot's, arm (iii)), which takes the created
WAL's keep and history back at `Create`'s end, so code keeps `walCreatedS`; the snapshot map, handed out by the data
store's `member/snap` mkdir (`BtFData.ok.hSS`), is in the post at the member's `γ.snapLoc id` (premise: it is `dc.γd`),
for `NewServer`'s `snapDir_init`. -/
def bootFirstS (S : BtFData GF) (T : BtFWal GF) (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (cs : List (List w8)) : IProp GF :=
  letI : MemStorReg GF := ⟨γ.reg⟩
  iprop(□ ∀ (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds γtw : GName) (w : WalAbs)
      (dc : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (fo : DataFO GF) (Lk : TLink GF)
      (Ir : backend.BNames → IProp GF),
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
      a.ext = (inferInstance : ExtSemantics Fs.fsExt) ∧
      -- (#92 7563550892, gap 7) the area's row for the data directory (`memberAreasFresh`/`compLeft_split`)
      (∃ jd, (cfg.DataDir', jd) ∈ a.R ∧ cfg.DataDir' ≠ a.r) ∧
      -- (#92 7607355847) the data store's snapshot map is the member's (`compDiskI`'s `C.γ.snapLoc id = some N.c.γd`)
      γ.snapLoc id = some dc.γd ∧
      -- (#92 P20, 7608759900, D20) the client's pre-birth class contains the pre-images (`id` at M5's
      -- `cl.C.preCreate := bkPreImage`)
      (∀ D, bkImage.bkPreImage D → cl.C.preCreate D) ∧
      -- (#92 P15 KBsync, E #92 7615595371) the client's resync law (at the lent first start, `DataClF.KBsync` at the
      -- generation's names, `atK`)
      (⊢ backend.kbSyncI cl.KBc cl.Out) ∧
      -- (#92 F14, E OK 7618348864) the client's step and fresh laws (at `atK`: `DataClF.KBstep`, `KBfresh`), for the
      -- open's inputs (`BtFData.ok.hFd`)
      (⊢ backend.kbStepI cl.KBc cl.IC) ∧ (⊢ □ (cl.KBown ∗ cl.Rk0 ==∗ cl.KBc ∅ ∅))⌝ -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        -- the WAL: the area's rows, code's witness, the store and the area's invariants, the payload's accessor at
        -- `Create`'s rename (#92 7607355847 P3; gap 4, #92 7563300177: from `.none` or an unnamed `.made md0 [] 0`);
        -- (#92 7607355847 P2) the run's keep slot's accessor at `Create`'s end (its quarter of the handle's one-shot
        -- out, the shot, keep and history in)
        compLeftAK a dc.dd ∗ walRWF γw γk γhw γhw2 w none ∗ btfSlotAcc a γhw ∗
        walStore walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗ walAreaInv a ∗
        btfCreUpd X ∗
        -- (#92 KBshoot, E #92 7609354561) the member's shot at `Create`'s end (`btfCreShoot`: the unsaved tie to
        -- its shot side, `DataClF.KBshoot`)
        btfCreShoot γhw ∗
        -- (#92 7563300177) the member's persistent fact (`memberInvX X cl dc g` once compK `.fresh` carries it)
        □ S.Pm X cl dc g γnm γhw γds ∗
        -- the data: code's side at `first` and the store's invariant
        -- (applied by H7, 2026-12-09) compK `.fresh`'s row: code's side at the crash's `d`, with its tie
        -- (#92 H7-gnm, applied by H7 2026-12-09) the tie's WAL disjunct: the WAL store's named mark
        (∃ d : DataAbs, ⌜d.pend = none⌝ ∗
          (⌜d.db = none ∨ ∃ D, d.db = some D ∧ bkImage.bkPreImage D⌝ ∨
            iprop(∃ i : Nat, Perennial.EtcdGrove.Robust.walNamedMark γnm i)) ∗
          dataCodeF dc cl g d) ∗ isDataStore dc cl g γt ∗
        -- (#92 P13, 7608547864, D13) the open's certificate law at the cluster `γ.cl`, as the restart contract takes
        -- it (`BootRestartComp`'s pre); was `BtFData.ok.hIc`, false at `cl.IC := False`
        (□ ∀ i0 : Fs.Ino, bootIcLawAt γ.cl (bootP (storage.openLimit cfg)) ((S.mf cfg dc cl g γt fo).at i0) Ir) ∗
        -- (#92 D28 (2), E #92 7610301042) the open's inputs: their saved predicates, allocated by the caller
        -- (#92 D32, E #92 7612207565) at the client's certificate and output (the open's laws are the client's)
        ⌜fo.IC = cl.IC ∧ fo.Out = cl.Out⌝ ∗ dataFOIn g fo ∗
        srvTermPos γ.cl ∗ (∃ H : http.HttpNet GF, bootNetOk H cfg U) ∗
        -- (#92 7607355847) the caller's link and row
        Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗
        -- (#92 P15 F-d, E #92 7615595371) the first open's three credits (compK `.fresh`'s)
        £ 3 ∗
        -- (#92 F14, E OK 7618348864) code's first payload's input (at the lent first start, the run's fresh
        -- authorities `γpf`/`γph` from compK `.fresh`, `DataClF.Pk` at the run's key)
        cl.Rk0 ∗
        threadTok }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ (i0 : Fs.Ino) (h : WalH GF), bootOkK cfg γ id cs N dir b (some i0) (Lk := Lk) (Ir := Ir) (hw := some h) (ka := true) ∗
            ⌜h.toWalA = a⌝ ∗ walCreatedS γw γhw h (walMetaEnc id (bootGo.cid U cfg.InitialClusterToken')) ∗
            -- (#92 P17 route (A), 7608668884: the snapshot map of 7607355847 is no longer handed out, it stays in the
            -- store's snapshot-directory invariant)
            (∃ d' : DataAbs, S.Qk cfg dc cl g γt d' i0) ∗ S.Fr cfg dc cl g γt) }})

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

theorem bootFirstG.touchD.frame (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (F0 F0' E : IProp GF)
    (h : bootFirstG.touchD.law cfg F0 F0') : bootFirstG.touchD.law cfg iprop(F0 ∗ E) iprop(F0' ∗ E) := by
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

/-- `touchM.law` with a frame split between its two outputs: `E1` beside the WAL side, `E2` beside the snapshot's
input (#92 7607355847: code's WAL witness lent to the snapshot step, `BtFData.ok.hSS`). -/
theorem bootFirstG.touchM.frame2 (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (F0 Fw Fsn E1 E2 : IProp GF)
    (h : bootFirstG.touchM.law cfg F0 Fw Fsn) :
    bootFirstG.touchM.law cfg iprop(F0 ∗ E1 ∗ E2) iprop(Fw ∗ E1) iprop(Fsn ∗ E2) := by
  intro lg
  iintro %Φ ⟨Hp, Hz, H0, H1, H2⟩ HΦ
  wp_apply (h lg) $$ [Hp Hz H0] as %err Hq
  · iframe Hp Hz H0
  iapply HΦ
  icases Hq with (⟨%Hne, Hf⟩ | ⟨%Heq, Hw, Hs⟩)
  · ileft; iframe Hf; ipureintro; exact Hne
  · iright; iframe Hw H1 Hs H2; ipureintro; exact Heq

theorem bootFirstG.unsaved.frame (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Ft Fu Fh Fe E1 E2 : IProp GF)
    (h : bootFirstG.unsaved.law cfg Ft Fu Fh Fe) :
    bootFirstG.unsaved.law cfg iprop(Ft ∗ E1 ∗ E2) iprop(Fu ∗ E1 ∗ E2) iprop(Fh ∗ E2) iprop(Fe ∗ E2) := by
  iintro %Φ ⟨Hp, Hz, Ht, H1, H2⟩ HΦ
  wp_apply h $$ [Hp Hz Ht] as %b %err Hq
  · iframe Hp Hz Ht
  iapply HΦ
  icases Hq with (⟨%Hb, Hu⟩ | ⟨%Hb, Hh⟩ | ⟨%Hb, He⟩)
  · ileft; iframe Hu H1 H2; ipureintro; exact Hb
  · iright; ileft; iframe Hh H2; ipureintro; exact Hb
  · iright; iright; iframe He H2; ipureintro; exact Hb

/-- `haveBackend.law` on a disjunction of inputs, from the law on each. -/
theorem bootFirstG.haveBackend.or (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (A B : IProp GF)
    (A1 B1 : Loc → IProp GF) (hA : bootFirstG.haveBackend.law cfg A A1) (hB : bootFirstG.haveBackend.law cfg B B1) :
    bootFirstG.haveBackend.law cfg iprop(A ∨ B) (fun bkl => iprop(A1 bkl ∨ B1 bkl)) := by
  iintro %Φ ⟨Hp, Hz, HAB⟩ HΦ
  icases HAB with (HA | HB)
  · wp_apply hA $$ [Hp Hz HA] as %bkl %err Hq
    · iframe Hp Hz HA
    iapply HΦ
    icases Hq with (%Hne | ⟨%Heq, H1⟩)
    · ileft; ipureintro; exact Hne
    · iright; isplitr
      · ipureintro; exact Heq
      ileft; iexact H1
  · wp_apply hB $$ [Hp Hz HB] as %bkl %err Hq
    · iframe Hp Hz HB
    iapply HΦ
    icases Hq with (%Hne | ⟨%Heq, H1⟩)
    · ileft; ipureintro; exact Hne
    · iright; isplitr
      · ipureintro; exact Heq
      iright; iexact H1

/-- `haveDirW.law` on a disjunction of inputs, from the law on each. -/
theorem bootFirstG.haveDirW.or (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (A1 B1 A2 B2 : Loc → IProp GF)
    (hA : bootFirstG.haveDirW.law cfg A1 A2) (hB : bootFirstG.haveDirW.law cfg B1 B2) :
    bootFirstG.haveDirW.law cfg (fun bkl => iprop(A1 bkl ∨ B1 bkl)) (fun bkl => iprop(A2 bkl ∨ B2 bkl)) := by
  intro bkl
  iintro %Φ ⟨Hp, HAB⟩ HΦ
  icases HAB with (HA | HB)
  · wp_apply (hA bkl) $$ [Hp HA] as %err ⟨Hf, H2⟩
    · iframe Hp HA
    iapply HΦ
    iframe Hf; ileft; iexact H2
  · wp_apply (hB bkl) $$ [Hp HB] as %err ⟨Hf, H2⟩
    · iframe Hp HB
    iapply HΦ
    iframe Hf; iright; iexact H2

/-- `haveTorn.law` on a disjunction of inputs, from the law on each. -/
theorem bootFirstG.haveTorn.or (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (A2 B2 : Loc → IProp GF)
    (hA : bootFirstG.haveTorn.law cfg A2) (hB : bootFirstG.haveTorn.law cfg B2) :
    bootFirstG.haveTorn.law cfg (fun bkl => iprop(A2 bkl ∨ B2 bkl)) := by
  intro bkl
  iintro %Φ ⟨Hp, Hz, HAB⟩ HΦ
  icases HAB with (HA | HB)
  · wp_apply (hA bkl) $$ [Hp Hz HA] as %bw %e Hf
    · iframe Hp Hz HA
    iexfalso; iexact Hf
  · wp_apply (hB bkl) $$ [Hp Hz HB] as %bw %e Hf
    · iframe Hp Hz HB
    iexfalso; iexact Hf

/-- **`BtF` holds** (`bootstrap.wp_firstG` at the stores): from the callees, the data side's laws `hS`, `hRm`, `hDU`
and the WAL store's `hEx`, `hUn`, `hTorn`, `hHErr`, `hDis` (named hypotheses). -/
theorem bootFirstS_holds (S : BtFData GF) (T : BtFWal GF)
    (hC : ∀ [MemStorReg GF], bootFirstG.callees (GF := GF) (hG := hG))
    (hS : BtFData.ok (GF := GF) S) (hRm : dataRemoveF.law (GF := GF) S T) (hDU : dataDiscardUpdF.law (GF := GF) S)
    (hEx : walExistF.law (GF := GF) T) (hUn : walUnsavedF.law (GF := GF) T)
    (hTorn : walTornF.law (GF := GF) S T) (hHErr : walHaveErrF.law (GF := GF) S T)
    (hDis : walDiscardF.law (GF := GF) T)
    -- no file-system error (`etcdFsNoErr`; `hcS ▸ cx.ne`, CompCrash:290)
    (hnf : backend.FsNoErrAll) :
    bootFirstK.law (GF := GF) (hG := hG) (fun R cfg U γ id N dir cs => bootFirstS S T R cfg U γ id N dir cs) := by
  intro R cfg U γ id N dir cs
  letI : MemStorReg GF := ⟨γ.reg⟩
  haveI := hS.hPm
  unfold bootFirstS
  iintro #Hpkg
  iintro !> %a %X %γw %γk %γhw %γhw2 %γnm %γds %γtw %w %dc %cl %g %γt %fo %Lk %Ir %Hp
  obtain ⟨Hcok, Hfresh, Hwb, Hdb, Hidr, Hune, HU, Hfips, HiOk, Hvs, Hlog, Hmem, Htb, Hrb, hid, hcs, hdir, Hadir, Hwd,
    hdd, hXt, hext, hRr, hsl, hpc, hsync, hstep, hfr⟩ := Hp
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
  iintro %Φ !> ⟨Hzap, Hfg, Hvoff, Hro, Hreg, Hl, Hw, Hhq, #Hs, #Hai, #Hu, #Hsh, #Hpm, Hdc, Hds, #Hic, %hfo, #Hfo, #Htp, Hnet, HLB, HIr, Hlc3, Hrk, Htok⟩
    HΦ
  icases Hdc with ⟨%d, %hpend, #Htie, Hdc⟩
  -- (#92 7607355847) code's WAL witness, with the member's fact and the store, lent to the snapshot step (`hSS`)
  have hTD := bootFirstG.touchD.frame cfg _ _ iprop(btfKit S a X γw γk γhw γhw2 γnm γds γtw dc cl g d ∗
      (S.Pm X cl dc g γnm γhw γds ∗
        walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w))
          (token γtw) ∗
        walRWF γw γk γhw γhw2 w none))
    (hS.hTD cfg dc cl g γt a d hdd)
  have hTM := bootFirstG.touchM.frame2 cfg _ _ _ (btfKit S a X γw γk γhw γhw2 γnm γds γtw dc cl g d)
    iprop(S.Pm X cl dc g γnm γhw γds ∗
        walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w))
          (token γtw) ∗
        walRWF γw γk γhw γhw2 w none)
    (hS.hTM cfg dc cl g γt a d hdd)
  have hSS := hS.hSS cfg dc cl g γt a X γw γk γhw γhw2 γnm γds γtw w d hdd
  have hTo := hTorn cfg a X γw γk γhw γhw2 γnm γds γtw dc cl g γt d Hadir Hwd hdd hnf
  have hEr := hHErr cfg a X γw γk γhw γhw2 γnm γds γtw dc cl g γt d Hadir Hwd hdd hnf
  have hHB := bootFirstG.haveBackend.or cfg _ _ _ _ hTo.1 hEr.1
  have hDW := bootFirstG.haveDirW.or cfg _ _ _ _ hTo.2.1 hEr.2.1
  have hHT := bootFirstG.haveTorn.or cfg _ _ hTo.2.2 hEr.2.2
  have hUn' := bootFirstG.unsaved.frame cfg _ _ _ _ (btfKit S a X γw γk γhw γhw2 γnm γds γtw dc cl g d)
    (S.Fx0 cfg dc cl g γt d) (hUn cfg a X γw γk γhw γhw2 γnm γds γtw Hadir Hwd)
  -- `removeBackendDurably`, joint with the WAL side; then the payload's update for `Discard` (gap 6)
  have hRm' : bootFirstG.rmBackend.law cfg
      iprop(T.Wu cfg a X γw γk γhw γhw2 γnm γds γtw ∗ btfKit S a X γw γk γhw γhw2 γnm γds γtw dc cl g d ∗ S.Fx0 cfg dc cl g γt d)
      iprop((T.Wu cfg a X γw γk γhw γhw2 γnm γds γtw ∗ btfKit S a X γw γk γhw γhw2 γnm γds γtw dc cl g d ∗ walRmShot γds) ∗
        ∃ d' : DataAbs, ⌜d'.db = none⌝ ∗ S.Fx cfg dc cl g γt d') := by
    unfold btfKit
    iintro %Φ ⟨Hp, Hz, Hwu, ⟨#Hu, #Hsh, Hhq, #Hs, #Hai, #Hpm, #Htie⟩, Hx0⟩ HΦ
    iapply wp_fupd
    wp_apply (hRm cfg a X γw γk γhw γhw2 γnm γds γtw dc cl g γt d Hadir Hwd hdd) $$ [Hp Hz Hwu Hx0] as %err Hq
    · iframe Hp Hz Hs Hpm Hwu Hx0
    icases Hq with (⟨%Hne, Hf⟩ | ⟨%Heq, Hwu, #Hshot, %d', %hd', Hx⟩)
    · imodintro; iapply HΦ; ileft; iframe Hf; ipureintro; exact Hne
    · imodintro; iapply HΦ; iright
      isplitr
      · ipureintro; exact Heq
      isplitl [Hwu Hhq]
      · iframe Hwu Hu Hsh Hhq Hs Hai Hpm Htie Hshot
      · iexists d'; iframe Hx; ipureintro; exact hd'
  -- `wal.Exist` at the store: `false` pins the checked phase (`createUs`), `true` keeps the kit; code's witness comes
  -- back from the snapshot step beside `Fx0`
  have hEx' : bootFirstG.walExist.law (κ := DataAbs) cfg
      iprop(compLeftAK a dc.dd ∗ btfKit S a X γw γk γhw γhw2 γnm γds γtw dc cl g d)
      iprop(S.Fx0 cfg dc cl g γt d ∗ walRWF γw γk γhw γhw2 w none) (S.Fx cfg dc cl g γt)
      iprop(T.Wt cfg a X γw γk γhw γhw2 γnm γds γtw ∗ btfKit S a X γw γk γhw γhw2 γnm γds γtw dc cl g d ∗ S.Fx0 cfg dc cl g γt d) a
      (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken')
      (fun i' => walRWF γw γk γhw γhw2 (.made (walMetaEnc (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken')) [] 0)
        (some (i', false, (bootGo.id cfg U, bootGo.cid U cfg.InitialClusterToken'))))
      (fun h => walCreatedS γw γhw h (walMetaEnc (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken'))) := by
    unfold btfKit
    iintro %Φ ⟨#Hwp, ⟨Hl, #Hu, #Hsh, Hhq, #Hs, #Hai, #Hpm, #Htie⟩, Hx0, Hw⟩ HΦ
    iapply wp_ncfupd_post _ _ rfl
    wp_apply (hEx cfg a X γw γk γhw γhw2 γnm γds γtw w Hadir Hwd hRr hfe) $$ [Hl Hw] as %b Hq
    · rw [hdd]; iframe Hl Hw Hs Hai
    icases Hq with (⟨%Hb, Hpk, %w', %i, %ic, %hw', %h0c, Hc⟩ | ⟨%Hb, Ht⟩)
    · iapply ncfupd_bind
      isplitl [Hpk Hc Hx0]
      · iapply (hS.hNoWal cfg dc cl g γt a X γw γk γhw γhw2 γnm γds γtw d w' i ic hdd Hadir hw' h0c)
        iframe Hs Hpm Htie Hpk Hc Hx0
      iintro ⟨Hpk, Hc, Hx⟩
      iapply ncfupd_ret
      iapply HΦ
      ileft
      iframe Hpk
      isplitr
      · ipureintro; exact Hb
      isplitl [Hc Hhq]
      · iapply walCreateUsFA a X γw γk γhw γhw2 γnm γds γtw w' hw' i ic (bootGo.id cfg U)
          (bootGo.cid U cfg.InitialClusterToken')
        iframe Hs Hai Hc Hu Hhq Hsh
      · iexists d; iexact Hx
    · iapply ncfupd_ret
      iapply HΦ
      iright
      iframe Ht Hu Hsh Hhq Hs Hai Hpm Htie Hx0
      ipureintro; exact Hb
  have hDis' : bootFirstG.discard.law (κ := DataAbs) cfg
      iprop((T.Wu cfg a X γw γk γhw γhw2 γnm γds γtw ∗ btfKit S a X γw γk γhw γhw2 γnm γds γtw dc cl g d ∗ walRmShot γds) ∗
        ∃ d' : DataAbs, ⌜d'.db = none⌝ ∗ S.Fx cfg dc cl g γt d')
      (S.Fx cfg dc cl g γt) a (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken')
      (fun i' => walRWF γw γk γhw γhw2 (.made (walMetaEnc (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken')) [] 0)
        (some (i', false, (bootGo.id cfg U, bootGo.cid U cfg.InitialClusterToken'))))
      (fun h => walCreatedS γw γhw h (walMetaEnc (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken'))) := by
    unfold btfKit
    iintro %Φ ⟨#Hwp, Hz, ⟨Hwu, ⟨#Hu, #Hsh, Hhq, #Hs, #Hai, #Hpm, #Htie⟩, #Hshot⟩, %d', %hd', Hx⟩ HΦ
    ihave Hup := hDU cfg X dc cl g γt γnm γhw γds d' hdd hd' $$ Hpm
    wp_apply (hDis cfg a X γw γk γhw γhw2 γnm γds γtw (S.Fx cfg dc cl g γt d') Hadir Hwd hRr) $$ [Hz Hwu Hx Hup] as %err Hq
    · iframe Hz Hwu Hx Hup Hshot
    iapply HΦ
    icases Hq with (⟨%Hne, Hf⟩ | ⟨%Heq, Hx, Hpk, %i, %ic, Hc⟩)
    · ileft; iframe Hf; ipureintro; exact Hne
    · iright
      iframe Hpk
      isplitr
      · ipureintro; exact Heq
      isplitl [Hc Hhq]
      · iapply walCreateUsFA a X γw γk γhw γhw2 γnm γds γtw .none (Or.inl rfl) i ic (bootGo.id cfg U)
          (bootGo.cid U cfg.InitialClusterToken')
        iframe Hs Hai Hc Hu Hhq Hsh
      · iexists d'; iexact Hx
  have hcore := bootstrap.wp_firstG (κ := DataAbs) hC cfg U γ N Lk Ir
    _ _ _ _ _ _ _ _ _ _ _ _ _ hTD hTM hSS a _ _ hEx' _ hUn' hHB hDW hHT hRm' hDis'
    (S.mf cfg dc cl g γt fo) (S.D0 cfg dc cl g γt) (S.Qc0 cfg dc cl g γt) (S.Qo0 cfg dc cl g γt)
    (S.Qo0 cfg dc cl g γt) (S.xb cfg dc cl g γt)
    (S.Qk cfg dc cl g γt) (fun d' => hS.hBEx cfg dc cl g γt d' hdd) (fun d' => hS.hPre cfg dc cl g γt d' hdd)
    (hS.hmd cfg dc cl g γt fo)
    hnf Hidr Hune HU Hfips HiOk Hvs Hlog Hmem Hwd
  iapply wp_fupd
  have hfit : Fs.DirFits dc.dd := by rw [hdd]; exact Hfresh.2.2.2
  imod (hS.hFd cfg dc cl g γt a γnm γds d hdd hpend hfit hstep hfr) $$ Htie Hds Hdc Hrk with Hd
  ihave #Hpl0 := hS.hPath cfg dc cl g γt fo hdd
  -- (#92 item 8) no synced frame here yet: the trivial sync law, the path law at `bootQoS _ Qo Qo = Qo`
  ihave #Hpl : iprop(∀ (d' : DataAbs) (be : Bool) (i0 : Fs.Ino),
      bootPathLaw cfg (bootQoS be (S.Qo0 cfg dc cl g γt d') (S.Qo0 cfg dc cl g γt d')) i0 (S.mf cfg dc cl g γt fo)
        (S.Qk cfg dc cl g γt d' i0)) $$ []
  · iintro %d' %be %i0
    rw [bootQoS_self]
    iapply Hpl0
  ihave Hsl : iprop(∀ d' : DataAbs, bootSyncLaw (S.mf cfg dc cl g γt fo) (S.Qo0 cfg dc cl g γt d')
      (S.Qo0 cfg dc cl g γt d')) $$ []
  · iintro %d'
    iapply bootSyncLaw_self
  ihave Hop := hS.hOpen cfg dc cl g γt fo hdd hnf hpc hsync hfo.1 hfo.2 $$ Hlc3 Hfo
  ihave HK : btfKit S a X γw γk γhw γhw2 γnm γds γtw dc cl g d $$ [Hhq]
  · unfold btfKit
    iframe Hu Hsh Hhq Hs Hai Hpm Htie
  wp_apply hcore $$ [Hzap Hfg Hvoff Hro Hreg Hl Hw HK Hd Hop Hsl Hnet HLB HIr] as %b %err Hb
  · iframe Hzap Hfg Hvoff Hro Hreg Hop Hic Hsl Hpl Htp Hnet HLB HIr; try iframe Hpkg
    isplitr
    · ipureintro; exact ⟨Hcok, Hfresh, Hwb, Hdb⟩
    iframe Hl Hd Hw HK Hpm Hs
  try imodintro
  iapply HΦ
  iframe Htok
  icases Hb with (%Hne | ⟨%Heq, %i0, %h, Hok, %ha, Hc, Hk, Hr⟩)
  · ileft; ipureintro; exact Hne
  · iright
    isplitr
    · ipureintro; exact Heq
    iexists i0, h
    isplitl [Hok]
    · iexact Hok
    isplitr
    · ipureintro; exact ha
    isplitl [Hc]
    · iexact Hc
    isplitl [Hk]
    · iexact Hk
    iexact Hr

end proof

end Robust
end etcd_dist
end EtcdGrove
end Perennial
