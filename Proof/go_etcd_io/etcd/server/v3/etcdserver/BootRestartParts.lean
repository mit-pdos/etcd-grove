/-
**`bootstrap`'s restart in parts: the states `bootstrapClusterWithWAL` and `bootstrapRaftFromWAL`
leave** (bootstrap restart S3, 2026-11-30; GitHub #34's restart plan, leaf S3). Lean-first. A defs
module: the vocabulary of those two functions' specs (`Spec/.../etcdserver/bootstrapClusterWithWAL.lean`,
`bootstrapRaftFromWAL.lean`), for the restart arms of `Finalize` and `bootstrapRaft` (S4) and
`bootstrap`'s `haveWAL` branch (S5), which assemble `bootOkR` (`InvRestart.lean`) from them.

- `bootFs.memberProbe d`: the member directory `d`'s name `.touch`, free, which `bootstrapClusterWithWAL`'s
  `IsDirWriteable(cfg.MemberDir())` probes; given back on success. The restart contract's precondition
  does not hold it yet (`srvFilesCH` covers the WAL and backend files only): S5 must add it;
- `clusterBuiltR c cfg id cid`: the cluster as `bootstrapClusterWithWAL` leaves it, owned field by
  field (as `BootParts.lean`'s `clusterBuilt` at a first start): no members yet (`Finalize`'s
  `cl.Recover` reads them from the backend), the local id and the cluster id the WAL's metadata's;
- `bootRaftBuiltR cfg id σ cs bv`: the raft record as `bootstrapRaftFromWAL` makes it, `bootOkR`'s
  `Hraft` (its configuration's part), `Hc`, `Hlok`, `Hmlock`, `Hγsz`, `Hrest` (at the conf state `cs`)
  and `Hpeers`. Not the registration (`Hreg`, `Hrauth`, `HMn`): `bootOkR` registers the storage in a
  registry `M` the caller gives, with `M !! bv.storage' = none`, which nothing here can show of a fresh
  location for an arbitrary `M`; S5 registers it (see `notes/STATUS.md`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseRestartStor
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The member directory `d`'s probe name `.touch`, free** (at the program's file-extension instances,
`backend.onFs`, as `bootFs.dirFresh`): the directory `d` (shorter than `2^60` bytes), a spine to it and its
call permission at some fractions, and the claim on its name `.touch` whole, naming nothing. What
`IsDirWriteable(d)` takes (`IsDirWriteable.spec`) and, on success, gives back. (Not covered: a leftover
probe file, which a crash between `IsDirWriteable`'s `WriteFile` and `Remove` leaves; `IsDirWriteable.spec`
covers it since hNS H7 N2-os item 5 (`specFile` folded in), so a later widening can take `.touch` absent or a
file, as `TouchDirAll.spec` (`.dir`) does.) -/
def bootFs.memberProbe (d : GoString) : IProp GF :=
  backend.onFs iprop(∃ (R : Fs.Roots) (J : Fs.Ino) (dq : DFrac) (hJ : Fs.NamesH) (qc : Qp),
    ⌜d.length < 2 ^ 60 ∧ hJ.cur !! go!".touch" = none⌝ ∗ Fs.osInv ∗ Fs.osSharedInv R ∗
    Fs.osPathS R d dq J ∗ Fs.osCallPerm (Fs.callKey R d) qc ∗
    Fs.osNames J (.only [go!".touch"]) (DFrac.own 1) hJ)

/-- **The cluster `c` as `bootstrapClusterWithWAL` leaves it** (`bootstrap.go`), owned field by field
(not yet shared: no lock invariant). Go: `NewCluster(cfg.Logger, WithMaxLearners(cfg.MaxLearners))`
(`cluster.go:105-119`: the logger, empty `members` and `removed` maps, `downgradeInfo`
`&DowngradeInfo{Enabled: false}`, `maxLearners`; `be` nil, the mutex unlocked, `version` nil,
`versionChanged` nil), `Members()` and `ValidateMaxLearnerConfig` only read it, then `SetID(id, cid)`
(`cluster.go:238-242`) writes the local id `id` and the cluster id `cid` (the WAL metadata's). (2026-12-11, ledger: recF) `c` not nil,
from the constructor's `⌜c ≠ null⌝` post: what `Recover`'s owned case takes (the model's `&c.Mutex` does not
fault on a nil `c`, `notes/perennial-changes.md`). -/
def clusterBuiltR (c : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64) :
    IProp GF :=
  iprop(∃ (ms : GMap w64 Loc) (lgc rp dp : Loc), ⌜c ≠ null⌝ ∗
    membership.rcLgAddr c ↦ lgc ∗ zapLoggerOk lgc ∗
    membership.rcLocalIDAddr c ↦ id ∗
    membership.rcCidAddr c ↦ cid ∗
    membership.rcBeAddr c ↦ (GoInterface.nil : GoInterface) ∗
    membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster go!"version" c ↦
      (null : Loc) ∗
    membership.memAt c 1 ms (∅ : GMap w64 apply.MemberM) ∗
    membership.rcRemovedAddr c ↦ rp ∗ rp ↦$ (∅ : GMap w64 Bool) ∗
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster go!"downgradeInfo" c ↦
      dp ∗
    dp ↦ (go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo.mk [] false) ∗
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster go!"maxLearners" c ↦
      cfg.MaxLearners' ∗
    membership.rcVersionChangedAddr c ↦ (null : Loc))

/-- **The raft record `bv` as `bootstrapRaftFromWAL` makes it** (`bootstrap.go`, `raftConfig`): no peers
(`RestartNode`'s branch, `rnRestartCfg`), the heartbeat `TickMs` milliseconds, the configuration's
logger, the configuration `raftConfig(cfg, id, s)` (`raftCfgOf`; its id the WAL metadata's `id`), and the
storage `s` that `bwal.MemoryStorage()` rebuilt from the WAL's records `σ` at the conf state `cs`
(`memStorRestarted`), sized, with its lock. `bootOkR`'s rows `Hraft` (the configuration's part), `Hc`,
`Hlok`, `Hmlock`, `Hγsz`, `Hrest`, `Hpeers`; not its registration (see the file header). -/
def bootRaftBuiltR (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (σ : StorContents)
    (cs : ConfStateM) (bv : bootstrappedRaft) : IProp GF :=
  iprop(∃ (cv : Config) (lok : GoInterfaceOk) (γs : MemStorNames),
    "%Hraft" ∷ ⌜rnRestartCfg bv cv lok [] ∧ bv.heartbeat' = cfg.TickMs' * W64 1000000 ∧
      bv.lg' = cfg.Logger' ∧ cv.ID' = id⌝ ∗
    "Hc" ∷ bv.config' ↦ cv ∗ "#Hlok" ∷ isLogger lok ∗
    -- (#94 pin32 G1, 2026-12-17) the logger's type: `NewRaftLoggerZap`'s `*zapRaftLogger` (`bootstrap.go:590`
    -- `Logger: NewRaftLoggerZap(cfg.Logger.Named("raft"))`, `zap_raft.go:39-42` its only return), so the pin gate
    -- keys `isLogger`'s calls to that type's methods
    "%Hlty" ∷ ⌜lok.ty = go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.zapRaftLogger.ty⌝ ∗
    "#Hmlock" ∷ memStorLock bv.storage' γs ∗ "%Hγsz" ∷ ⌜γs.sz = true⌝ ∗
    "Hrest" ∷ memStorRestarted bv.storage' γs σ cs ∗
    "Hpeers" ∷ bv.peers' ↦* ([] : List Peer))

/-- (AR-10 graceful, 2026-12-03) **The rebuilt storage is not one the registry `M` had** (`bootOkR`'s
`M !! bv.storage' = none`): its `memStorMeta` (inside `memStorRestarted`) owns its own cell, which no registered
storage's cell (`memStorCells M`) can be (`memStorMeta_fresh`). Both given back. -/
theorem bootRaftBuiltR_fresh (M : GMap Loc MemStorNamesRec) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (id : w64) (σ : StorContents) (cs : ConfStateM) (bv : bootstrappedRaft) :
    memStorCells (GF := GF) M ⊢ bootRaftBuiltR cfg id σ cs bv -∗
      ⌜M.lookup bv.storage' = none⌝ ∗ memStorCells M ∗ bootRaftBuiltR cfg id σ cs bv := by
  iintro HM Hb
  iunfold bootRaftBuiltR at Hb
  icases Hb with ⟨%cv, %lok, %γs, Hb⟩
  iNamed Hb
  iunfold memStorRestarted at Hrest
  icases Hrest with ⟨Hf, Hm, Hrest⟩
  icases memStorMeta_fresh M _ _ _ $$ HM Hm with ⟨%h, HM, Hm⟩
  iframe HM
  isplitr
  · ipureintro; exact h
  ihave Hrest : memStorRestarted (GF := GF) bv.storage' γs σ cs $$ [Hf Hm Hrest]
  · iunfold memStorRestarted; iframe Hf Hm Hrest
  iunfold bootRaftBuiltR
  iexists cv, lok, γs
  iframe Hc Hlok Hmlock Hpeers Hrest
  ipureintro; exact ⟨Hraft, Hlty, Hγsz⟩

end defs

end EtcdGrove
end Perennial
