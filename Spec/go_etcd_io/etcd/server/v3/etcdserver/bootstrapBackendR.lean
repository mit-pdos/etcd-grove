/-
`bootstrapBackend(cfg, haveWAL)` (`bootstrap.go:255-305` at the etcd fork's pin), the canonical spec: both
arms (bootstrap restart S4-A, claim #34, 2026-12-02). `bootstrapBackend.specR` is the restart arm (`haveWAL`),
`bootstrapBackend.specCanon` both, of which `bootstrapBackend.spec` (the first start,
`Spec/.../etcdserver/bootstrapBackend.lean`) is the instance at `haveWAL = false` (`spec_fresh`).
Its vocabulary: `Proof/.../etcdserver/BootParts.lean`, `BootBackendR.lean`. Lean-first.

The Go:

    beExist := fileutil.Exist(cfg.BackendPath())
    ci := cindex.NewConsistentIndex(nil)
    beHooks := serverstorage.NewBackendHooks(cfg.Logger, ci)
    be := serverstorage.OpenBackend(cfg, beHooks)
    defer func() { if err != nil && be != nil { be.Close() } }()
    ci.SetBackend(be)
    schema.CreateMetaBucket(be.BatchTx())
    if cfg.BootstrapDefragThresholdMegabytes != 0 { ... }
    cfg.Logger.Info("restore consistentIndex", zap.Uint64("index", ci.ConsistentIndex()))
    var snapshot *raftpb.Snapshot
    if haveWAL {
        snapshot, be, err = recoverSnapshot(cfg, be, beExist, beHooks, ci)
        if err != nil { return nil, err }
    }
    if beExist {
        s1, s2 := be.Size(), be.SizeInUse()
        cfg.Logger.Info("recovered v3 backend", ...)
        if err = schema.Validate(cfg.Logger, be.ReadTx()); err != nil {
            cfg.Logger.Error("Failed to validate schema", zap.Error(err))
            return nil, err
        }
    }
    return &bootstrappedBackend{beHooks, be, ci, beExist, snapshot}, nil
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.recoverSnapshot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBackendR

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`bootstrapBackend(cfg, true)` at a restart**: for `bootstrap`'s configurations (as the first start's,
`bootstrapBackend.spec`), the backend's name holding the data `D` whose meta keys are `m0` (a file, or none
and `D = ∅`), its stored pair committed or its index `0` (the restart contract's `srvCIPair` row), the WAL's
files of the restart (`walFilesR`, `recoverSnapshot`'s) with their area's share, and, when the files' base
index is above the backend's, the snapshot's database `<base>.snap.db` (held, `snapHeld`, the taker's `R'`)
over the data `Ds` whose meta keys are `ms`, at the base index, with its stored pair committed. The premises
are `recoverSnapshot`'s (the WAL area's and `storage.snapOpensOk`, named there).

The post: an error (`recoverSnapshot`'s, `ValidSnapshotEntries`', or `schema.Validate`'s; the deferred
`be.Close()` has closed the backend), or the record `bk` with the snapshot at the files' base pair and the
restart's backend rows (`bootBackendRowsR`), the constructor's post over the data `Dn` the backend holds
(`bootBackendNew`), one write-back token, the WAL's files back, `bk.beExist'` (`false` only on `D = ∅`), and
either the **skip** (the base index at most `m0.1`: the backend the opened one, `Dn = D`, the snapshot's
database still held) or the **recovery** (the base index above it: the backend the snapshot's database
renamed onto the backend's path, `Dn = Ds`, with `R'`).

Why it is true of Go: `bootstrapBackend.spec`'s, up to the load at "restore consistentIndex", which reads the
opened backend's index `m0.1` at raft term `0` (the supply: the stored pair and the boot index `boot_mint`
gives after the boot swap); then `recoverSnapshot.spec`, with the open token and the snapshot's database held
beside its recovery wand (`Rh`); the boot ends; then, when `beExist`, `Size`, `SizeInUse` and the log line (no
effect), and `schema.Validate` (PROPOSED, over a reader slot); on an error the deferred `Close` takes the open
token back whole. -/
abbrev bootstrapBackend.specR : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] [go.BasicIntoValInj]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster)
    (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp)
    (D : backend.Data) (m0 : MetaCI) (Ds : backend.Data) (ms : MetaCI) (R' : IProp GF),
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  a.dir = cfg.DedicatedWALDir' → a.dir ≠ [] →
  WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
  storage.snapOpensOk →
  metaIs D m0 → ms.1 = σ.base.index' →
  (uint.Z m0.1 < uint.Z σ.base.index' → metaIs Ds ms) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff⌝ ∗ srvTermPos cl ∗
      backend.fileHolds (config.backendPathOf cfg.DataDir') D ∗
      (⌜m0.1 = W64 0⌝ ∨ □ srvCIPair cl m0.1 m0.2) ∗
      walFilesR a id cid σ Hs ∗ walAreaHeld a qp ∗
      (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
        snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') Ds R') ∗
      □ (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗ ⌜ms.1 = W64 0⌝ ∨ □ srvCIPair cl ms.1 ms.2) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      ⌜err ≠ GoInterface.nil⌝ ∨
      (⌜err = GoInterface.nil⌝ ∗ walAreaHeld a qp ∗ walFilesR a id cid σ Hs ∗
        ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data),
          bkl ↦ bk ∗ ⌜(bk.beExist' = false → D = ∅) ∧ bootBackendDataR γA Dn⌝ ∗
          (∃ co : Option CSC, ownSnapCC bk.snapshot' (DFrac.own 1)
            ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩) ∗
          bootBackendRowsR cfg bk γA cil d cl ∗ bootBackendNew cl N γA d Dn ∗ backend.wbTok d.γB ∗
          ((⌜uint.Z σ.base.index' ≤ uint.Z m0.1 ∧ Dn = D ∧ γA.m0 = m0⌝ ∗
              (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
                snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') Ds R')) ∨
           (⌜uint.Z m0.1 < uint.Z σ.base.index' ∧ Dn = Ds ∧ γA.m0 = ms⌝ ∗ R' ∗
              renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index')
                (config.backendPathOf cfg.DataDir')))) }}

/-- **`bootstrapBackend`'s canonical spec**: the first start (`bootstrapBackend.spec`, `haveWAL = false`) and
the restart (`bootstrapBackend.specR`, `haveWAL = true`). -/
abbrev bootstrapBackend.specCanon : Prop :=
  bootstrapBackend.spec (GF := GF) (hG := hG) ∧ bootstrapBackend.specR (GF := GF) (hG := hG)

end spec

end EtcdGrove
end Perennial
