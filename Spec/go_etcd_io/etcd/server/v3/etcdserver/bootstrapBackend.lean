/-
`bootstrapBackend(cfg, haveWAL)` (`bootstrap.go:259-309` at the etcd pin `edc800c6f`). Lean-first; claim #34,
stage 3 (2026-11-23), `notes/bootstrap-proof-plan.md` §7.3; (bootstrap restart S4-A, 2026-12-02) one spec for
both of Go's cases, split on `haveWAL` (as `bootstrapCluster.spec` on `w`): the first start and the restart
(`notes/bootstrap-restart-s4a.md`, "The canonical `bootstrapBackend`"). `bootstrapBackend.spec_fresh` is the
first start's case, in the shape `bootstrap`'s first start uses. Its vocabulary:
`Proof/.../etcdserver/BootParts.lean`, `BootBackendR.lean`.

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

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBackendR
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.recoverSnapshot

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

/-- **What a restart gives `bootstrapBackend`** (`haveWAL`; bootstrap restart S4-A, 2026-12-02): the WAL area
`a` and the restart's files (`walFilesR a id cid σ Hs`, the area's share `qp`), the data `D` the backend's name
holds with its meta keys `m0`, and the snapshot database's data `Ds` with its meta keys `ms` and its taker's
resource `R'` (`snapHeld`). -/
structure BootRestartArgs (GF : BundledGFunctors) [GooseExts] [GooseSemantics] [GooseInterp]
    [go_gctx : GoGlobalContext] [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] where
  a : WalA GF
  id : w64
  cid : w64
  σ : StorContents
  Hs : WalHist
  qp : Qp
  D : backend.Data
  m0 : MetaCI
  Ds : backend.Data
  ms : MetaCI
  R' : IProp GF

/-- **`bootstrapBackend(cfg, haveWAL)`**, one spec for Go's two cases, split on `haveWAL` (with the restart's
arguments `rp`: `none` at a first start, `some` at a restart; a mismatch has the precondition `False`).

**The first start** (`haveWAL = false`): **`bootstrapBackend(cfg, false)` at a first start**: for the configurations `bootstrap`'s contract
covers (`bootCfgOk`, a budget `N + 7 + bootWB ≤ wbInit`, bbolt opening the file, `dbOpensOk`), with a
zap logger, a feature gate `nil` or answering `NonBlockingDefrag`, `ETCD_VERIFY` off, and the backend
file's name free (`bootstrapSnapshot`'s post): no error, and the record `bk` with `bootOk`'s backend
rows (`bootBackendRows`: `Hci … Hbfile` but `Hnew`), the constructor's post `Hnew` over the data `D`
it leaves (`bootBackendNew`), `D`'s facts (`bootBackendData`: `Hm0`, `HD`, the rest buckets empty,
`HmEmpty`), no snapshot, and one write-back token (`Finalize`'s session's). `γA`, `cil`, `d`, `D` are
existential. Not `HDr`'s membership buckets: `Finalize`'s `SetBackend` creates them
(`bootstrappedCluster.Finalize.spec`).

Why it is true of Go: `fileutil.Exist(cfg.BackendPath())` is `false` on the free name (`:260`), so
`beExist` is false and the `Validate` branch (`:287-300`) is not taken; `NewConsistentIndex(nil)`,
`NewBackendHooks(cfg.Logger, ci)` (`:261-262`); `OpenBackend(cfg, beHooks)` (`:263`) opens a fresh
file (the empty data) with the hooks (`HhkAt`), at the configuration's batch limit (`Hbe`), the file
the configuration's backend path (`Hpath`, `Hbfile`); the apply protocol's names are a ghost allocation
(`consInv_alloc`) made before it, as `openPre`'s batch-lock resource needs; `ci.SetBackend(be)`
(`Hown`) and `CreateMetaBucket(be.BatchTx())` (`:269-270`: one session, `Meta` created empty, one
write-back token of the budget); no defragmentation (`BootstrapDefragThresholdMegabytes = 0`,
`bootCfgOk`); `haveWAL` false: no `recoverSnapshot`, `snapshot` nil (`:280-286`); `err` is never set,
so the deferred `Close` does not run. Of the budget, the session spent one, `Finalize` takes one and
`bootLeft N` keeps `N + 7` (`bootWB` is four).

Its callees' premises: the thread and receipt bounds (`ThreadBoundLe GF (2 ^ 29)`,
`ReceiptBoundLe GF (2 ^ 60)`) are `storage.OpenBackend.spec`'s, which is stated under them; NewServer's
context derives them (`NewServer.lean`'s `threadBound GF ≤ 2 ^ 28` and its receipt bound). The data
directory's length bound is `cfg.BackendPath()`'s spec's (`bootstrap` derives it from `bootCfgFresh`'s
`Fs.DirFits cfg.DataDir'`).

**The restart** (`haveWAL = true`, bootstrap restart S4-A, 2026-12-02): for the same configurations, the
backend's name holding the data `D` whose meta keys are `m0` (a file, or none and `D = ∅`), its stored pair
committed or its index `0` (the restart contract's `srvCIPair` row), the WAL's files of the restart (`walFilesR`,
`recoverSnapshot`'s) with their area's share, and, when the files' base index is above the backend's, the
snapshot's database `<base>.snap.db` (held, `snapHeld`, the taker's `R'`) over the data `Ds` whose meta keys are
`ms`, at the base index, with its stored pair committed; premises `recoverSnapshot`'s (the WAL area's and
`storage.snapOpensOk`, named there, only for the recovery, `m0.1` below the base index: bootstrap restart S5,
2026-12-03). The post: an error (`recoverSnapshot`'s, `ValidSnapshotEntries`', or
`schema.Validate`'s; the deferred `be.Close()` has closed the backend), or the record `bk` with the snapshot at
the files' base pair and the restart's backend rows (`bootBackendRowsR`), the constructor's post over the data
`Dn` the backend holds (`bootBackendNew`), one write-back token, the WAL's files back, `bk.beExist'` (`false`
only on `D = ∅`), and either the **skip** (the base index at most `m0.1`: the backend the opened one, `Dn = D`,
the snapshot's database still held) or the **recovery** (the base index above it: the backend the snapshot's
database renamed onto the backend's path, `Dn = Ds`, with `R'`). Why it is true of Go: as the first start's up
to the load at "restore consistentIndex", which reads the opened backend's index `m0.1` at raft term `0` (the
supply: the stored pair and the boot index `boot_mint` gives after the boot swap); then `recoverSnapshot.spec`,
with the open token and the snapshot's database held beside its recovery wand (`Rh`); the boot ends; then, when
`beExist`, `Size`, `SizeInUse` and the log line (no effect), and `schema.Validate` (PROPOSED, over a reader
slot); on an error the deferred `Close` takes the open token back whole. -/
abbrev bootstrapBackend.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (haveWAL : Bool)
    (rp : Option (BootRestartArgs GF)) (N : Nat)
    -- (keepfix (c)) the server's cluster: the consistent index's triple predicate `srvCITriple0 cl` and
    -- the batch lock's resource `metaTMR cl` (until then any pair predicate `CP`)
    (cl : Cluster)
    -- (d6 §13.10) the caller's link and row, which the post's protocol invariant and boot backend carry; (d6 4a′)
    -- and its row indexed by the stored index, which the boot backend's batch-lock resource carries at its index
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF),
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  -- (d6 4a′) the index-indexed row moves up along the stored index (what the hooks need)
  bootQMono Q →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      -- (keepfix (c)) a committed entry's term is not 0: what the hooks need to keep `metaTMR`
      srvTermPos cl ∗
      (match haveWAL, rp with
      -- (d6 4a′) a first start's stored index is `0`
      | false, none => iprop(backend.fileFree (config.backendPathOf cfg.DataDir') ∗
        (∀ γB : backend.BNames, Q γB (W64 0)))
      | true, some ⟨a, id, cid, σ, Hs, qp, D, m0, Ds, ms, R'⟩ => iprop(
        ⌜a.dir = cfg.DedicatedWALDir' ∧ a.dir ≠ [] ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧
          Fs.PathFits a.dir ∧ (uint.Z m0.1 < uint.Z σ.base.index' → storage.snapOpensOk) ∧ metaIs D m0 ∧ ms.1 = σ.base.index' ∧
          (uint.Z m0.1 < uint.Z σ.base.index' → metaIs Ds ms)⌝ ∗
        backend.fileHolds (config.backendPathOf cfg.DataDir') D ∗
        (⌜m0.1 = W64 0⌝ ∨ □ srvCIPair cl m0.1 m0.2) ∗
        walFilesR a id cid σ Hs ∗ walAreaHeld a qp ∗
        (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
          snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') Ds R') ∗
        □ (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗ ⌜ms.1 = W64 0⌝ ∨ □ srvCIPair cl ms.1 ms.2) ∗
        -- (d6 4a′) the index-indexed row at the surviving backend's stored index: the opened one's (`m0.1`), or
        -- the recovered one's (`ms.1`) when the backend is behind the snapshot
        (∀ γB : backend.BNames, Q γB (if uint.Z m0.1 < uint.Z σ.base.index' then ms.1 else m0.1)))
      | _, _ => iprop(False)) ∗
      Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #haveWAL))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      match haveWAL, rp with
      | false, none => iprop(
        ⌜err = GoInterface.nil⌝ ∗
        ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data),
          bkl ↦ bk ∗ ⌜bk.snapshot' = null ∧ bootBackendData γA d D⌝ ∗
          bootBackendRows cfg bk γA cil d cl (Lk := Lk) ∗ bootBackendNew cl N γA d D (Ir := Ir) (Q := Q) ∗
          backend.wbTok d.γB)
      | true, some ⟨a, id, cid, σ, Hs, qp, D, m0, Ds, ms, R'⟩ => iprop(
        ⌜err ≠ GoInterface.nil⌝ ∨
        (⌜err = GoInterface.nil⌝ ∗ walAreaHeld a qp ∗ walFilesR a id cid σ Hs ∗
          ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data),
            bkl ↦ bk ∗ ⌜(bk.beExist' = false → D = ∅) ∧ bootBackendDataR γA Dn⌝ ∗
            (∃ co : Option CSC, ownSnapCC bk.snapshot' (DFrac.own 1)
              ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩) ∗
            bootBackendRowsR cfg bk γA cil d cl (Lk := Lk) ∗ bootBackendNew cl N γA d Dn (Ir := Ir) (Q := Q) ∗
            backend.wbTok d.γB ∗
            ((⌜uint.Z σ.base.index' ≤ uint.Z m0.1 ∧ Dn = D ∧ γA.m0 = m0⌝ ∗
                (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
                  snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') Ds R')) ∨
             (⌜uint.Z m0.1 < uint.Z σ.base.index' ∧ Dn = Ds ∧ γA.m0 = ms⌝ ∗ R' ∗
                renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index')
                  (config.backendPathOf cfg.DataDir')))))
      | _, _ => iprop(True) }}

/-- **The first start's case of `bootstrapBackend.spec`** (`haveWAL = false`), in the shape `bootstrap`'s first
start uses. -/
theorem bootstrapBackend.spec_fresh (h : bootstrapBackend.spec (GF := GF) (hG := hG)) :
    ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
      (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster)
      (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF),
    cfg.DataDir'.length < 2 ^ 60 →
    bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk → bootQMono Q →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos cl ∗
        (backend.fileFree (config.backendPathOf cfg.DataDir') ∗ (∀ γB : backend.BNames, Q γB (W64 0))) ∗
        Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        ⌜err = GoInterface.nil⌝ ∗
        ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data),
          bkl ↦ bk ∗ ⌜bk.snapshot' = null ∧ bootBackendData γA d D⌝ ∗
          bootBackendRows cfg bk γA cil d cl (Lk := Lk) ∗ bootBackendNew cl N γA d D (Ir := Ir) (Q := Q) ∗
          backend.wbTok d.γB }} := by
  intro _ _ cfg N cl Lk Ir Q h1 h2 h3 h4 h5
  exact h cfg false none N cl Lk Ir Q h1 h2 h3 h4 h5

end spec

end EtcdGrove
end Perennial
