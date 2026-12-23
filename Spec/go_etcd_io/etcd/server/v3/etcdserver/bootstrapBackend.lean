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
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeft
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootKB
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootOpenLaw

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

/-- **`bootBackendNew` at the open's mode tag `tg`** (`bootBackendNew` is `tg := none`, `bootBackendNew_M`). -/
def bootBackendNewM (cl : Cluster) (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data)
    (tg : Option Fs.Ino) (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    -- (T3-open lead 4, 2026-12-13; I-L, I-B) the batch lock's resource and the hooks' certificate the open was made at
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
    (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) (bootLeft N) d.be D tg (fun _ => Pr) (fun _ => Hk) ∗
    -- (claim tie step 4, ledger 2026-12-08) the apply thread's half of the backend's claim ghost, at `D`'s claim (the
    -- batch lock's half is `metaTMR`'s row)
    dghostVar γA.ph.ck (DFrac.own (1 : Qp).half)
      (claimOfP d.P D))

theorem bootBackendNew_M (cl : Cluster) (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data)
    (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF) :
    bootBackendNew (GF := GF) cl N γA d D Ir Q = bootBackendNewM cl N γA d D none Ir Q := rfl

/-- **`bootstrapBackend(cfg, haveWAL)`**, one spec for Go's two cases, split on `haveWAL` (with the restart's
arguments `rp`: `none` at a first start, `some` at a restart; a mismatch has the precondition `False`).

**The first start** (`haveWAL = false`): **`bootstrapBackend(cfg, false)` at a first start**: for the configurations `bootstrap`'s contract
covers (`bootCfgOk`, a budget `N + 7 + bootWB ≤ wbInit`, bbolt opening the file, `dbOpensOk`), with a
zap logger, a feature gate `nil` or answering `NonBlockingDefrag`, `ETCD_VERIFY` off, and the backend
file's name free (`bootstrapSnapshot`'s post): no error, and the record `bk` with `bootOk`'s backend
rows (`bootBackendRows`: `Hci … Hbfile` but `Hnew`), the constructor's post `Hnew` over the data `D`
it leaves (`bootBackendNew`), `D`'s facts (`bootBackendData`: `Hm0`, `HD`, the rest buckets empty,
`HmEmpty`), no snapshot, and one write-back token (`Finalize`'s session's). (#92 item 8, 2026-12-10) The path row's frame
is the open's `Qo0` when the file existed, and when the open created it (`!beExist`: `syncBackendDir`, `bootstrap.go:332-340`
at the fork's ffcd2bf, fsyncs `member/snap`) the caller's synced frame `Qs0`, which its sync law `bootSyncLaw mf Qo0 Qs0`
makes from the sync's `osCommitLb n` at the bound `n` the law reads off `Qo0` (the claim on `db`'s `next`, one past the
create entry: `backend.nameAtFQJ_syncLaw`). `γA`, `cil`, `d`, `D` are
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
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (rd : Bool) (Q : backend.BNames → w64 → IProp GF)
    -- (T3-open lead 4, 2026-12-13; I-L, I-B) the first start's batch-lock resource at the post-swap apply names, and
    -- what the caller needs of the hook certificate its `bootOpenLaw` selects
    (Pr : ApplyNames → GMap GoString backend.BktData → IProp GF) (HkOk : (backend.BNames → backend.Data → IProp GF) → Prop)
    -- (hNS H7, N4) the first start's file input, open mode, leftover data, the open's commit and output frames, and
    -- the name's being a file (`Exist`'s `true`); (#92 item 8) the output frame once the backend's directory is synced
    (Fx : IProp GF) (mf : BModeF HasLC.hasLC GF) (D0 : backend.Data)
    (Qc0 Qo0 Qs0 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (xb : Prop),
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  -- (d6 4a′) the index-indexed row moves up along the stored index (what the hooks need)
  bootQMono Q →
  -- (hNS H7, N4) `fileutil.Exist(cfg.BackendPath())` on the first start's file input
  (haveWAL = false → {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
    {{ (b : Bool), RET #b; Fx ∗ ⌜(b = false → D0 = ∅) ∧ (b = true → xb)⌝ }}) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      -- (keepfix (c)) a committed entry's term is not 0: what the hooks need to keep `metaTMR`
      srvTermPos cl ∗
      (match haveWAL, rp with
      -- (d6 4a′) a first start's stored index is `0` (`bkPreImage`: no meta key)
      | false, none => iprop(⌜bkImage.bkPreImage D0⌝ ∗ Fx ∗
          (Fx -∗ ∀ (P : backend.BParams) (W Pk : backend.BNames → IProp GF),
            backend.newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D0 Qc0 Qo0 P W Pk mf) ∗
          -- (T3-open lead 4) the opener's lent-authority certificate contract (was `□ ∀ i0, bootIcLaw … (mf.at i0) Q`)
          bootOpenLaw cl (bootP (storage.openLimit cfg)) mf D0 Lk Ir Q Pr HkOk ∗
          (∀ γB : backend.BNames, Q γB (W64 0)) ∗
          bootSyncLaw mf Qo0 Qs0)
      | true, some ⟨a, id, cid, σ, Hs, qp, D, m0, Ds, ms, R'⟩ => iprop(
        ⌜a.dir = cfg.DedicatedWALDir' ∧ a.dir ≠ [] ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧
          Fs.PathFits a.dir ∧ (uint.Z m0.1 < uint.Z σ.base.index' → storage.snapOpensOk) ∧ (metaIs D m0 ∧ mvcc.svKeyOk D) ∧ ms.1 = σ.base.index' ∧
          (uint.Z m0.1 < uint.Z σ.base.index' → metaIs Ds ms ∧ mvcc.svKeyOk Ds)⌝ ∗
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
        ⌜err ≠ GoInterface.nil ∧ xb⌝ ∨
        ⌜err = GoInterface.nil⌝ ∗
        ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data) (i0 : Fs.Ino)
          (Hk : backend.BNames → backend.Data → IProp GF),
          bkl ↦ bk ∗ ⌜bk.snapshot' = null ∧ bootBackendData γA d D ∧ (bk.beExist' = false → D0 = ∅)⌝ ∗ ⌜HkOk Hk⌝ ∗
          bootBackendRows cfg bk γA cil d cl (Lk := Lk) (rd := rd)
            (Hp := storage.openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
              (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync'
              (bootQoS bk.beExist' Qo0 Qs0) i0 mf (fun _ => Pr γA) (fun _ => Hk d.γB)) ∗
          bootBackendNewM cl N γA d D (mf.at i0).tagOf (Ir := Ir) (Q := Q) (Pr := Pr γA) (Hk := Hk d.γB) ∗
            backend.wbTok d.γB)
      | true, some ⟨a, id, cid, σ, Hs, qp, D, m0, Ds, ms, R'⟩ => iprop(
        ⌜err ≠ GoInterface.nil⌝ ∨
        (⌜err = GoInterface.nil⌝ ∗ walAreaHeld a qp ∗ walFilesR a id cid σ Hs ∗
          ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data),
            bkl ↦ bk ∗ ⌜(bk.beExist' = false → D = ∅) ∧ bootBackendDataR γA Dn⌝ ∗
            (∃ co : Option CSC, ownSnapCC bk.snapshot' (DFrac.own 1)
              ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩) ∗
            bootBackendRowsR cfg bk γA cil d cl (Lk := Lk) (rd := rd) ∗ bootBackendNew cl N γA d Dn (Ir := Ir) (Q := Q) ∗
            backend.wbTok d.γB ∗
            ((⌜uint.Z σ.base.index' ≤ uint.Z m0.1 ∧ Dn = D ∧ γA.m0 = m0⌝ ∗
                (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
                  snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') Ds R')) ∨
             (⌜uint.Z m0.1 < uint.Z σ.base.index' ∧ Dn = Ds ∧ γA.m0 = ms⌝ ∗ R' ∗
                renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index')
                  (config.backendPathOf cfg.DataDir')))))
      | _, _ => iprop(True) }}

/-- (T3-open lead 4, 2026-12-13) **`bootstrapBackend.spec` before the first start's certificate became `bootOpenLaw`**:
the first-start arm at `bootIcLaw`, the lock's resource and the hooks' certificate `True`. Derived from
`bootstrapBackend.spec` (`bootstrapBackend.spec_T`, at `Pr := True`, `HkOk := (· = True)`), for the callers that open at
the trivial ones. -/
abbrev bootstrapBackend.specT : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (haveWAL : Bool)
    (rp : Option (BootRestartArgs GF)) (N : Nat)
    -- (keepfix (c)) the server's cluster: the consistent index's triple predicate `srvCITriple0 cl` and
    -- the batch lock's resource `metaTMR cl` (until then any pair predicate `CP`)
    (cl : Cluster)
    -- (d6 §13.10) the caller's link and row, which the post's protocol invariant and boot backend carry; (d6 4a′)
    -- and its row indexed by the stored index, which the boot backend's batch-lock resource carries at its index
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (rd : Bool) (Q : backend.BNames → w64 → IProp GF)
    -- (hNS H7, N4) the first start's file input, open mode, leftover data, the open's commit and output frames, and
    -- the name's being a file (`Exist`'s `true`); (#92 item 8) the output frame once the backend's directory is synced
    (Fx : IProp GF) (mf : BModeF HasLC.hasLC GF) (D0 : backend.Data)
    (Qc0 Qo0 Qs0 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (xb : Prop),
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  -- (d6 4a′) the index-indexed row moves up along the stored index (what the hooks need)
  bootQMono Q →
  -- (hNS H7, N4) `fileutil.Exist(cfg.BackendPath())` on the first start's file input
  (haveWAL = false → {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
    {{ (b : Bool), RET #b; Fx ∗ ⌜(b = false → D0 = ∅) ∧ (b = true → xb)⌝ }}) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      -- (keepfix (c)) a committed entry's term is not 0: what the hooks need to keep `metaTMR`
      srvTermPos cl ∗
      (match haveWAL, rp with
      -- (d6 4a′) a first start's stored index is `0` (`bkPreImage`: no meta key)
      | false, none => iprop(⌜bkImage.bkPreImage D0⌝ ∗ Fx ∗
          (Fx -∗ ∀ (P : backend.BParams) (W Pk : backend.BNames → IProp GF),
            backend.newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D0 Qc0 Qo0 P W Pk mf) ∗
          □ (∀ i0 : Fs.Ino, bootIcLaw cl (bootP (storage.openLimit cfg)) (mf.at i0) Q) ∗
          (∀ γB : backend.BNames, Q γB (W64 0)) ∗
          bootSyncLaw mf Qo0 Qs0)
      | true, some ⟨a, id, cid, σ, Hs, qp, D, m0, Ds, ms, R'⟩ => iprop(
        ⌜a.dir = cfg.DedicatedWALDir' ∧ a.dir ≠ [] ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧
          Fs.PathFits a.dir ∧ (uint.Z m0.1 < uint.Z σ.base.index' → storage.snapOpensOk) ∧ (metaIs D m0 ∧ mvcc.svKeyOk D) ∧ ms.1 = σ.base.index' ∧
          (uint.Z m0.1 < uint.Z σ.base.index' → metaIs Ds ms ∧ mvcc.svKeyOk Ds)⌝ ∗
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
        ⌜err ≠ GoInterface.nil ∧ xb⌝ ∨
        ⌜err = GoInterface.nil⌝ ∗
        ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data) (i0 : Fs.Ino),
          bkl ↦ bk ∗ ⌜bk.snapshot' = null ∧ bootBackendData γA d D ∧ (bk.beExist' = false → D0 = ∅)⌝ ∗
          bootBackendRows cfg bk γA cil d cl (Lk := Lk) (rd := rd)
            (Hp := storage.openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
              (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync'
              (bootQoS bk.beExist' Qo0 Qs0) i0 mf) ∗
          bootBackendNewM cl N γA d D (mf.at i0).tagOf (Ir := Ir) (Q := Q) ∗ backend.wbTok d.γB)
      | true, some ⟨a, id, cid, σ, Hs, qp, D, m0, Ds, ms, R'⟩ => iprop(
        ⌜err ≠ GoInterface.nil⌝ ∨
        (⌜err = GoInterface.nil⌝ ∗ walAreaHeld a qp ∗ walFilesR a id cid σ Hs ∗
          ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data),
            bkl ↦ bk ∗ ⌜(bk.beExist' = false → D = ∅) ∧ bootBackendDataR γA Dn⌝ ∗
            (∃ co : Option CSC, ownSnapCC bk.snapshot' (DFrac.own 1)
              ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩) ∗
            bootBackendRowsR cfg bk γA cil d cl (Lk := Lk) (rd := rd) ∗ bootBackendNew cl N γA d Dn (Ir := Ir) (Q := Q) ∗
            backend.wbTok d.γB ∗
            ((⌜uint.Z σ.base.index' ≤ uint.Z m0.1 ∧ Dn = D ∧ γA.m0 = m0⌝ ∗
                (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
                  snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') Ds R')) ∨
             (⌜uint.Z m0.1 < uint.Z σ.base.index' ∧ Dn = Ds ∧ γA.m0 = ms⌝ ∗ R' ∗
                renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index')
                  (config.backendPathOf cfg.DataDir')))))
      | _, _ => iprop(True) }}

open Iris.ProofMode in
/-- (hNS H7, N4) `bootBackendRows` is monotone in its path row `Hp`. -/
theorem bootBackendRows_mono (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (Lk : TLink GF) (Hp Hp' : IProp GF) (rd : Bool := false) :
    (Hp -∗ Hp') ∗ bootBackendRows cfg bk γA cil d cl (Lk := Lk) (Hp := Hp) (rd := rd) ⊢
      bootBackendRows cfg bk γA cil d cl (Lk := Lk) (Hp := Hp') (rd := rd) := by
  unfold bootBackendRows
  iintro ⟨Hw, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, H17⟩
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H17
  iapply Hw
  iexact H16

open Iris.ProofMode in
/-- (T3-open lead 4, 2026-12-13) **`bootstrapBackend.spec` at the trivial lock resource and certificate is the old
statement** (`specT`): `Pr := True`, `HkOk := (· = True)`, the old law converted by `bootOpenLaw_of_bootIcLaw`. -/
theorem bootstrapBackend.spec_T (h : bootstrapBackend.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specT (GF := GF) (hG := hG) := by
  intro _ _ cfg haveWAL rp N cl Lk Ir rd Q Fx mf D0 Qc0 Qo0 Qs0 xb h1 h2 h3 h4 h5 hEx
  have hs := h cfg haveWAL rp N cl Lk Ir rd Q (fun _ _ => iprop(True)) (fun Hk => Hk = fun _ _ => iprop(True))
    Fx mf D0 Qc0 Qo0 Qs0 xb h1 h2 h3 h4 h5 hEx
  rcases haveWAL with _ | _ <;> rcases rp with _ | ⟨a, id, cid, σ, Hs, qp, D, m0, Ds, ms, R'⟩
  · iintro %Φ ⟨H1, H2, H3, %hv, H5, ⟨%hp, Hfx, Hnf, #Hic, HQ, Hsl⟩, HLB, HIr⟩ HΦ
    wp_apply hs $$ [H1 H2 H3 H5 Hfx Hnf HQ Hsl HLB HIr] as %bkl %err Hr
    · try dsimp only
      iframe H1 H2 H3 H5 Hfx Hnf HQ Hsl HLB HIr
      isplitr
      · ipureintro; exact hv
      isplitr
      · ipureintro; exact hp
      iapply bootOpenLaw_of_bootIcLaw $$ Hic
    iapply HΦ
    try dsimp only at *
    try dsimp only
    icases Hr with (%hx | ⟨%Herr, %bk, %γA, %cil, %d, %D, %i0, %Hk, Hbk, %hp, %hHk, Hrows, Hnew, Hwb⟩)
    · ileft; ipureintro; exact hx
    subst hHk
    iright
    isplitr
    · ipureintro; exact Herr
    iexists bk, γA, cil, d, D, i0
    iframe Hbk Hrows Hwb
    isplitr
    · ipureintro; exact hp
    iexact Hnew
  all_goals
    iintro %Φ Hpre HΦ
    wp_apply hs $$ [Hpre] as %bkl %err Hr
    · iexact Hpre
    iapply HΦ
    iexact Hr

open Iris.ProofMode in
/-- **The first start's case of `bootstrapBackend.spec`** (`haveWAL = false`), in the shape `bootstrap`'s first
start uses: (hNS H7, N4) the first-start arm's plain instance (`Fx := fileFree`, `mf := .plain`, `D0 := ∅`, the frames
`True`, `xb := False`), `Exist` by `hExF` (`bootstrapBackend.existFree.law`),
the post's path row `openOutM … .plain` with `dbOpts` dropped. -/
theorem bootstrapBackend.spec_fresh (h : bootstrapBackend.spec (GF := GF) (hG := hG))
    (hExF : bootstrapBackend.existFree.law (GF := GF) (hG := hG)) :
    ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
      (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster)
      (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (rd : Bool) (Q : backend.BNames → w64 → IProp GF),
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
          bootBackendRows cfg bk γA cil d cl (Lk := Lk) (rd := rd) ∗ bootBackendNew cl N γA d D (Ir := Ir) (Q := Q) ∗
          backend.wbTok d.γB }} := by
  intro _ _ cfg N cl Lk Ir rd Q h1 h2 h3 h4 h5
  have hEx : {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      backend.fileFree (config.backendPathOf cfg.DataDir') }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
      {{ (b : Bool), RET #b; backend.fileFree (config.backendPathOf cfg.DataDir') ∗
        ⌜(b = false → (∅ : backend.Data) = ∅) ∧ (b = true → False)⌝ }} := by
    iintro %Φ Hpre HΦ
    wp_apply (hExF (config.backendPathOf cfg.DataDir')) $$ [Hpre] as Hf
    · iexact Hpre
    iapply HΦ
    iframe Hf
    ipureintro
    exact ⟨fun _ => rfl, fun h => nomatch h⟩
  iintro %Φ ⟨#Hpkg, #Hzlg, Hfg, #Hvoff, #Htp, ⟨Hfree, HQ⟩, HLB, HIr⟩ HΦ
  wp_apply (bootstrapBackend.spec_T h cfg false none N cl Lk Ir rd Q (backend.fileFree (config.backendPathOf cfg.DataDir')) .plain ∅
      (fun _ => iprop(True)) (fun _ => iprop(True)) (fun _ => iprop(True)) False h1 h2 h3 h4 h5 (fun _ => hEx))
    $$ [Hfg Hfree HLB HIr HQ] as %bkl %err Hr
  · try dsimp only
    iframe Hfg Hfree HLB HIr HQ
    try iframe #
    isplitr
    · ipureintro; exact Or.inl rfl
    isplitr
    · iintro Hf %P %W %Pk
      simp only [newFileM]
      iapply fileHolds_of_fileFree $$ Hf
    isplitr
    · iintro !> %_
      iunfold bootIcLaw
      iintro !> %_ %_ %_ %_ %_
      simp only [BModeF.at, kbIcM]
      itrivial
    simp only [bootSyncLaw]
    iempintro
  iapply HΦ
  icases Hr with (%hx | ⟨%Herr, %bk, %γA, %cil, %d, %D, %i0, Hbk, %hpure, Hrows, Hnew, Hwb⟩)
  · first | exact hx.elim | exact hx.2.elim
  isplitr
  · ipureintro; exact Herr
  iexists bk, γA, cil, d, D
  iframe Hbk Hwb
  isplitr
  · ipureintro; exact ⟨hpure.1, hpure.2.1⟩
  isplitl [Hrows]
  · iapply (bootBackendRows_mono _ _ _ _ _ _ _ _ _ rd)
    iframe Hrows
    simp only [storage.openOutM]
    iintro ⟨Hp, -⟩
    iexact Hp
  rw [bootBackendNew_M]
  iExactEq Hnew
  simp [BModeF.at, BMode.tagOf]

end spec

end EtcdGrove
end Perennial
