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
    (tg : Option Fs.Ino) (Ir : backend.BNames → IProp GF := fun _ => iprop(True)) : IProp GF :=
  backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
    (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB))) (bootLeft N) d.be D tg

theorem bootBackendNew_M (cl : Cluster) (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data)
    (Ir : backend.BNames → IProp GF) :
    bootBackendNew (GF := GF) cl N γA d D Ir = bootBackendNewM cl N γA d D none Ir := rfl

/-- (4(b) G1 (i), N′, coordinator-E #84 7605822332) **`bootBackendNewM` with the tracked buckets idle**
(`backend.newPostKMIn`): `bootstrapBackend.specRestartAtM`'s kept backend, what `bootRestartG.walMid` takes. -/
def bootBackendNewMIn (cl : Cluster) (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data)
    (tg : Option Fs.Ino) (Ir : backend.BNames → IProp GF := fun _ => iprop(True)) : IProp GF :=
  backend.newPostKMIn d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
    (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB))) (bootLeft N) d.be D tg

theorem bootBackendNewMIn_M (cl : Cluster) (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data)
    (tg : Option Fs.Ino) (Ir : backend.BNames → IProp GF) :
    bootBackendNewMIn (GF := GF) cl N γA d D tg Ir ⊢ bootBackendNewM cl N γA d D tg Ir := by
  unfold bootBackendNewMIn bootBackendNewM
  exact backend.newPostKMIn_KM _ _ _ _ _ _ _ _

/-- (4(b) G1 (ii), coordinator-E #84 7605433117) **The constructor's post with its reader slots pooled and the
members buckets' claim tokens given up** (what catch-up's case (B) read takes, before `Finalize`): `bootNewPoolM` at
`bootBackendNewM`'s resources. What `bootRestartG.walMid` returns and `Finalize.spec` takes at `pooled = true`. -/
def bootBackendPoolM (cl : Cluster) (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data)
    (tg : Option Fs.Ino) (Ir : backend.BNames → IProp GF := fun _ => iprop(True)) : IProp GF :=
  bootNewPoolM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
    (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB))) (bootLeft N) d.be D tg

/-- **The certificate law a backend open in the mode `md` needs, at the server's resources** (`openPre`'s
fresh-names update gives `kbIcM … md`): at every apply protocol `γA`, future physical names `π`, backend names `γB`,
store registration `gx` and caller's row `Ir'` (the names the arm allocates), the client law at the server's batch
lock (#50 7436498119, option (A): an explicit hypothesis of the crash-mode arm). `emp` in plain mode. -/
def bootIcLaw (cl : Cluster) (P : backend.BParams) (md : backend.BMode HasLC.hasLC GF) : IProp GF :=
  iprop(□ ∀ (γA : ApplyNames) (π : ApplyPhys) (γB : backend.BNames) (gx : GName) (Ir' : backend.BNames → IProp GF),
    backend.kbIcM P (fun _ => mvcc.api.mvccW gx)
      (fun γB => batchLockInv (γA.withPh (futPhys π γB)) (metaTMR cl (futPhys π γB) γB P (Ir' γB))) md γB)

/-- (#92 P27, coordinator-E #92 7609818870) **The first start's certificate law at its caller's row `Ir`**: `bootIcLaw`
at the one row the first start's open uses (`bootstrapBackend.wp_proof`'s `Ir`). A first start's row may record what is
committed before `wal.Create` (only `CreateMetaBucket` (bootstrap.go:319) and its defrag (:321) precede `wal.Create`
(:871)), which a crash-mode open's certificate needs (D24/D27). The restart keeps `bootIcLaw` (every row): its opens use
the law at its caller's row and at `True` (`bootstrapBackend.wp_proofRestartAtM`'s `Ir0`/`IrN`, and the snapshot
opens'). -/
def bootIcLawAt (cl : Cluster) (P : backend.BParams) (md : backend.BMode HasLC.hasLC GF)
    (Ir : backend.BNames → IProp GF) : IProp GF :=
  iprop(□ ∀ (γA : ApplyNames) (π : ApplyPhys) (γB : backend.BNames) (gx : GName),
    backend.kbIcM P (fun _ => mvcc.api.mvccW gx)
      (fun γB => batchLockInv (γA.withPh (futPhys π γB)) (metaTMR cl (futPhys π γB) γB P (Ir γB))) md γB)

/-- (#92 P27) `bootIcLaw` gives the law at any one row. -/
theorem bootIcLaw_at (cl : Cluster) (P : backend.BParams) (md : backend.BMode HasLC.hasLC GF)
    (Ir : backend.BNames → IProp GF) : bootIcLaw cl P md ⊢ bootIcLawAt cl P md Ir := by
  unfold bootIcLaw bootIcLawAt
  iintro #H !> %γA %π %γB %gx
  iapply H

/-- (#92 P27) `bootIcLaw_at` at every inode an open may report. -/
theorem bootIcLaw_atI (cl : Cluster) (P : backend.BParams) (md : Fs.Ino → backend.BMode HasLC.hasLC GF)
    (Ir : backend.BNames → IProp GF) :
    (□ ∀ i0 : Fs.Ino, bootIcLaw cl P (md i0)) ⊢ □ ∀ i0 : Fs.Ino, bootIcLawAt cl P (md i0) Ir := by
  iintro #H !> %i0
  iapply bootIcLaw_at
  iapply H

instance bootIcLawAt_persistent (cl : Cluster) (P : backend.BParams) (md : backend.BMode HasLC.hasLC GF)
    (Ir : backend.BNames → IProp GF) : Iris.BI.Persistent (bootIcLawAt (GF := GF) cl P md Ir) := by
  unfold bootIcLawAt; infer_instance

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
    -- (keepfix (c)) the server's cluster: the pair predicate `srvCIP cl` (until S4-A `srvCITriple0 cl`; step 2's T1′
    -- certified) and the batch lock's resource `metaTMR cl` (T3 certified) (until then any pair predicate `CP`)
    (cl : Cluster)
    -- (d6 §13.10) the caller's link and row, which the post's protocol invariant and boot backend carry
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    -- (hNS H7, N4) the first start's file input, open mode, leftover data, the open's commit and output frames, and
    -- the name's being a file (`Exist`'s `true`); (#92 item 8) the output frame once the backend's directory is synced
    (Fx : IProp GF) (mf : BModeF HasLC.hasLC GF) (D0 : backend.Data)
    (Qc0 Qo0 Qs0 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (xb : Prop),
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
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
      | false, none => iprop(⌜bkImage.bkPreImage D0⌝ ∗ Fx ∗
          (Fx -∗ ∀ (P : backend.BParams) (W Pk : backend.BNames → IProp GF),
            backend.newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D0 Qc0 Qo0 P W Pk mf) ∗
          □ (∀ i0 : Fs.Ino, bootIcLawAt cl (bootP (storage.openLimit cfg)) (mf.at i0) Ir) ∗
          bootSyncLaw mf Qo0 Qs0)
      | true, some ⟨a, id, cid, σ, Hs, qp, D, m0, Ds, ms, R'⟩ => iprop(
        ⌜a.dir = cfg.DedicatedWALDir' ∧ a.dir ≠ [] ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧
          Fs.PathFits a.dir ∧ (uint.Z m0.1 < uint.Z σ.base.index' → storage.snapOpensOk) ∧ metaIs D m0 ∧ ms.1 = σ.base.index' ∧
          (uint.Z m0.1 < uint.Z σ.base.index' → metaIs Ds ms)⌝ ∗
        backend.fileHolds (config.backendPathOf cfg.DataDir') D ∗
        (⌜m0.1 = W64 0⌝ ∨ □ srvCIPair cl m0.1 m0.2) ∗
        -- (keepfix (c) step 2, T3′) the backend's raft-term key certified (the restart contract's T5 premise)
        rkCert cl (metaRaftTermOf D) ∗
        walFilesR a id cid σ Hs ∗ walAreaHeld a qp ∗
        (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
          snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') Ds R') ∗
        □ (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗ ⌜ms.1 = W64 0⌝ ∨ □ srvCIPair cl ms.1 ms.2) ∗
        □ (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗ rkCert cl (metaRaftTermOf Ds)))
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
          bootBackendRows cfg bk γA cil d cl (Lk := Lk)
            (Hp := storage.openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
              (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB))) cfg.UnsafeNoFsync'
              (bootQoS bk.beExist' Qo0 Qs0) i0 mf) ∗
          bootBackendNewM cl N γA d D (mf.at i0).tagOf (Ir := Ir) ∗ backend.wbTok d.γB)
      | true, some ⟨a, id, cid, σ, Hs, qp, D, m0, Ds, ms, R'⟩ => iprop(
        ⌜err ≠ GoInterface.nil⌝ ∨
        (⌜err = GoInterface.nil⌝ ∗ walAreaHeld a qp ∗ walFilesR a id cid σ Hs ∗
          ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data),
            bkl ↦ bk ∗ ⌜(bk.beExist' = false → D = ∅) ∧ bootBackendDataR γA Dn⌝ ∗
            (∃ co : Option CSC, ownSnapCC bk.snapshot' (DFrac.own 1)
              ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩) ∗
            bootBackendRowsR cfg bk γA cil d cl (Lk := Lk) ∗ bootBackendNew cl N γA d Dn (Ir := Ir) ∗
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
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (Lk : TLink GF) (Hp Hp' : IProp GF) :
    (Hp -∗ Hp') ∗ bootBackendRows cfg bk γA cil d cl (Lk := Lk) (Hp := Hp) ⊢
      bootBackendRows cfg bk γA cil d cl (Lk := Lk) (Hp := Hp') := by
  unfold bootBackendRows
  iintro ⟨Hw, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, H17⟩
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H17
  iapply Hw
  iexact H16

open Iris.ProofMode in
/-- **The first start's case of `bootstrapBackend.spec`** (`haveWAL = false`), in the shape `bootstrap`'s first
start uses: (hNS H7, N4) the first-start arm's plain instance (`Fx := fileFree`, `mf := .plain`, `D0 := ∅`, the frames
`True`, `xb := False`), `Exist` by `hExF` (`bootstrapBackend.existFree.law`),
the post's path row `openOutM … .plain` with `dbOpts` dropped. -/
theorem bootstrapBackend.spec_fresh (h : bootstrapBackend.spec (GF := GF) (hG := hG))
    (hExF : bootstrapBackend.existFree.law (GF := GF) (hG := hG)) :
    ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
      (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster)
      (Lk : TLink GF) (Ir : backend.BNames → IProp GF),
    cfg.DataDir'.length < 2 ^ 60 →
    bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos cl ∗ backend.fileFree (config.backendPathOf cfg.DataDir') ∗
        Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        ⌜err = GoInterface.nil⌝ ∗
        ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data),
          bkl ↦ bk ∗ ⌜bk.snapshot' = null ∧ bootBackendData γA d D⌝ ∗
          bootBackendRows cfg bk γA cil d cl (Lk := Lk) ∗ bootBackendNew cl N γA d D (Ir := Ir) ∗
          backend.wbTok d.γB }} := by
  intro _ _ cfg N cl Lk Ir h1 h2 h3 h4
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
  iintro %Φ ⟨#Hpkg, #Hzlg, Hfg, #Hvoff, #Htp, Hfree, HLB, HIr⟩ HΦ
  wp_apply (h cfg false none N cl Lk Ir (backend.fileFree (config.backendPathOf cfg.DataDir')) .plain ∅
      (fun _ => iprop(True)) (fun _ => iprop(True)) (fun _ => iprop(True)) False h1 h2 h3 h4 (fun _ => hEx))
    $$ [Hfg Hfree HLB HIr] as %bkl %err Hr
  · try dsimp only
    iframe Hfg Hfree HLB HIr
    try iframe #
    isplitr
    · ipureintro; exact Or.inl rfl
    isplitr
    · iintro Hf %P %W %Pk
      simp only [newFileM]
      iapply fileHolds_of_fileFree $$ Hf
    isplitr
    · iintro !> %_
      iunfold bootIcLawAt
      iintro !> %_ %_ %_ %_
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
  · iapply bootBackendRows_mono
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
