/-
`recoverSnapshot(cfg, be, beExist, beHooks, ci)` (`bootstrap.go:502-552` at the etcd fork `d60ae0595`), for
`bootstrapBackend`'s restart (`haveWAL`; bootstrap restart S4-A, claim #34, 2026-12-02). Proved:
`Proof/go_etcd_io/etcd/server/v3/etcdserver/recoverSnapshot.lean`. Lean-first.

The Go:

    walSnaps, err := wal.ValidSnapshotEntries(cfg.Logger, cfg.WALDir())
    if err != nil { return nil, be, err }
    var snapshot *raftpb.Snapshot
    if len(walSnaps) > 0 {
        idx := newestSnapshotEntry(walSnaps)
        snapshot = &raftpb.Snapshot{Metadata: &raftpb.SnapshotMetadata{
            Term: new(walSnaps[idx].GetTerm()), Index: new(walSnaps[idx].GetIndex())}}
        if walSnaps[idx].ConfState != nil {
            snapshot.Metadata.ConfState = proto.Clone(walSnaps[idx].ConfState).(*raftpb.ConfState)
        }
        cfg.Logger.Info(... GetIndex(), proto.Size(snapshot), ConfState.String(), len(walSnaps))
    }
    if snapshot != nil {
        if be, err = serverstorage.RecoverSnapshotBackend(cfg, be, snapshot, beExist, beHooks); err != nil {
            cfg.Logger.Panic(...)
        }
        ci.SetBackend(be)
        if beExist {
            kvindex := ci.ConsistentIndex()
            if kvindex < snapshot.Metadata.GetIndex() {
                if kvindex != 0 { return nil, be, fmt.Errorf(...) }
                cfg.Logger.Warn(...)
            }
        }
    } else { cfg.Logger.Info("No snapshot found. ...") }
    return snapshot, be, nil

Over the restart's files with nothing purged and no torn incarnation (`walFilesR`, whose two premises are named
there), the newest valid snapshot record is the files' base pair `basePair σ`, so a snapshot is always built,
at that pair. The consistent index `ci` is the apply protocol's (`γA`, at a boot-window state `s`), its
current backend the old one `bo`, read (when `beExist`) at the pure view of `γA.m0` (`bootMetaAt`, a reader
slot of `bo`'s); the index loads at the raft term `rt` take the pair predicate `CP` of the index they load (the
supply, as `ci_get_au`'s). Then:
* **skip** (`basePair σ`'s index at most `γA.m0.1`, the old backend's): the old backend kept, the protocol's
  state reloaded (`{ s with k := γA.m0.1 }`: `SetBackend` resets the index, the load, when `beExist`, reloads
  it, and when not, `γA.m0.1 = 0`);
* **recovery** (below): the caller's wand gives `RecoverSnapshotBackend`'s recovery resources, with the new
  backend's creation step `snapOpenK cl γA π0 Pn` (the caller ran `snap_create` at the physical names `π0`,
  whose `m0` is the snapshot's pair) and the halves the boot swap `wp_ci_swapBoot` takes (until 2026-12-02
  the regular `wp_ci_swap`), with the old backend's batch-lock half out of `Pk0`; the protocol moves to the
  new backend's names `γA.withPh (futPhys π0 γB)`, at `⟨k, π0.m0.1, 0, false⟩` (`k` loaded, `π0.m0.1`, when
  `beExist`, else `0`).

The paths excluded, each by a premise: `RecoverSnapshotBackend`'s error (`Panic`) by `storage.snapOpensOk`
(named), the close failure likewise; `kvindex < GetIndex()` (the `Errorf` and the `Warn`) by the load itself (it
returns the index the backend was opened with, at least the snapshot's in both branches).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartSnaps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootMetaView
public import Spec.go_etcd_io.etcd.server.v3.storage.RecoverSnapshotBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Proof.go_etcd_io.etcd.server.v3.storage.WalLayout
public import Proof.go_etcd_io.etcd.server.v3.config.Defs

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

/-- **The recovery's resources** (`recoverSnapshot.spec`'s wand's conclusion): `RecoverSnapshotBackend`'s
(`rsbRecPre` at the snapshot metadata `md`, the new backend's creation step `snapOpenK cl γA π0 Pn`, its batch
lock's resource at the announced names), the halves of `π0`'s stored-index mirror and write flag that
the boot swap `wp_ci_swapBoot` takes (with (I-L, the fold, ledger 2026-12-12) the link's half of its counter at its
opened stored index, `lsOwn`), the supply of `π0`'s pair at the raft term `rt` (bootstrap restart S4-A, 2026-12-02:
given the boot index of `π0`'s opened index, which the recovery mints after its boot swap, `boot_mint`; until
then the supply outright, which at `rt = 0` no caller could give), and a frame `Kr`. -/
def recSnapPre (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk : Loc) (md : SnapshotMetadataM)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (Pn : BParams) (D : Data) (W : BNames → IProp GF)
    (γd : DBNames) (R' : IProp GF) (CP : w64 → w64 → w64 → IProp GF) (rt : w64) (Kr : IProp GF)
    (Ir : BNames → IProp GF := fun _ => iprop(True))
    (Qm : BNames → w64 → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(rsbRecPre cfg bo hk md γo P0 W0 Pk0 X Y t Pn D W
      (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB Pn (Ir γB) (Qm γB)))
      (snapOpenK cl γA π0 Pn D Ir Qm) γd R' ∗
    ghostVar π0.mt (1 : Qp).half π0.m0.1 ∗ dghostVar π0.wr (DFrac.own 1) false ∗ lsOwn π0 ∗
    □ (bootIdx γA.reg γA.dn π0.m0.1 -∗ ⌜π0.m0.1 = W64 0⌝ ∨ □ CP π0.m0.1 π0.m0.2 rt) ∗ Kr)

/-- **The new backend after the recovery** (`recoverSnapshot.spec`'s recovery post): the constructor's post
(`newPostK`) with its creation step spent (the swap took the announcement, the meta reads were made), its
open token and write-back tokens back from the futures, and its meta reads at the new names `γ'`
(`bootMetaAt`). -/
def recSnapNew (γ' : ApplyNames) (γB : BNames) (Pn : BParams) (W Pk : BNames → IProp GF) (b : Loc)
    (D : Data) : IProp GF :=
  iprop(newPostK γB Pn W Pk (fun γB => iprop(bOpen γB 1 ∗ ownToks γB.wb wbInit)) b D ∗
    bootMetaAt γ' γB Pn b (rsbBe b) ∗
    -- (claim tie step 4, ledger 2026-12-08) the apply thread's half of the new backend's claim ghost, at `D`'s claim
    dghostVar γ'.ph.ck (DFrac.own (1 : Qp).half) (claimOfP Pn D))

/-- (B4-R R4 task 4, 2026-12-05, ledger "`recoverSnapshot.specAtM`") **The recovery's resources, in any mode**:
`recSnapPre`'s, with `RecoverSnapshotBackend`'s bundle in the mode family `bm` (`rsbRecPreM`: the backend path's claim
at code's fraction `c2` with the rows' share `s2`, the caller's update at the rename's commit, the open's file input at
the renamed inode's mode). (M′, #92 H7-restcrash 2026-12-09, ledger "M′") At `rsbRecPreMQ`: the snapshot file's token
at code's fraction `c1` with what the caller lends of the file (`c1 s1 F`). (T+B1, #92 H7-D10e 2026-12-09, ledger "T")
The update's tie on the closed data `Tie` (`rsbRecPreMQ`'s; default `True`), which `recoverSnapshot` gives from its
caller's tie law (`recoverSnapshot.specAtM`). -/
def recSnapPreM (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk : Loc) (md : SnapshotMetadataM)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (Pn : BParams) (D : Data) (W : BNames → IProp GF)
    (γd : DBNames) (R' : IProp GF) (CP : w64 → w64 → w64 → IProp GF) (rt : w64) (Kr : IProp GF)
    (c1 : Qp) (s1 : Option Qp) (F : Fs.Ino → IProp GF)
    (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BModeF HasLC.hasLC GF) (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Qr : Fs.Ino → IProp GF) (Ir : BNames → IProp GF := fun _ => iprop(True))
    (Qm : BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Tie : Data → Prop := fun _ => True) : IProp GF :=
  iprop(rsbRecPreMQ cfg bo hk md γo P0 W0 Pk0 X Y t Pn D W
      (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB Pn (Ir γB) (Qm γB)))
      (snapOpenK cl γA π0 Pn D Ir Qm) γd R' c1 s1 F c2 s2 bm Qc Qo Qr Tie ∗
    ghostVar π0.mt (1 : Qp).half π0.m0.1 ∗ dghostVar π0.wr (DFrac.own 1) false ∗ lsOwn π0 ∗
    □ (bootIdx γA.reg γA.dn π0.m0.1 -∗ ⌜π0.m0.1 = W64 0⌝ ∨ □ CP π0.m0.1 π0.m0.2 rt) ∗ Kr)

/-- (B4-R R4 task 4, 2026-12-05) **The new backend after the recovery, at the mode tag `tg`**: `recSnapNew`'s with
the constructor's post at `tg` (`newPostKM`; `recSnapNew` is the tag `none`, `recSnapNew_eq`). -/
def recSnapNewM (γ' : ApplyNames) (γB : BNames) (Pn : BParams) (W Pk : BNames → IProp GF) (b : Loc)
    (D : Data) (tg : Option Fs.Ino) : IProp GF :=
  iprop(newPostKM γB Pn W Pk (fun γB => iprop(bOpen γB 1 ∗ ownToks γB.wb wbInit)) b D tg ∗
    bootMetaAt γ' γB Pn b (rsbBe b) ∗
    -- (claim tie step 4) the apply thread's half of the new backend's claim ghost, at `D`'s claim
    dghostVar γ'.ph.ck (DFrac.own (1 : Qp).half) (claimOfP Pn D))

theorem recSnapNew_eq (γ' : ApplyNames) (γB : BNames) (Pn : BParams) (W Pk : BNames → IProp GF) (b : Loc)
    (D : Data) : recSnapNew (GF := GF) γ' γB Pn W Pk b D = recSnapNewM γ' γB Pn W Pk b D none := rfl

/-- (bootstrap restart S6, 2026-12-03, P2: `notes/bootstrap-restart-s6.md`) **`ValidSnapshotEntries(lg, dir)` on a
restart's files of the form `Fw`**, the hypothesis of `recoverSnapshot.wp_proofAt`: the share back, and an error with
the files back, or the pairs returned (at least one) whose newest is `σ`'s base pair with the files back, or (only when
`nt` is false: the files maybe torn) a pair `s` above `σ`'s base index with the files torn (`walFilesTorn`) and the
revival's token `Tk s.1`, or `s.1` at or below the opened backend's stored index (`γA.m0.1`). Its inputs: the
persistent `Ph dd` (at the data directory `dd` whose WAL directory the area is, when `nt` is false) and the opened
backend's meta reads when it exists (`bootMetaAt`, which a torn instance needs: `beExist`). Its two instances:
`specFilesAt_R` (`nt`, `walFilesR`, from `specFilesR`) and `specFilesAt_T` (not `nt`, `walFilesRT`, the member's
snapshot directory's handle and `snapSaved`, from the server's `?` law `wal.ValidSnapshotEntries.tornLaw`,
`ValidSnapshotEntriesTorn.lean`). (R14, 2026-12-06, ledger "`specRestartAtM`, `recoverSnapshot.specAtM`,
`specFilesAt`: the files form at the open's frame"; G-R13a) The files at a form `Fw Q` indexed by a frame `Q` held
beside them and given back (in crash mode, the open's frame holding code's witness, which the lent rows are opened
with), the torn outcome at a form `FwT` (the plain instances: `Fw := fun _ => Fw'`, `FwT := walFilesTorn`). -/
abbrev wal.ValidSnapshotEntries.specFilesAt (nt : Bool)
    (Fw : IProp GF → WalA GF → w64 → w64 → StorContents → WalHist → IProp GF)
    (FwT : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF) : Prop :=
  ∀ [go.BasicIntoValInj] (lg : Loc) (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp)
    (dd : GoString) (beExist : Bool) (γA : ApplyNames) (γB : BNames) (P : BParams) (bl : Loc)
    (be : GoInterface) (Q : IProp GF),
  (nt = false → beExist = true ∧ a.dir = srvWalDirOf dd) →
  WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      Fw Q a id cid σ Hs ∗ Q ∗ walAreaHeld a qp ∗ □ Ph dd ∗
      (if beExist then bootMetaAt γA γB P bl be else iprop(True)) }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #(a.dir)))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
      walAreaHeld a qp ∗ Q ∗
      ((⌜err ≠ GoInterface.nil⌝ ∗ Fw Q a id cid σ Hs) ∨
       ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗ ⌜snaps ≠ []⌝ ∗
         ((⌜walNewestPair snaps = some (basePair σ)⌝ ∗ Fw Q a id cid σ Hs) ∨
          ∃ s : w64 × w64, ⌜nt = false ∧ walNewestPair snaps = some s ∧ uint.Z σ.base.index' < uint.Z s.1⌝ ∗
            FwT a id cid σ Hs ∗ (Tk s.1 ∨ ⌜uint.Z s.1 ≤ uint.Z γA.m0.1⌝))) }}

/-- `recoverSnapshot(cfg, be, beExist, beHooks, ci)` on a restart's files of the form `Fw` (bootstrap restart S6,
2026-12-03, P2: `notes/bootstrap-restart-s6.md`, "Plan after the correction"): see the file header, and below for what
the form adds. Its mode family `recoverSnapshot.specAtM` (below) has `recoverSnapshot.spec` as its instance at the files not torn (`walFilesR`), `recoverSnapshot.specT` at the
crash contract's files, maybe torn (`walFilesRT`). Premises: the data directory's length (`RecoverSnapshotBackend`'s);
the WAL area `a` the configuration's dedicated WAL directory, named `wal` in its root (`ValidSnapshotEntries`'s); a
boot-window state; no backend file (`!beExist`) only at index `0`; **`storage.snapOpensOk`** (named: the snapshot
directory reads, the rename and the old database's close succeed), when the recovery is taken (`γA.m0.1` below the
base index; bootstrap restart S5, 2026-12-03: until then unconditional); (S6) when the files may be torn (`nt` false):
a backend file (`beExist`: `ValidSnapshotEntries`' torn law reads the opened backend's meta keys), the member's WAL
directory, and `storage.snapOpensOk` (a revival's recovery); the recovery's physical names at the files' base index.
(bootstrap restart S4-A, 2026-12-02) The protocol in the boot (`bootTok γA`, given back), and a way to take the old
backend's batch-lock half of its mirror out of its lock resource `Pk0` (the server's `batchLockInv` holds it): the
recovery's `ci.SetBackend` is a boot swap (`ci_swap_bootR`), which makes the old names dead with it, so the old
backend's stopped view comes back without `Pk0` (until 2026-12-02 `W0`, the write invariant, which in the server holds
no mirror half: `isBackend`'s `W` is the store's `mvccW`, its `Pk` the batch lock's).

(S6) **The revival** (`nt` false): `ValidSnapshotEntries`' torn law may give a newest pair `p` above the files' base
index; when `p.1` is above the opened backend's index too, `RecoverSnapshotBackend` recovers at `p`, from the
`.snap.db` of index `p.1` (`Tk p.1`: the directory saved it). The caller's revival wand, given `Tk p.1`, the held
resource `Rh` and a later credit, makes the recovery's resources at `p` under an update that may use the crash token
(`|NC={⊤}=>`: the take of the file, `snapDir_take`, and the new backend's ghost names), run before
`RecoverSnapshotBackend` (whose own wand is not an update). Its persistent input `Ph cfg.DataDir'` is the torn law's
(the directory's handle).

The post: the area's share back, the boot token back, and
* `ValidSnapshotEntries`' error (`nil`, the old backend, everything else back; the files back, or torn when `nt` is
  false: the torn law's success case with an error);
* or the files back and the snapshot `sn` built at `basePair σ` (its conf state the record's, cloned) with the skip or
  the recovery. (2026-12-02, the coordinator's decision) The snapshot is owned at its wire content (`ownSnapCC`): no
  data, the metadata's index and term set, its conf state the clone's, whose unknown fields are the record's
  (`proto.CloneWalCs.spec`); until then `ownSnapM`, which admits none. (S4-A, 2026-12-02, the recovery wand's leak) A
  held resource `Rh` beside the wand, which the wand takes on the recovery and the error and skip posts return: what
  the caller lends the recovery (the boot backend's whole open token and stop resources, which `Close` takes) comes
  back where the recovery does not happen, for the deferred `Close` of an error and the kept backend of a skip;
* or (S6, only when `nt` is false) the files torn and the snapshot built at a pair `p` above the base index, with the
  skip (`p.1` at most the old backend's index: `Rh` back) or the recovery at `p` (the revival's names, existential). -/
abbrev recoverSnapshot.specAt (nt : Bool)
    (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] [go.BasicIntoValInj]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk cil : Loc) (beExist : Bool)
    (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp)
    (CP : w64 → w64 → w64 → IProp GF) (γA : ApplyNames) (s : ApplyState) (rt : w64)
    (γo : BNames) (Po : BParams)
    (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (cl : Cluster) (π0 : ApplyPhys) (Pn : BParams) (D : Data) (W : BNames → IProp GF) (γd : DBNames)
    (R' Kr Rh : IProp GF) (Lk : TLink GF) (Ir : BNames → IProp GF) (Qm : BNames → w64 → IProp GF),
  cfg.DataDir'.length < 2 ^ 60 →
  a.dir = cfg.DedicatedWALDir' → a.dir ≠ [] →
  WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
  bootWinSt γA s →
  (beExist = false → γA.m0.1 = W64 0) →
  -- (bootstrap restart S5, 2026-12-03, G5) only for the recovery: until then unconditional
  (uint.Z γA.m0.1 < uint.Z σ.base.index' → storage.snapOpensOk) →
  -- (S6) the files maybe torn: a backend file, the member's WAL directory, the revival's open
  (nt = false → beExist = true ∧ a.dir = srvWalDirOf cfg.DataDir' ∧ storage.snapOpensOk) →
  π0.m0.1 = σ.base.index' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      Fw a id cid σ Hs ∗ walAreaHeld a qp ∗
      isCI cil γA.ci CP ∗ inv applyN (consInv γA TRow.triv Lk) ∗ applyThread γA s ∗ ciOwner cil (rsbBe bo) ∗
      ciRaftTerm γA.ci rt ∗ bootTok γA ∗ □ (Pk0 -∗ ∃ x : w64, ghostVar γA.mt (1 : Qp).half x) ∗
      (⌜γA.m0.1 = W64 0⌝ ∨ □ CP γA.m0.1 γA.m0.2 rt) ∗
      (if beExist then iprop(metaSlot γo Po bo ∗ bootMetaAt γA γo Po bo (rsbBe bo)) else iprop(True)) ∗ Rh ∗
      (⌜uint.Z γA.m0.1 < uint.Z σ.base.index'⌝ -∗
        (if beExist then metaSlot γo Po bo else iprop(True)) -∗ Rh -∗
        ∀ md : SnapshotMetadataM, ⌜md.Index' = σ.base.index'⌝ -∗
          recSnapPre cfg bo hk md γo P0 W0 Pk0 X Y t cl γA π0 Pn D W γd R' CP rt Kr Ir Qm) ∗
      -- (S6) the torn law's input, and the revival: the recovery's resources at a torn pair `p`, made before the
      -- recovery
      □ Ph cfg.DataDir' ∗
      (∀ (p : w64 × w64) (md : SnapshotMetadataM),
        ⌜md.Index' = p.1 ∧ uint.Z γA.m0.1 < uint.Z p.1 ∧ uint.Z σ.base.index' < uint.Z p.1⌝ -∗
        Tk p.1 -∗ Rh -∗ £ 1 -∗
        |NC={⊤}=> ∃ (π1 : ApplyPhys) (D1 : Data) (W1 : BNames → IProp GF) (γd1 : DBNames)
          (R1 K1 : IProp GF), ⌜π1.m0.1 = p.1⌝ ∗
          ((if beExist then metaSlot γo Po bo else iprop(True)) -∗
            recSnapPre cfg bo hk md γo P0 W0 Pk0 X Y t cl γA π1 Pn D1 W1 γd1 R1 CP rt K1)) }}
    (App (App (App (App (App (Val (@! recoverSnapshot)) (Val #cfg)) (Val #(rsbBe bo))) (Val #beExist))
      (Val #hk)) (Val #(ciIface cil)))
  {{ (sn : Loc) (be err : GoInterface), RET (PairV (PairV #sn #be) #err);
      walAreaHeld a qp ∗ bootTok γA ∗
      ((⌜err ≠ GoInterface.nil ∧ sn = null ∧ be = rsbBe bo⌝ ∗
          (Fw a id cid σ Hs ∨ ⌜nt = false⌝ ∗ walFilesTorn a id cid σ Hs) ∗
          applyThread γA s ∗ ciOwner cil (rsbBe bo) ∗ ciRaftTerm γA.ci rt ∗
          (if beExist then metaSlot γo Po bo else iprop(True)) ∗ Rh ∗
          (⌜uint.Z γA.m0.1 < uint.Z σ.base.index'⌝ -∗
            (if beExist then metaSlot γo Po bo else iprop(True)) -∗ Rh -∗
            ∀ md : SnapshotMetadataM, ⌜md.Index' = σ.base.index'⌝ -∗
              recSnapPre cfg bo hk md γo P0 W0 Pk0 X Y t cl γA π0 Pn D W γd R' CP rt Kr Ir Qm)) ∨
       (⌜err = GoInterface.nil⌝ ∗ Fw a id cid σ Hs ∗
          (∃ co : Option CSC, ownSnapCC sn (DFrac.own 1)
            ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩) ∗
          ((⌜uint.Z σ.base.index' ≤ uint.Z γA.m0.1 ∧ be = rsbBe bo⌝ ∗
              applyThread γA { s with k := γA.m0.1 } ∗ ciOwner cil (rsbBe bo) ∗ ciRaftTerm γA.ci rt ∗
              (if beExist then metaSlot γo Po bo else iprop(True)) ∗ Rh) ∨
           (⌜uint.Z γA.m0.1 < uint.Z σ.base.index'⌝ ∗ Y ∗ Kr ∗
              (∃ D0 : Data, bStopView γo P0 W0 iprop(True) D0 ∗ bClosedM γo t D0) ∗
              ∃ (b : Loc) (γB : BNames), ⌜be = rsbBe b⌝ ∗
                applyThread (γA.withPh (futPhys π0 γB))
                  ⟨if beExist then π0.m0.1 else W64 0, π0.m0.1, W64 0, false⟩ ∗
                applyRegd (γA.withPh (futPhys π0 γB)) ∗ ciOwner cil (rsbBe b) ∗ ciRaftTerm γA.ci rt ∗
                recSnapNew (γA.withPh (futPhys π0 γB)) γB Pn W
                  (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB Pn (Ir γB) (Qm γB)))
                  b D ∗
                hooksAt b (interface.mkOk (go.GoType.PointerType
                  go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
                bPath γB.db (config.backendPathOf cfg.DataDir') ∗ R' ∗
                bFile γB (config.backendPathOf cfg.DataDir') ∗
                renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index')
                  (config.backendPathOf cfg.DataDir')))) ∨
       (⌜err = GoInterface.nil ∧ nt = false⌝ ∗ walFilesTorn a id cid σ Hs ∗
          ∃ p : w64 × w64, ⌜uint.Z σ.base.index' < uint.Z p.1⌝ ∗
          (∃ co : Option CSC, ownSnapCC sn (DFrac.own 1) ⟨none, some ⟨co, some p.1, some p.2, []⟩, []⟩) ∗
          ((⌜uint.Z p.1 ≤ uint.Z γA.m0.1 ∧ be = rsbBe bo⌝ ∗
              applyThread γA { s with k := γA.m0.1 } ∗ ciOwner cil (rsbBe bo) ∗ ciRaftTerm γA.ci rt ∗
              (if beExist then metaSlot γo Po bo else iprop(True)) ∗ Rh) ∨
           (⌜uint.Z γA.m0.1 < uint.Z p.1⌝ ∗
              ∃ (π1 : ApplyPhys) (D1 : Data) (W1 : BNames → IProp GF) (γd1 : DBNames)
                (R1 K1 : IProp GF), ⌜π1.m0.1 = p.1⌝ ∗ Y ∗ K1 ∗
              (∃ D0 : Data, bStopView γo P0 W0 iprop(True) D0 ∗ bClosedM γo t D0) ∗
              ∃ (b : Loc) (γB : BNames), ⌜be = rsbBe b⌝ ∗
                applyThread (γA.withPh (futPhys π1 γB))
                  ⟨if beExist then π1.m0.1 else W64 0, π1.m0.1, W64 0, false⟩ ∗
                applyRegd (γA.withPh (futPhys π1 γB)) ∗ ciOwner cil (rsbBe b) ∗ ciRaftTerm γA.ci rt ∗
                recSnapNew (γA.withPh (futPhys π1 γB)) γB Pn W1
                  (fun γB => batchLockInv (γA.withPh (futPhys π1 γB)) (metaTMR cl (futPhys π1 γB) γB Pn))
                  b D1 ∗
                hooksAt b (interface.mkOk (go.GoType.PointerType
                  go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
                bPath γB.db (config.backendPathOf cfg.DataDir') ∗ R1 ∗
                bFile γB (config.backendPathOf cfg.DataDir') ∗
                renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') p.1)
                  (config.backendPathOf cfg.DataDir'))))) }}

/-- (B4-R R4 task 4, 2026-12-05, ledger "`recoverSnapshot.specAtM`") **`recoverSnapshot` with the recovery's open in any
mode**: `recoverSnapshot.specAt` with `RecoverSnapshotBackend.spec`'s mode family ((M1), coordinator-E #50 7447471832):
the recovery wand gives `recSnapPreM` at the caller's `c2 s2 bm Qc Qr` (the backend path's claim at code's fraction
`c2` with the rows' share `s2`, the open in the mode `bm is` of the renamed inode `is`, its frame `Qc`, the rename's
update output `Qr`), the revival wand at the revival's mode for its pair `p` and the data `D1` it makes (`bmR p D1`,
`QcR p`, `QrR p D1`); the recovery posts carry the renamed inode (`∃ is`), the new backend's tag `(bm is).tagOf`
(`recSnapNewM`) and the open's output `openOutM … (bm is)` in place of `bPath γB.db`. Everything else is
`specAt`'s word for word. `recoverSnapshot.specAt` is its plain instance (`recoverSnapshot.specAt_of_M`). For the
crash-mode restart arm (the keep slot's `.recover`, `crashK.srvRecLent`). (R14, 2026-12-06, ledger "`specRestartAtM`,
`recoverSnapshot.specAtM`, `specFilesAt`: the files form at the open's frame"; G-R13a) The files at a form `Fw Q`
indexed by a frame `Q` that the held resource `Rh` lends `ValidSnapshotEntries` (`Rh -∗ Q ∗ (Q -∗ Rh)`, used once,
before the wands need `Rh`); the torn outcome at a form `FwT`. Its plain instances take `Fw := fun _ => Fw'`,
`FwT := walFilesTorn`. (M′, #92 H7-restcrash 2026-12-09, ledger "M′") The recovery's and the revival's bundles at the
snapshot file's token at code's fraction `c1` (`recSnapPreM … c1 s1 F …`): the recovery's at the binders `c1 s1 F`
(`fracRest c1 s1`, as `c2 s2`), the revival's chosen with its bundle (`∃ c1R s1R FR, ⌜… ∧ fracRest c1R s1R⌝`: the bundle
holds both the token and the update that adds the share `s1`). -/
abbrev recoverSnapshot.specAtM (nt : Bool)
    (Fw : IProp GF → WalA GF → w64 → w64 → StorContents → WalHist → IProp GF)
    (FwT : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] [go.BasicIntoValInj]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk cil : Loc) (beExist : Bool)
    (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp)
    (CP : w64 → w64 → w64 → IProp GF) (γA : ApplyNames) (s : ApplyState) (rt : w64)
    (γo : BNames) (Po : BParams)
    (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (cl : Cluster) (π0 : ApplyPhys) (Pn : BParams) (D : Data) (W : BNames → IProp GF) (γd : DBNames)
    (R' Kr Rh : IProp GF) (Lk : TLink GF) (Ir : BNames → IProp GF) (Qm : BNames → w64 → IProp GF)
    -- (R14, G-R13a) the frame the files are read through, lent by `Rh`
    (Q : IProp GF)
    -- ((M1)) the recovery's open mode: code's fraction and the rows' share of the backend path's claim, the mode family
    -- over the renamed inode, the open's crash frame and the rename's update output; the revival's as functions of
    -- its pair and data; (M′) the recovery's snapshot file token at code's fraction `c1`, the caller's share `s1`
    (c1 : Qp) (s1 : Option Qp) (F : Fs.Ino → IProp GF)
    (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BModeF HasLC.hasLC GF) (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Qr : Fs.Ino → IProp GF)
    (bmR : w64 × w64 → Data → Fs.Ino → BModeF HasLC.hasLC GF) (QcR QoR : w64 × w64 → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (QrR : w64 × w64 → Data → Fs.Ino → IProp GF)
    -- (T+B1) the caller's tie on the old backend's closed data, at the snapshot index `j`
    (Tie : w64 → Data → Prop),
  cfg.DataDir'.length < 2 ^ 60 →
  a.dir = cfg.DedicatedWALDir' → a.dir ≠ [] →
  WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
  bootWinSt γA s →
  (beExist = false → γA.m0.1 = W64 0) →
  -- (bootstrap restart S5, 2026-12-03, G5) only for the recovery: until then unconditional
  (uint.Z γA.m0.1 < uint.Z σ.base.index' → storage.snapOpensOk) →
  -- (S6) the files maybe torn: a backend file, the member's WAL directory, the revival's open
  (nt = false → beExist = true ∧ a.dir = srvWalDirOf cfg.DataDir' ∧ storage.snapOpensOk) →
  π0.m0.1 = σ.base.index' →
  -- (M′) code's fraction `c1` of the recovery's snapshot file claim, the caller's share `s1`
  fracRest c1 s1 →
  -- ((M1)) code's fraction `c2` of the backend path's claim, the rows' share `s2` (`RecoverSnapshotBackend.spec`'s)
  fracRest c2 s2 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      Fw Q a id cid σ Hs ∗ walAreaHeld a qp ∗
      isCI cil γA.ci CP ∗ inv applyN (consInv γA TRow.triv Lk) ∗ applyThread γA s ∗ ciOwner cil (rsbBe bo) ∗
      ciRaftTerm γA.ci rt ∗ bootTok γA ∗ □ (Pk0 -∗ ∃ x : w64, ghostVar γA.mt (1 : Qp).half x) ∗
      (⌜γA.m0.1 = W64 0⌝ ∨ □ CP γA.m0.1 γA.m0.2 rt) ∗
      (if beExist then iprop(metaSlot γo Po bo ∗ bootMetaAt γA γo Po bo (rsbBe bo)) else iprop(True)) ∗ Rh ∗
      (Rh -∗ Q ∗ (Q -∗ Rh)) ∗
      (⌜uint.Z γA.m0.1 < uint.Z σ.base.index'⌝ -∗
        (if beExist then metaSlot γo Po bo else iprop(True)) -∗ Rh -∗
        ∀ md : SnapshotMetadataM, ⌜md.Index' = σ.base.index'⌝ -∗
          recSnapPreM cfg bo hk md γo P0 W0 Pk0 X Y t cl γA π0 Pn D W γd R' CP rt Kr c1 s1 F c2 s2 bm Qc Qo Qr Ir Qm
            (Tie md.Index')) ∗
      -- (S6) the torn law's input, and the revival: the recovery's resources at a torn pair `p`, made before the
      -- recovery
      □ Ph cfg.DataDir' ∗
      (∀ (p : w64 × w64) (md : SnapshotMetadataM),
        ⌜md.Index' = p.1 ∧ uint.Z γA.m0.1 < uint.Z p.1 ∧ uint.Z σ.base.index' < uint.Z p.1⌝ -∗
        Tk p.1 -∗ Rh -∗ £ 1 -∗
        |NC={⊤}=> ∃ (π1 : ApplyPhys) (D1 : Data) (W1 : BNames → IProp GF) (γd1 : DBNames)
          (R1 K1 : IProp GF) (c1R : Qp) (s1R : Option Qp) (FR : Fs.Ino → IProp GF), ⌜π1.m0.1 = p.1 ∧ fracRest c1R s1R⌝ ∗
          ((if beExist then metaSlot γo Po bo else iprop(True)) -∗
            recSnapPreM cfg bo hk md γo P0 W0 Pk0 X Y t cl γA π1 Pn D1 W1 γd1 R1 CP rt K1 c1R s1R FR c2 s2 (bmR p D1) (QcR p)
              (QoR p) (QrR p D1) (fun _ => iprop(True)) (fun _ _ => iprop(True)) (Tie md.Index'))) ∗
      -- (T+B1) the caller's tie law: at the old backend's stopped view of any data `D0`, the apply thread's state
      -- lent, when the snapshot index `j` is above the opened index (the recovery branch's comparison)
      □ (∀ (j : w64) (D0 : Data), ⌜uint.Z γA.m0.1 < uint.Z j⌝ -∗
          bStopView γo P0 W0 Pk0 D0 ∗ applyThread γA s ={⊤}=∗
          bStopView γo P0 W0 Pk0 D0 ∗ applyThread γA s ∗ ⌜Tie j D0⌝) }}
    (App (App (App (App (App (Val (@! recoverSnapshot)) (Val #cfg)) (Val #(rsbBe bo))) (Val #beExist))
      (Val #hk)) (Val #(ciIface cil)))
  {{ (sn : Loc) (be err : GoInterface), RET (PairV (PairV #sn #be) #err);
      walAreaHeld a qp ∗ bootTok γA ∗
      ((⌜err ≠ GoInterface.nil ∧ sn = null ∧ be = rsbBe bo⌝ ∗
          (Fw Q a id cid σ Hs ∨ ⌜nt = false⌝ ∗ FwT a id cid σ Hs) ∗
          applyThread γA s ∗ ciOwner cil (rsbBe bo) ∗ ciRaftTerm γA.ci rt ∗
          (if beExist then metaSlot γo Po bo else iprop(True)) ∗ Rh ∗
          (⌜uint.Z γA.m0.1 < uint.Z σ.base.index'⌝ -∗
            (if beExist then metaSlot γo Po bo else iprop(True)) -∗ Rh -∗
            ∀ md : SnapshotMetadataM, ⌜md.Index' = σ.base.index'⌝ -∗
              recSnapPreM cfg bo hk md γo P0 W0 Pk0 X Y t cl γA π0 Pn D W γd R' CP rt Kr c1 s1 F c2 s2 bm Qc Qo Qr Ir Qm
            (Tie md.Index'))) ∨
       (⌜err = GoInterface.nil⌝ ∗ Fw Q a id cid σ Hs ∗
          (∃ co : Option CSC, ownSnapCC sn (DFrac.own 1)
            ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩) ∗
          ((⌜uint.Z σ.base.index' ≤ uint.Z γA.m0.1 ∧ be = rsbBe bo⌝ ∗
              applyThread γA { s with k := γA.m0.1 } ∗ ciOwner cil (rsbBe bo) ∗ ciRaftTerm γA.ci rt ∗
              (if beExist then metaSlot γo Po bo else iprop(True)) ∗ Rh) ∨
           (⌜uint.Z γA.m0.1 < uint.Z σ.base.index'⌝ ∗ Y ∗ Kr ∗
              (∃ D0 : Data, bStopView γo P0 W0 iprop(True) D0 ∗ bClosedM γo t D0) ∗
              ∃ (is : Fs.Ino) (b : Loc) (γB : BNames) (i0 : Fs.Ino), ⌜be = rsbBe b⌝ ∗
                applyThread (γA.withPh (futPhys π0 γB))
                  ⟨if beExist then π0.m0.1 else W64 0, π0.m0.1, W64 0, false⟩ ∗
                applyRegd (γA.withPh (futPhys π0 γB)) ∗ ciOwner cil (rsbBe b) ∗ ciRaftTerm γA.ci rt ∗
                recSnapNewM (γA.withPh (futPhys π0 γB)) γB Pn W
                  (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB Pn (Ir γB) (Qm γB)))
                  b D ((bm is).at i0).tagOf ∗
                hooksAt b (interface.mkOk (go.GoType.PointerType
                  go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
                openOutM (config.backendPathOf cfg.DataDir') γB Pn W
                  (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB Pn (Ir γB) (Qm γB)))
                  cfg.UnsafeNoFsync' Qo i0 (bm is) ∗ R' ∗
                bFile γB (config.backendPathOf cfg.DataDir') ∗
                renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index')
                  (config.backendPathOf cfg.DataDir')))) ∨
       (⌜err = GoInterface.nil ∧ nt = false⌝ ∗ FwT a id cid σ Hs ∗
          ∃ p : w64 × w64, ⌜uint.Z σ.base.index' < uint.Z p.1⌝ ∗
          (∃ co : Option CSC, ownSnapCC sn (DFrac.own 1) ⟨none, some ⟨co, some p.1, some p.2, []⟩, []⟩) ∗
          ((⌜uint.Z p.1 ≤ uint.Z γA.m0.1 ∧ be = rsbBe bo⌝ ∗
              applyThread γA { s with k := γA.m0.1 } ∗ ciOwner cil (rsbBe bo) ∗ ciRaftTerm γA.ci rt ∗
              (if beExist then metaSlot γo Po bo else iprop(True)) ∗ Rh) ∨
           (⌜uint.Z γA.m0.1 < uint.Z p.1⌝ ∗
              ∃ (π1 : ApplyPhys) (D1 : Data) (W1 : BNames → IProp GF) (γd1 : DBNames)
                (R1 K1 : IProp GF), ⌜π1.m0.1 = p.1⌝ ∗ Y ∗ K1 ∗
              (∃ D0 : Data, bStopView γo P0 W0 iprop(True) D0 ∗ bClosedM γo t D0) ∗
              ∃ (is : Fs.Ino) (b : Loc) (γB : BNames) (i0 : Fs.Ino), ⌜be = rsbBe b⌝ ∗
                applyThread (γA.withPh (futPhys π1 γB))
                  ⟨if beExist then π1.m0.1 else W64 0, π1.m0.1, W64 0, false⟩ ∗
                applyRegd (γA.withPh (futPhys π1 γB)) ∗ ciOwner cil (rsbBe b) ∗ ciRaftTerm γA.ci rt ∗
                recSnapNewM (γA.withPh (futPhys π1 γB)) γB Pn W1
                  (fun γB => batchLockInv (γA.withPh (futPhys π1 γB)) (metaTMR cl (futPhys π1 γB) γB Pn))
                  b D1 ((bmR p D1 is).at i0).tagOf ∗
                hooksAt b (interface.mkOk (go.GoType.PointerType
                  go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
                openOutM (config.backendPathOf cfg.DataDir') γB Pn W1
                  (fun γB => batchLockInv (γA.withPh (futPhys π1 γB)) (metaTMR cl (futPhys π1 γB) γB Pn))
                  cfg.UnsafeNoFsync' (QoR p) i0 (bmR p D1 is) ∗ R1 ∗
                bFile γB (config.backendPathOf cfg.DataDir') ∗
                renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') p.1)
                  (config.backendPathOf cfg.DataDir'))))) }}

/-- **`recoverSnapshot` on a restart's files, nothing purged and not torn** (`walFilesR`): `recoverSnapshot.specAtM`'s
instance (the canonical spec; the torn input and token trivial, so the revival wand is given for free and the post's
torn cases are refuted by `nt`). (B4-R R6, 2026-12-06, ledger "`recoverSnapshot.specM`, `recoverSnapshot.specTM`": the
recovery's open in any mode, `specAtM`'s instance in place of `specAt`'s.) -/
abbrev recoverSnapshot.spec : Prop :=
  recoverSnapshot.specAtM (GF := GF) (hG := hG) true (fun _ => walFilesR) walFilesTorn (fun _ => iprop(True))
    (fun _ => iprop(False))

/-- (S6, P2) **`recoverSnapshot` on the crash contract's files, maybe torn** (`walFilesRT`), for the member's snapshot
directory of names `γd`: the torn input the directory's handle (at the data directory), the revival's token
`snapSaved γd` (`recoverSnapshot.specAtM`'s instance; `wal.ValidSnapshotEntries.tornLaw`'s; B4-R R6, 2026-12-06: the
recovery's open in any mode). -/
abbrev recoverSnapshot.specT : Prop :=
  ∀ (γd : GName) (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF),
    recoverSnapshot.specAtM (GF := GF) (hG := hG) false (fun _ => walFilesRT) walFilesTorn
      (fun dd => snapDirInvB (config.snapDirOf dd) γd img Rm) (snapSaved γd)

/-! ### `recoverSnapshot` at caller's `(Pr, Hk)` and without `nt = false → beExist = true` (Track (ii), 2026-12-13) -/

/-- (I-B, I-L, Track (ii), 2026-12-13) **`ValidSnapshotEntries` on a restart's files without `nt = false → beExist =
true`**: as `wal.ValidSnapshotEntries.specFilesAt`, except `nt = false` requires only `a.dir = srvWalDirOf dd`, and
when `beExist = false` the precondition provides `⌜γA.m0.1 = W64 0⌝` (in place of `True`). -/
abbrev wal.ValidSnapshotEntries.specFilesAtB (nt : Bool)
    (Fw : IProp GF → WalA GF → w64 → w64 → StorContents → WalHist → IProp GF)
    (FwT : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF) : Prop :=
  ∀ [go.BasicIntoValInj] (lg : Loc) (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp)
    (dd : GoString) (beExist : Bool) (γA : ApplyNames) (γB : BNames) (P : BParams) (bl : Loc)
    (be : GoInterface) (Q : IProp GF),
  (nt = false → a.dir = srvWalDirOf dd) →
  WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      Fw Q a id cid σ Hs ∗ Q ∗ walAreaHeld a qp ∗ □ Ph dd ∗
      (if beExist then bootMetaAt γA γB P bl be else iprop(⌜γA.m0.1 = W64 0⌝)) }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #(a.dir)))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
      walAreaHeld a qp ∗ Q ∗
      ((⌜err ≠ GoInterface.nil⌝ ∗ Fw Q a id cid σ Hs) ∨
       ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗ ⌜snaps ≠ []⌝ ∗
         ((⌜walNewestPair snaps = some (basePair σ)⌝ ∗ Fw Q a id cid σ Hs) ∨
          ∃ s : w64 × w64, ⌜nt = false ∧ walNewestPair snaps = some s ∧ uint.Z σ.base.index' < uint.Z s.1⌝ ∗
            FwT a id cid σ Hs ∗ (Tk s.1 ∨ ⌜uint.Z s.1 ≤ uint.Z γA.m0.1⌝))) }}

/-- (I-B, I-L, Track (ii), 2026-12-13) **`recSnapPreM` at the old backend's `Pr0` and the new backend's `(Pr, Hk)`**:
`rsbRecPreMQPr` with `snapOpenKR` at `Pr`. `recSnapPreM` gives it at the trivial ones (`recSnapPreM_Pr`). -/
def recSnapPreMPr (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk : Loc) (md : SnapshotMetadataM)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (Pn : BParams) (D : Data) (W : BNames → IProp GF)
    (γd : DBNames) (R' : IProp GF) (CP : w64 → w64 → w64 → IProp GF) (rt : w64) (Kr : IProp GF)
    (c1 : Qp) (s1 : Option Qp) (F : Fs.Ino → IProp GF)
    (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Qr : Fs.Ino → IProp GF) (Ir : BNames → IProp GF := fun _ => iprop(True))
    (Qm : BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Tie : Data → Prop := fun _ => True)
    (Pr0 : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(rsbRecPreMQPr cfg bo hk md γo P0 W0 Pk0 X Y t Pn D W
      (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB Pn (Ir γB) (Qm γB)))
      (snapOpenKR cl γA π0 Pn D Ir Qm Pr) γd R' c1 s1 F c2 s2 bm Qc Qo Qr Tie Pr0 Pr Hk ∗
    ghostVar π0.mt (1 : Qp).half π0.m0.1 ∗ dghostVar π0.wr (DFrac.own 1) false ∗ lsOwn π0 ∗
    □ (bootIdx γA.reg γA.dn π0.m0.1 -∗ ⌜π0.m0.1 = W64 0⌝ ∨ □ CP π0.m0.1 π0.m0.2 rt) ∗ Kr)

open Iris.ProofMode in
theorem recSnapPreM_Pr (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk : Loc) (md : SnapshotMetadataM)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (Pn : BParams) (D : Data) (W : BNames → IProp GF)
    (γd : DBNames) (R' : IProp GF) (CP : w64 → w64 → w64 → IProp GF) (rt : w64) (Kr : IProp GF)
    (c1 : Qp) (s1 : Option Qp) (F : Fs.Ino → IProp GF)
    (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Qr : Fs.Ino → IProp GF) (Ir : BNames → IProp GF) (Qm : BNames → w64 → IProp GF) (Tie : Data → Prop) :
    recSnapPreM (GF := GF) cfg bo hk md γo P0 W0 Pk0 X Y t cl γA π0 Pn D W γd R' CP rt Kr
        c1 s1 F c2 s2 bm Qc Qo Qr Ir Qm Tie ⊢
      recSnapPreMPr cfg bo hk md γo P0 W0 Pk0 X Y t cl γA π0 Pn D W γd R' CP rt Kr
        c1 s1 F c2 s2 bm Qc Qo Qr Ir Qm Tie (fun _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) := by
  unfold recSnapPreM recSnapPreMPr
  iintro ⟨Hp, Hmt, Hwr, Hls, #Hsp, HKr⟩
  iframe Hmt Hwr Hls Hsp HKr
  rw [snapOpenK_eq_R]
  iapply rsbRecPreMQ_Pr $$ Hp

/-- (I-B, I-L, Track (ii), 2026-12-13) **`recSnapNewM` at the new backend's `(Pr, Hk)`**. `recSnapNewM` is its
instance at `Pr := True, Hk := True` (`recSnapNewM_eq_Pr`). -/
def recSnapNewMPr (γ' : ApplyNames) (γB : BNames) (Pn : BParams) (W Pk : BNames → IProp GF) (b : Loc)
    (D : Data) (tg : Option Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(newPostKM γB Pn W Pk (fun γB => iprop(bOpen γB 1 ∗ ownToks γB.wb wbInit)) b D tg Pr Hk ∗
    bootMetaAt γ' γB Pn b (rsbBe b) ∗
    dghostVar γ'.ph.ck (DFrac.own (1 : Qp).half) (claimOfP Pn D))

theorem recSnapNewM_eq_Pr (γ' : ApplyNames) (γB : BNames) (Pn : BParams) (W Pk : BNames → IProp GF) (b : Loc)
    (D : Data) (tg : Option Fs.Ino) :
    recSnapNewM (GF := GF) γ' γB Pn W Pk b D tg =
      recSnapNewMPr γ' γB Pn W Pk b D tg (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) := rfl

/-- (I-B, I-L, Track (ii), 2026-12-13) **`recoverSnapshot` at caller's `(Pr0, PrR, HkR)` and without `nt = false →
beExist = true`**: generalizes `recoverSnapshot.specAtM` with `Pr0` (old backend), `PrR HkR` (base recovery open),
and existential `(PrRev, HkRev)` satisfying `RevOk` in the revival wand and torn recovery post, and weakens the
`nt = false` premise to `a.dir = srvWalDirOf cfg.DataDir' ∧ storage.snapOpensOk`. `recoverSnapshot.specAtM` is its
corollary (`specAtM_of_Pr`). -/
abbrev recoverSnapshot.specAtMPr (nt : Bool)
    (Fw : IProp GF → WalA GF → w64 → w64 → StorContents → WalHist → IProp GF)
    (FwT : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] [go.BasicIntoValInj]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk cil : Loc) (beExist : Bool)
    (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp)
    (CP : w64 → w64 → w64 → IProp GF) (γA : ApplyNames) (s : ApplyState) (rt : w64)
    (γo : BNames) (Po : BParams)
    (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (cl : Cluster) (π0 : ApplyPhys) (Pn : BParams) (D : Data) (W : BNames → IProp GF) (γd : DBNames)
    (R' Kr Rh : IProp GF) (Lk : TLink GF) (Ir : BNames → IProp GF) (Qm : BNames → w64 → IProp GF)
    (Q : IProp GF)
    (c1 : Qp) (s1 : Option Qp) (F : Fs.Ino → IProp GF)
    (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Qr : Fs.Ino → IProp GF)
    (bmR : w64 × w64 → Data → Fs.Ino → BModeF HasLC.hasLC GF)
    (QcR QoR : w64 × w64 → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (QrR : w64 × w64 → Data → Fs.Ino → IProp GF)
    (Tie : w64 → Data → Prop)
    (Pr0 : GMap GoString BktData → IProp GF)
    (PrR : BNames → GMap GoString BktData → IProp GF) (HkR : BNames → Data → IProp GF)
    (RevOk : (BNames → GMap GoString BktData → IProp GF) → (BNames → Data → IProp GF) → Prop),
  cfg.DataDir'.length < 2 ^ 60 →
  a.dir = cfg.DedicatedWALDir' → a.dir ≠ [] →
  WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
  bootWinSt γA s →
  (beExist = false → γA.m0.1 = W64 0) →
  (uint.Z γA.m0.1 < uint.Z σ.base.index' → storage.snapOpensOk) →
  (nt = false → a.dir = srvWalDirOf cfg.DataDir' ∧ storage.snapOpensOk) →
  π0.m0.1 = σ.base.index' →
  fracRest c1 s1 →
  fracRest c2 s2 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      Fw Q a id cid σ Hs ∗ walAreaHeld a qp ∗
      isCI cil γA.ci CP ∗ inv applyN (consInv γA TRow.triv Lk) ∗ applyThread γA s ∗ ciOwner cil (rsbBe bo) ∗
      ciRaftTerm γA.ci rt ∗ bootTok γA ∗ □ (Pk0 -∗ ∃ x : w64, ghostVar γA.mt (1 : Qp).half x) ∗
      (⌜γA.m0.1 = W64 0⌝ ∨ □ CP γA.m0.1 γA.m0.2 rt) ∗
      (if beExist then iprop(metaSlot γo Po bo ∗ bootMetaAt γA γo Po bo (rsbBe bo)) else iprop(True)) ∗ Rh ∗
      (Rh -∗ Q ∗ (Q -∗ Rh)) ∗
      (⌜uint.Z γA.m0.1 < uint.Z σ.base.index'⌝ -∗
        (if beExist then metaSlot γo Po bo else iprop(True)) -∗ Rh -∗
        ∀ md : SnapshotMetadataM, ⌜md.Index' = σ.base.index'⌝ -∗
          recSnapPreMPr cfg bo hk md γo P0 W0 Pk0 X Y t cl γA π0 Pn D W γd R' CP rt Kr c1 s1 F c2 s2 bm Qc Qo Qr Ir Qm
            (Tie md.Index') Pr0 PrR HkR) ∗
      □ Ph cfg.DataDir' ∗
      (∀ (p : w64 × w64) (md : SnapshotMetadataM),
        ⌜md.Index' = p.1 ∧ uint.Z γA.m0.1 < uint.Z p.1 ∧ uint.Z σ.base.index' < uint.Z p.1⌝ -∗
        Tk p.1 -∗ Rh -∗ £ 1 -∗
        |NC={⊤}=> ∃ (π1 : ApplyPhys) (D1 : Data) (W1 : BNames → IProp GF) (γd1 : DBNames)
          (R1 K1 : IProp GF) (c1R : Qp) (s1R : Option Qp) (FR : Fs.Ino → IProp GF)
          (PrRev : BNames → GMap GoString BktData → IProp GF) (HkRev : BNames → Data → IProp GF),
          ⌜π1.m0.1 = p.1 ∧ fracRest c1R s1R ∧ RevOk PrRev HkRev⌝ ∗
          ((if beExist then metaSlot γo Po bo else iprop(True)) -∗
            recSnapPreMPr cfg bo hk md γo P0 W0 Pk0 X Y t cl γA π1 Pn D1 W1 γd1 R1 CP rt K1 c1R s1R FR c2 s2
              (bmR p D1) (QcR p) (QoR p) (QrR p D1) (fun _ => iprop(True)) (fun _ _ => iprop(True))
              (Tie md.Index') Pr0 PrRev HkRev)) ∗
      □ (∀ (j : w64) (D0 : Data), ⌜uint.Z γA.m0.1 < uint.Z j⌝ -∗
          bStopView γo P0 W0 Pk0 D0 ∗ applyThread γA s ={⊤}=∗
          bStopView γo P0 W0 Pk0 D0 ∗ applyThread γA s ∗ ⌜Tie j D0⌝) }}
    (App (App (App (App (App (Val (@! recoverSnapshot)) (Val #cfg)) (Val #(rsbBe bo))) (Val #beExist))
      (Val #hk)) (Val #(ciIface cil)))
  {{ (sn : Loc) (be err : GoInterface), RET (PairV (PairV #sn #be) #err);
      walAreaHeld a qp ∗ bootTok γA ∗
      ((⌜err ≠ GoInterface.nil ∧ sn = null ∧ be = rsbBe bo⌝ ∗
          (Fw Q a id cid σ Hs ∨ ⌜nt = false⌝ ∗ FwT a id cid σ Hs) ∗
          applyThread γA s ∗ ciOwner cil (rsbBe bo) ∗ ciRaftTerm γA.ci rt ∗
          (if beExist then metaSlot γo Po bo else iprop(True)) ∗ Rh ∗
          (⌜uint.Z γA.m0.1 < uint.Z σ.base.index'⌝ -∗
            (if beExist then metaSlot γo Po bo else iprop(True)) -∗ Rh -∗
            ∀ md : SnapshotMetadataM, ⌜md.Index' = σ.base.index'⌝ -∗
              recSnapPreMPr cfg bo hk md γo P0 W0 Pk0 X Y t cl γA π0 Pn D W γd R' CP rt Kr c1 s1 F c2 s2 bm Qc Qo Qr
                Ir Qm (Tie md.Index') Pr0 PrR HkR)) ∨
       (⌜err = GoInterface.nil⌝ ∗ Fw Q a id cid σ Hs ∗
          (∃ co : Option CSC, ownSnapCC sn (DFrac.own 1)
            ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩) ∗
          ((⌜uint.Z σ.base.index' ≤ uint.Z γA.m0.1 ∧ be = rsbBe bo⌝ ∗
              applyThread γA { s with k := γA.m0.1 } ∗ ciOwner cil (rsbBe bo) ∗ ciRaftTerm γA.ci rt ∗
              (if beExist then metaSlot γo Po bo else iprop(True)) ∗ Rh) ∨
           (⌜uint.Z γA.m0.1 < uint.Z σ.base.index'⌝ ∗ Y ∗ Kr ∗
              (∃ D0 : Data, bStopView γo P0 W0 iprop(True) D0 ∗ bClosedM γo t D0) ∗
              ∃ (is : Fs.Ino) (b : Loc) (γB : BNames) (i0 : Fs.Ino), ⌜be = rsbBe b⌝ ∗
                applyThread (γA.withPh (futPhys π0 γB))
                  ⟨if beExist then π0.m0.1 else W64 0, π0.m0.1, W64 0, false⟩ ∗
                applyRegd (γA.withPh (futPhys π0 γB)) ∗ ciOwner cil (rsbBe b) ∗ ciRaftTerm γA.ci rt ∗
                recSnapNewMPr (γA.withPh (futPhys π0 γB)) γB Pn W
                  (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB Pn (Ir γB) (Qm γB)))
                  b D ((bm is).at i0).tagOf PrR HkR ∗
                hooksAt b (interface.mkOk (go.GoType.PointerType
                  go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
                openOutM (config.backendPathOf cfg.DataDir') γB Pn W
                  (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB Pn (Ir γB) (Qm γB)))
                  cfg.UnsafeNoFsync' Qo i0 (bm is) PrR HkR ∗ R' ∗
                bFile γB (config.backendPathOf cfg.DataDir') ∗
                renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index')
                  (config.backendPathOf cfg.DataDir')))) ∨
       (⌜err = GoInterface.nil ∧ nt = false⌝ ∗ FwT a id cid σ Hs ∗
          ∃ p : w64 × w64, ⌜uint.Z σ.base.index' < uint.Z p.1⌝ ∗
          (∃ co : Option CSC, ownSnapCC sn (DFrac.own 1) ⟨none, some ⟨co, some p.1, some p.2, []⟩, []⟩) ∗
          ((⌜uint.Z p.1 ≤ uint.Z γA.m0.1 ∧ be = rsbBe bo⌝ ∗
              applyThread γA { s with k := γA.m0.1 } ∗ ciOwner cil (rsbBe bo) ∗ ciRaftTerm γA.ci rt ∗
              (if beExist then metaSlot γo Po bo else iprop(True)) ∗ Rh) ∨
           (⌜uint.Z γA.m0.1 < uint.Z p.1⌝ ∗
              ∃ (π1 : ApplyPhys) (D1 : Data) (W1 : BNames → IProp GF) (γd1 : DBNames)
                (R1 K1 : IProp GF) (PrRev : BNames → GMap GoString BktData → IProp GF) (HkRev : BNames → Data → IProp GF),
                ⌜π1.m0.1 = p.1 ∧ RevOk PrRev HkRev⌝ ∗ Y ∗ K1 ∗
              (∃ D0 : Data, bStopView γo P0 W0 iprop(True) D0 ∗ bClosedM γo t D0) ∗
              ∃ (is : Fs.Ino) (b : Loc) (γB : BNames) (i0 : Fs.Ino), ⌜be = rsbBe b⌝ ∗
                applyThread (γA.withPh (futPhys π1 γB))
                  ⟨if beExist then π1.m0.1 else W64 0, π1.m0.1, W64 0, false⟩ ∗
                applyRegd (γA.withPh (futPhys π1 γB)) ∗ ciOwner cil (rsbBe b) ∗ ciRaftTerm γA.ci rt ∗
                recSnapNewMPr (γA.withPh (futPhys π1 γB)) γB Pn W1
                  (fun γB => batchLockInv (γA.withPh (futPhys π1 γB)) (metaTMR cl (futPhys π1 γB) γB Pn))
                  b D1 ((bmR p D1 is).at i0).tagOf PrRev HkRev ∗
                hooksAt b (interface.mkOk (go.GoType.PointerType
                  go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
                openOutM (config.backendPathOf cfg.DataDir') γB Pn W1
                  (fun γB => batchLockInv (γA.withPh (futPhys π1 γB)) (metaTMR cl (futPhys π1 γB) γB Pn))
                  cfg.UnsafeNoFsync' (QoR p) i0 (bmR p D1 is) PrRev HkRev ∗ R1 ∗
                bFile γB (config.backendPathOf cfg.DataDir') ∗
                renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') p.1)
                  (config.backendPathOf cfg.DataDir'))))) }}

open Iris.ProofMode in
/-- (I-B, I-L, Track (ii)) **`recoverSnapshot.specAtM` is `specAtMPr`'s corollary** at trivial `Pr0, PrR, HkR` and
`RevOk := (· = True ∧ · = True)`, packing the old recovery wand inside `Rh` so the error arm recovers it unchanged. -/
theorem recoverSnapshot.specAtM_of_Pr (nt : Bool)
    (Fw : IProp GF → WalA GF → w64 → w64 → StorContents → WalHist → IProp GF)
    (FwT : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF)
    (h : recoverSnapshot.specAtMPr (GF := GF) (hG := hG) nt Fw FwT Ph Tk) :
    recoverSnapshot.specAtM (GF := GF) (hG := hG) nt Fw FwT Ph Tk := by
  intro _ _ _inj cfg bo hk cil beExist a id cid σ Hs qp CP γA s rt γo Po P0 W0 Pk0 X Y t cl π0 Pn D W γd R' Kr Rh
    Lk Ir Qm Q c1 s1 F c2 s2 bm Qc Qo Qr bmR QcR QoR QrR Tie hdd hdir hdne hia hca hpf hws hbe hsok hntb hπ0 hc1 hc2
  iintro %Φ ⟨Hpkg, Hzlg, Hfiles, Harea, HisCI, Hinv, Hst, Hown, Hrt, Htok, HW0, Hsup, Hslot, HRh, HQl, Hwand, HPh, Hrev,
    Htie⟩ HΦ
  let HwTy : IProp GF := iprop(⌜uint.Z γA.m0.1 < uint.Z σ.base.index'⌝ -∗
    (if beExist then metaSlot γo Po bo else iprop(True)) -∗ Rh -∗
    ∀ md : SnapshotMetadataM, ⌜md.Index' = σ.base.index'⌝ -∗
      recSnapPreM cfg bo hk md γo P0 W0 Pk0 X Y t cl γA π0 Pn D W γd R' CP rt Kr c1 s1 F c2 s2 bm Qc Qo Qr Ir Qm
        (Tie md.Index'))
  wp_apply (h cfg bo hk cil beExist a id cid σ Hs qp CP γA s rt γo Po P0 W0 Pk0 X Y t cl π0 Pn D W γd R' Kr
      iprop(Rh ∗ HwTy) Lk Ir Qm Q c1 s1 F c2 s2 bm Qc Qo Qr bmR QcR QoR QrR Tie
      (fun _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ _ => iprop(True))
      (fun P H => P = (fun _ _ => iprop(True)) ∧ H = (fun _ _ => iprop(True)))
      hdd hdir hdne hia hca hpf hws hbe hsok (fun h' => ⟨(hntb h').2.1, (hntb h').2.2⟩) hπ0 hc1 hc2)
    $$ [Hpkg Hzlg Hfiles Harea HisCI Hinv Hst Hown Hrt Htok HW0 Hsup Hslot HRh HQl Hwand HPh Hrev Htie]
    as %sn %be %err ⟨Harea, Htok, Hr⟩
  · iframe Hpkg Hzlg Hfiles Harea HisCI Hinv Hst Hown Hrt Htok HW0 Hsup Hslot HRh Hwand HPh Htie
    isplitl [HQl]
    · iintro ⟨HRh, Hw⟩
      ihave ⟨HQ, HRhb⟩ := HQl $$ HRh
      iframe HQ
      iintro HQ
      iframe Hw
      iapply HRhb $$ HQ
    isplitr [Hrev]
    · iintro %hlt Hsl ⟨HRh, Hw⟩ %md %hmd
      iapply recSnapPreM_Pr
      iapply Hw $$ %hlt Hsl HRh %md %hmd
    · iintro %p %md %hp HT ⟨HRh, -⟩ Hlc Hnc
      imod Hrev $$ %p %md %hp HT HRh Hlc Hnc with ⟨Hnc, %π1, %D1, %W1, %γd1, %R1, %K1, %c1R, %s1R, %FR, %hπ1, HW⟩
      imodintro
      iframe Hnc
      iexists π1, D1, W1, γd1, R1, K1, c1R, s1R, FR, (fun _ _ => iprop(True)), (fun _ _ => iprop(True))
      isplitr
      · ipureintro; exact ⟨hπ1.1, hπ1.2, rfl, rfl⟩
      iintro Hsl
      iapply recSnapPreM_Pr
      iapply HW $$ Hsl
  iapply HΦ
  iframe Harea Htok
  icases Hr with (⟨%he, Hf, Hst, Hown, Hrt, Hsl, ⟨HRh, Hw⟩, -⟩ | ⟨%he, Hf, Hsn, Hres⟩ | ⟨%he, Hft, %p, %hp, Hsn, Hres⟩)
  · ileft
    iframe Hf Hst Hown Hrt Hsl HRh Hw
    ipureintro; exact he
  · iright; ileft
    iframe Hf Hsn
    isplitr
    · ipureintro; exact he
    icases Hres with (⟨%hsk, Hst, Hown, Hrt, Hsl, ⟨HRh, -⟩⟩ | Hrec)
    · ileft
      iframe Hst Hown Hrt Hsl HRh
      ipureintro; exact hsk
    · iright
      simp only [recSnapNewM_eq_Pr]
      iexact Hrec
  · iright; iright
    iframe Hft
    isplitr
    · ipureintro; exact he
    iexists p
    iframe Hsn
    isplitr
    · ipureintro; exact hp
    icases Hres with (⟨%hsk, Hst, Hown, Hrt, Hsl, ⟨HRh, -⟩⟩ | ⟨%hlt, %π1, %D1, %W1, %γd1, %R1, %K1, %PrRev, %HkRev,
        %hπ1, HY, HK1, Hstop, Hrest⟩)
    · ileft
      iframe Hst Hown Hrt Hsl HRh
      ipureintro; exact hsk
    · obtain ⟨hπ1, rfl, rfl⟩ := hπ1
      iright
      isplitr
      · ipureintro; exact hlt
      iexists π1, D1, W1, γd1, R1, K1
      simp only [recSnapNewM_eq_Pr]
      iframe HY HK1 Hstop Hrest
      ipureintro; exact hπ1

end spec

end EtcdGrove
end Perennial
