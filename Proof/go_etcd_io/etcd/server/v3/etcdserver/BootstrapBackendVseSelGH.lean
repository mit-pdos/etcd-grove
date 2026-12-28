/- Lean-first (no Rocq counterpart).

**Guarded + distinct-`Pkh` selected-owner `recoverSnapshot` and `bootstrapBackend(cfg, true)`**
(I-W, I-B, I-S, I-L, I-F; companion to `BootstrapBackendVseSel.lean`, leaving `BootstrapBackendVseSel.lean`
and all existing callers completely untouched):
* Uses `wp_ci_swapBoot_au_rt` (splitting/recombining `dghostVar γ.bt (1/2) false` and
  `ghostVar π'.mt (1/4) π'.m0.1` through `restartPendingGuard` at both `SwapAu0` and `SwapAu1`).
* Uses `storage.NewBackendHooks.specG R`, `storage.OpenBackend.specInGH G0`,
  `storage.RecoverSnapshotBackend.specPrInGHWith GJ`, `backend.backend.BatchTx.specG`,
  `schema.CreateMetaBucket.specG`, `backend.backend.SizeInUse.specG`, `backend.backend.Close.specG`,
  `bootstrapBackend.metaSnap.lawAtG_TM rd`, and `bootstrapBackend.metaRT0Q.lawG`.
* Threads linear `ExOut0` / `ExOutJ` (carrying `restartOpenGateInv` allocated once `γB` is known
  inside `openPreRGH`), releases `G0` right before `RecoverSnapshotBackend.specPrInGH` via `Htw`,
  and returns `bootBackendRowsRXQSG R` (with `monoNatLbOwn gBoot 0`), `bootBackendNewInMSelTMGH`,
  and `openOutMH`.

Proof tier. -/
module

public import Spec.errors.ErrOf
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.recoverSnapshot
public import Proof.go_etcd_io.etcd.server.v3.storage.GuardedRecoverSpecs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.ValidSnapshotEntriesTorn
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.newestSnapshotEntry
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__WALDir
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.ReadAllCallees
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__GetIndex
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndexCC
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__String
public import Spec.google_golang_org.protobuf.proto.CloneWalCs
public import Spec.google_golang_org.protobuf.proto.SizeSnapshot
public import Spec.go_uber_org.zap.Uint64
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__ConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendRestartAt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBackendLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootKB
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.NewConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.storage.NewBackendHooks
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendLemmas
public import GooseLang.Ext.Fs.NoErrSpecsOpenDir
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__ID
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__Name
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__IsSafeRangeBucket
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__BackendPath
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Size
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootMetaView
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.Validate
public import Spec.github_com.dustin.go_humanize.Bytes
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Error
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.syncBackendDir
public import Proof.os.SharedExt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyThreadQ
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CISavedGH
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BatchWrites
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaSnapLaw
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetBackendNC

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 600000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section vseSelGHSpec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

/-- Local `abbrev` for `wal.ValidSnapshotEntries.specVse` (definitionally equal). -/
abbrev wal.ValidSnapshotEntries.specVseSelGH (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WPre : Bool → IProp GF) (WPost PostEmpty : IProp GF) (PostPair : w64 × w64 → IProp GF)
    (Tk : w64 → IProp GF) : Prop :=
  ∀ (beExist : Bool) (γA : ApplyNames) (γB : BNames) (P : BParams) (bl : Loc) (be : GoInterface),
  (beExist = false → γA.m0.1 = W64 0) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
      WPre beExist ∗ (if beExist then bootMetaAt γA γB P bl be else iprop(True)) }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #cfg.Logger'))
      (Val #cfg.DedicatedWALDir'))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
      WPost ∗
      (⌜err ≠ GoInterface.nil⌝ ∨
        ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
          ((⌜snaps = []⌝ ∗ PostEmpty) ∨
           ∃ s : w64 × w64, ⌜snaps ≠ [] ∧ walNewestPair snaps = some s⌝ ∗ PostPair s ∗
             (Tk s.1 ∨ ⌜uint.Z s.1 ≤ uint.Z γA.m0.1⌝))) }}

/-- `wal.ValidSnapshotEntries.specVseErr` under `specVseSelGH`'s name (p2-su-err). -/
abbrev wal.ValidSnapshotEntries.specVseSelGHErr (Er : GoInterface → IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WPre : Bool → IProp GF) (WPost PostEmpty : IProp GF) (PostPair : w64 × w64 → IProp GF)
    (Tk : w64 → IProp GF) : Prop :=
  ∀ (beExist : Bool) (γA : ApplyNames) (γB : BNames) (P : BParams) (bl : Loc) (be : GoInterface),
  (beExist = false → γA.m0.1 = W64 0) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
      WPre beExist ∗ (if beExist then bootMetaAt γA γB P bl be else iprop(True)) }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #cfg.Logger'))
      (Val #cfg.DedicatedWALDir'))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
      WPost ∗
      (Er err ∨
        ⌜err = GoInterface.nil⌝ ∗ ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
          ((⌜snaps = []⌝ ∗ PostEmpty) ∨
           ∃ s : w64 × w64, ⌜snaps ≠ [] ∧ walNewestPair snaps = some s⌝ ∗ PostPair s ∗
             (Tk s.1 ∨ ⌜uint.Z s.1 ≤ uint.Z γA.m0.1⌝))) }}

/-- At `errNe`: from `specVseSelGH` (p2-su-err). -/
theorem wal.ValidSnapshotEntries.specVseSelGHErr_errNe {cfg : go_etcd_io.etcd.server.v3.config.ServerConfig}
    {WPre : Bool → IProp GF} {WPost PostEmpty : IProp GF} {PostPair : w64 × w64 → IProp GF} {Tk : w64 → IProp GF}
    (h : wal.ValidSnapshotEntries.specVseSelGH (GF := GF) (hG := hG) cfg WPre WPost PostEmpty PostPair Tk) :
    wal.ValidSnapshotEntries.specVseSelGHErr errNe (GF := GF) (hG := hG) cfg WPre WPost PostEmpty PostPair Tk := by
  intro b γA γB P bl be hb
  iintro %Φ Hpre HΦ
  wp_apply (h b γA γB P bl be hb) $$ Hpre as %sl %err ⟨H1, Hr⟩
  iapply HΦ
  iframe H1
  cases err with
  | ok ei => ileft; ipureintro; intro h; cases h
  | nil =>
    icases Hr with (%h | H)
    · exact absurd rfl h
    · iright; iframe H; ipureintro; rfl

/-- Guarded + distinct-`Pkh` creator continuation bundling `snapOpenKR_TM`, the guarded `isBackendG`
meta-snap wand, and caller extra output `Ex γB` (e.g. `restartOpenGateInv`). -/
def snapOpenKR_TMGH (G : BNames → Data → IProp GF)
    (TM : ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (γA : ApplyNames) (π0 : ApplyPhys) (Pn : BParams) (D : Data)
    (Ir : BNames → IProp GF) (Qm : BNames → w64 → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF)
    (Ex : BNames → IProp GF) (γB : BNames) : IProp GF :=
  iprop(snapOpenKR_TM TM γA π0 Pn D Ir Qm Pr γB ∗
    (∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
      backend.isBackendG (G γB) γB Pn W
        (batchLockInv (γA.withPh (futPhys π0 γB)) (TM (futPhys π0 γB) γB Pn Ir' Q')) b (Pr γB) -∗
      metaSlot γB Pn b -∗
      applyMetaAt (γA.withPh (futPhys π0 γB)) γB Pn b (rsbBe b)) ∗
    Ex γB)

/-- Guarded + distinct-`Pkh` recovery backend postcondition (twin of `recSnapNewMPrInSel`). -/
abbrev recSnapNewMPrInSelGH (G : BNames → Data → IProp GF) (γ' : ApplyNames) (γB : BNames)
    (Pn : BParams) (W Pk Pkh : BNames → IProp GF) (b : Loc) (D : Data) (tg : Option Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(newPostKMGInH G γB Pn W Pk Pkh (fun γB => iprop(bOpen γB 1 ∗ ownToks γB.wb wbInit)) b D tg Pr Hk ∗
    bootMetaAt γ' γB Pn b (rsbBe b) ∗
    dghostVar γ'.ph.ck (DFrac.own (1 : Qp).half) (claimOfP Pn D))

/-- Guarded + distinct-`Pkh` recovery precondition (twin of `recSnapPreMPrSelTM`, carrying `1/4`
of `π0.mt` since the other `1/4` is in `restartPendingGuard`, and threading `G1`, `TMh`, `Ex`). -/
def recSnapPreMPrSelTMGH (G1 : BNames → Data → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk : Loc) (md : SnapshotMetadataM)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (TM : ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (TMh : ApplyNames → ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (γA : ApplyNames) (π0 : ApplyPhys) (Pn : BParams) (D : Data) (W : BNames → IProp GF)
    (γd : VDB) (R' : IProp GF) (CP : w64 → w64 → w64 → IProp GF) (rt : w64) (Kr : IProp GF)
    (c1 : Qp) (s1 : Option Qp) (F : Fs.Ino → IProp GF)
    (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Qr : Fs.Ino → IProp GF) (Ir : BNames → IProp GF := fun _ => iprop(True))
    (Qm : BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Tie : Data → Prop := fun _ => True)
    (Pr0 : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True))
    (Ex : BNames → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(rsbRecPreMQPrGHWith G1 cfg bo hk md γo P0 W0 Pk0 X Y t Pn D W
      (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (TM (futPhys π0 γB) γB Pn (Ir γB) (Qm γB)))
      (fun γB => batchLockInv (γA.withPh (futPhys π0 γB)) (TMh (γA.withPh (futPhys π0 γB)) (futPhys π0 γB) γB Pn (Ir γB) (Qm γB)))
      (snapOpenKR_TMGH G1 TM γA π0 Pn D Ir Qm Pr Ex) γd R' c1 s1 F c2 s2 bm Qc Qo Qr Tie Pr0 Pr Hk ∗
    ghostVar π0.mt (1 : Qp).half.half π0.m0.1 ∗ lsOwn π0 ∗
    □ (bootIdx γA.reg γA.dn π0.m0.1 -∗ ⌜π0.m0.1 = W64 0⌝ ∨ □ CP π0.m0.1 π0.m0.2 rt) ∗ Kr)

/-- Guarded + distinct-`Pkh` selected-owner `recoverSnapshot` contract over `restartPendingGuard`. -/
abbrev recoverSnapshot.specVseSelTMGH (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E_swap : CoPset)
    (WPre : Bool → IProp GF) (WPost PostEmpty : IProp GF) (PostPair : w64 × w64 → IProp GF)
    (Tk : w64 → IProp GF) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] [go.BasicIntoValInj]
    (bo hk cil : Loc) (beExist : Bool)
    (CP : w64 → w64 → w64 → IProp GF) (γA : ApplyNames) (s : ApplyState) (rt : w64)
    (γo : BNames) (Po : BParams)
    (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (TM1 : w64 → ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (TM1h : w64 → ApplyNames → ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (Pn : BParams) (Rh : IProp GF) (Lk : TLink GF)
    (c2 : Qp) (s2 : Option Qp)
    (Tie : w64 → Data → Prop)
    (Pr0 : GMap GoString BktData → IProp GF)
    (RecOk : w64 × w64 → Data → ApplyPhys → (BNames → Data → IProp GF) → (BNames → IProp GF) →
      (BNames → IProp GF) → IProp GF → IProp GF →
      (Fs.Ino → BModeF HasLC.hasLC GF) →
      (Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) →
      (Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) →
      (Fs.Ino → IProp GF) →
      (BNames → IProp GF) → (BNames → w64 → IProp GF) →
      (BNames → GMap GoString BktData → IProp GF) → (BNames → Data → IProp GF) → Prop),
  cfg.DataDir'.length < 2 ^ 60 →
  cfg.DedicatedWALDir' ≠ [] →
  bootWinSt γA s →
  (beExist = false → γA.m0.1 = W64 0) →
  fracRest c2 s2 →
  (∀ j γ π γB P Ir' Q' m, TM1h j γ π γB P Ir' Q' m ⊢ TM1 j π γB P Ir' Q' m) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      WPre beExist ∗
      isCI cil γA.ci CP ∗ inv applyN (consInv γA TRow.triv Lk) ∗
      applyThreadQ γA (1 : Qp).half.half s ∗ ciOwner cil (rsbBe bo) ∗
      ciRaftTerm γA.ci rt ∗ bootTok γA ∗ □ (Pk0 -∗ ∃ x : w64, ghostVar γA.mt (1 : Qp).half x) ∗
      (⌜γA.m0.1 = W64 0⌝ ∨ □ CP γA.m0.1 γA.m0.2 rt) ∗
      (if beExist then iprop(metaSlot γo Po bo ∗ bootMetaAt γA γo Po bo (rsbBe bo)) else iprop(True)) ∗ Rh ∗
      (∀ (p : w64 × w64) (md : SnapshotMetadataM),
        ⌜md.Index' = p.1 ∧ uint.Z γA.m0.1 < uint.Z p.1⌝ -∗
        Tk p.1 -∗ PostPair p -∗ Rh -∗
        ghostVar γA.cur (1 : Qp).half.half.half γA.ph -∗
        dghostVar γA.bt (DFrac.own (1 : Qp).half) false -∗ £ 1 -∗
        |NC={⊤}=> ∃ (π1 : ApplyPhys) (D1 : Data) (G1 : BNames → Data → IProp GF)
          (W1 : BNames → IProp GF) (Ex1 : BNames → IProp GF) (γd1 : VDB)
          (R1 K1 : IProp GF) (c1R : Qp) (s1R : Option Qp) (FR : Fs.Ino → IProp GF)
          (bm1 : Fs.Ino → BModeF HasLC.hasLC GF)
          (Qc1 Qo1 Qo1' : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
          (Qr1 : Fs.Ino → IProp GF)
          (Ir1 : BNames → IProp GF) (Qm1 : BNames → w64 → IProp GF)
          (Pr1 : BNames → GMap GoString BktData → IProp GF) (Hk1 : BNames → Data → IProp GF),
          ⌜π1.m0.1 = p.1 ∧ fracRest c1R s1R ∧ storage.snapOpensOk ∧
            RecOk p D1 π1 G1 W1 Ex1 R1 K1 bm1 Qc1 Qo1' Qr1 Ir1 Qm1 Pr1 Hk1⌝ ∗
          PostPair p ∗
          ((if beExist then metaSlot γo Po bo else iprop(True)) -∗
            recSnapPreMPrSelTMGH G1 cfg bo hk md γo P0 W0 Pk0 X Y t (TM1 p.1) (TM1h p.1) γA π1 Pn D1 W1
              γd1 R1 CP rt K1 c1R s1R FR c2 s2 bm1 Qc1 Qo1 Qr1 Ir1 Qm1 (Tie md.Index') Pr0 Pr1 Hk1 Ex1) ∗
          (∀ (is i0 : Fs.Ino) (γB : BNames),
            openOutMH (config.backendPathOf cfg.DataDir') γB Pn W1
              (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                (TM1 p.1 (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
              (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                (TM1h p.1 (γA.withPh (futPhys π1 γB)) (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
              cfg.UnsafeNoFsync' Qo1 i0 (bm1 is) Pr1 Hk1 -∗
            applyThreadQ γA (1 : Qp).half.half.half s -∗
            |NC={⊤ \ ↑ciN, E_swap}=>
              applyThread γA s ∗ dghostVar π1.wr (DFrac.own 1) false ∗
              dghostVar γA.bt (DFrac.own (1 : Qp).half) false ∗
              ghostVar π1.mt (1 : Qp).half.half π1.m0.1 ∗
              (ghostVar γA.cur (1 : Qp).half.half (futPhys π1 γB) ={E_swap, ⊤ \ ↑ciN}=∗
                openOutMH (config.backendPathOf cfg.DataDir') γB Pn W1
                  (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                    (TM1 p.1 (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
                  (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                    (TM1h p.1 (γA.withPh (futPhys π1 γB)) (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
                  cfg.UnsafeNoFsync' Qo1' i0 (bm1 is) Pr1 Hk1))) ∗
      □ (∀ (j : w64) (D0 : Data), ⌜uint.Z γA.m0.1 < uint.Z j⌝ -∗
          bStopView γo P0 W0 Pk0 D0 ∗ applyThreadQ γA (1 : Qp).half.half.half s ={⊤}=∗
          bStopView γo P0 W0 Pk0 D0 ∗ applyThreadQ γA (1 : Qp).half.half.half s ∗ ⌜Tie j D0⌝) }}
    (App (App (App (App (App (Val (@! recoverSnapshot)) (Val #cfg)) (Val #(rsbBe bo))) (Val #beExist))
      (Val #hk)) (Val #(ciIface cil)))
  {{ (sn : Loc) (be err : GoInterface), RET (PairV (PairV #sn #be) #err);
      bootTok γA ∗ WPost ∗
      ((⌜err ≠ GoInterface.nil ∧ sn = null ∧ be = rsbBe bo⌝ ∗
          applyThreadQ γA (1 : Qp).half.half s ∗ ciOwner cil (rsbBe bo) ∗ ciRaftTerm γA.ci rt ∗
          (if beExist then metaSlot γo Po bo else iprop(True)) ∗ Rh) ∨
       (⌜err = GoInterface.nil ∧ sn = null ∧ be = rsbBe bo⌝ ∗ PostEmpty ∗
          applyThreadQ γA (1 : Qp).half.half s ∗ ciOwner cil (rsbBe bo) ∗ ciRaftTerm γA.ci rt ∗
          (if beExist then metaSlot γo Po bo else iprop(True)) ∗ Rh) ∨
       (⌜err = GoInterface.nil⌝ ∗
          ∃ p : w64 × w64, PostPair p ∗
          (∃ co : Option CSC, ownSnapCC sn (DFrac.own 1) ⟨none, some ⟨co, some p.1, some p.2, []⟩, []⟩) ∗
          ((⌜uint.Z p.1 ≤ uint.Z γA.m0.1 ∧ be = rsbBe bo⌝ ∗
              applyThreadQ γA (1 : Qp).half.half { s with k := γA.m0.1 } ∗ ciOwner cil (rsbBe bo) ∗ ciRaftTerm γA.ci rt ∗
              (if beExist then metaSlot γo Po bo else iprop(True)) ∗ Rh) ∨
           (⌜uint.Z γA.m0.1 < uint.Z p.1⌝ ∗
              ∃ (π1 : ApplyPhys) (D1 : Data) (G1 : BNames → Data → IProp GF)
                (W1 : BNames → IProp GF) (Ex1 : BNames → IProp GF) (γd1 : VDB)
                (R1 K1 : IProp GF)
                (bm1 : Fs.Ino → BModeF HasLC.hasLC GF)
                (Qc1 Qo1' : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
                (Qr1 : Fs.Ino → IProp GF)
                (Ir1 : BNames → IProp GF) (Qm1 : BNames → w64 → IProp GF)
                (Pr1 : BNames → GMap GoString BktData → IProp GF) (Hk1 : BNames → Data → IProp GF),
                ⌜π1.m0.1 = p.1 ∧ RecOk p D1 π1 G1 W1 Ex1 R1 K1 bm1 Qc1 Qo1' Qr1 Ir1 Qm1 Pr1 Hk1⌝ ∗ Y ∗ K1 ∗
              (∃ D0 : Data, bStopView γo P0 W0 iprop(True) D0 ∗ bClosedM γo t D0) ∗
              ∃ (is : Fs.Ino) (b : Loc) (γB : BNames) (i0 : Fs.Ino), ⌜be = rsbBe b⌝ ∗
                applyThreadQ (γA.withPh (futPhys π1 γB)) (1 : Qp).half.half
                  ⟨if beExist then π1.m0.1 else W64 0, π1.m0.1, W64 0, false⟩ ∗
                applyRegd (γA.withPh (futPhys π1 γB)) ∗ ciOwner cil (rsbBe b) ∗ ciRaftTerm γA.ci rt ∗
                recSnapNewMPrInSelGH G1 (γA.withPh (futPhys π1 γB)) γB Pn W1
                  (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                    (TM1 p.1 (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
                  (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                    (TM1h p.1 (γA.withPh (futPhys π1 γB)) (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
                  b D1 ((bm1 is).at i0).tagOf Pr1 Hk1 ∗
                Ex1 γB ∗
                hooksAt b (interface.mkOk (go.GoType.PointerType
                  go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
                openOutMH (config.backendPathOf cfg.DataDir') γB Pn W1
                  (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                    (TM1 p.1 (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
                  (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                    (TM1h p.1 (γA.withPh (futPhys π1 γB)) (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
                  cfg.UnsafeNoFsync' Qo1' i0 (bm1 is) Pr1 Hk1 ∗ R1 ∗
                bFile γB (config.backendPathOf cfg.DataDir') ∗
                renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') p.1)
                  (config.backendPathOf cfg.DataDir'))))) }}

/-- `recoverSnapshot.specVseSelTMGH` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`) (p2-su-err). -/
abbrev recoverSnapshot.specVseSelTMGHErr (Er : GoInterface → IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E_swap : CoPset)
    (WPre : Bool → IProp GF) (WPost PostEmpty : IProp GF) (PostPair : w64 × w64 → IProp GF)
    (Tk : w64 → IProp GF) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] [go.BasicIntoValInj]
    (bo hk cil : Loc) (beExist : Bool)
    (CP : w64 → w64 → w64 → IProp GF) (γA : ApplyNames) (s : ApplyState) (rt : w64)
    (γo : BNames) (Po : BParams)
    (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (TM1 : w64 → ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (TM1h : w64 → ApplyNames → ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (Pn : BParams) (Rh : IProp GF) (Lk : TLink GF)
    (c2 : Qp) (s2 : Option Qp)
    (Tie : w64 → Data → Prop)
    (Pr0 : GMap GoString BktData → IProp GF)
    (RecOk : w64 × w64 → Data → ApplyPhys → (BNames → Data → IProp GF) → (BNames → IProp GF) →
      (BNames → IProp GF) → IProp GF → IProp GF →
      (Fs.Ino → BModeF HasLC.hasLC GF) →
      (Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) →
      (Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) →
      (Fs.Ino → IProp GF) →
      (BNames → IProp GF) → (BNames → w64 → IProp GF) →
      (BNames → GMap GoString BktData → IProp GF) → (BNames → Data → IProp GF) → Prop),
  cfg.DataDir'.length < 2 ^ 60 →
  cfg.DedicatedWALDir' ≠ [] →
  bootWinSt γA s →
  (beExist = false → γA.m0.1 = W64 0) →
  fracRest c2 s2 →
  (∀ j γ π γB P Ir' Q' m, TM1h j γ π γB P Ir' Q' m ⊢ TM1 j π γB P Ir' Q' m) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      WPre beExist ∗
      isCI cil γA.ci CP ∗ inv applyN (consInv γA TRow.triv Lk) ∗
      applyThreadQ γA (1 : Qp).half.half s ∗ ciOwner cil (rsbBe bo) ∗
      ciRaftTerm γA.ci rt ∗ bootTok γA ∗ □ (Pk0 -∗ ∃ x : w64, ghostVar γA.mt (1 : Qp).half x) ∗
      (⌜γA.m0.1 = W64 0⌝ ∨ □ CP γA.m0.1 γA.m0.2 rt) ∗
      (if beExist then iprop(metaSlot γo Po bo ∗ bootMetaAt γA γo Po bo (rsbBe bo)) else iprop(True)) ∗ Rh ∗
      (∀ (p : w64 × w64) (md : SnapshotMetadataM),
        ⌜md.Index' = p.1 ∧ uint.Z γA.m0.1 < uint.Z p.1⌝ -∗
        Tk p.1 -∗ PostPair p -∗ Rh -∗
        ghostVar γA.cur (1 : Qp).half.half.half γA.ph -∗
        dghostVar γA.bt (DFrac.own (1 : Qp).half) false -∗ £ 1 -∗
        |NC={⊤}=> ∃ (π1 : ApplyPhys) (D1 : Data) (G1 : BNames → Data → IProp GF)
          (W1 : BNames → IProp GF) (Ex1 : BNames → IProp GF) (γd1 : VDB)
          (R1 K1 : IProp GF) (c1R : Qp) (s1R : Option Qp) (FR : Fs.Ino → IProp GF)
          (bm1 : Fs.Ino → BModeF HasLC.hasLC GF)
          (Qc1 Qo1 Qo1' : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
          (Qr1 : Fs.Ino → IProp GF)
          (Ir1 : BNames → IProp GF) (Qm1 : BNames → w64 → IProp GF)
          (Pr1 : BNames → GMap GoString BktData → IProp GF) (Hk1 : BNames → Data → IProp GF),
          ⌜π1.m0.1 = p.1 ∧ fracRest c1R s1R ∧ storage.snapOpensOk ∧
            RecOk p D1 π1 G1 W1 Ex1 R1 K1 bm1 Qc1 Qo1' Qr1 Ir1 Qm1 Pr1 Hk1⌝ ∗
          PostPair p ∗
          ((if beExist then metaSlot γo Po bo else iprop(True)) -∗
            recSnapPreMPrSelTMGH G1 cfg bo hk md γo P0 W0 Pk0 X Y t (TM1 p.1) (TM1h p.1) γA π1 Pn D1 W1
              γd1 R1 CP rt K1 c1R s1R FR c2 s2 bm1 Qc1 Qo1 Qr1 Ir1 Qm1 (Tie md.Index') Pr0 Pr1 Hk1 Ex1) ∗
          (∀ (is i0 : Fs.Ino) (γB : BNames),
            openOutMH (config.backendPathOf cfg.DataDir') γB Pn W1
              (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                (TM1 p.1 (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
              (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                (TM1h p.1 (γA.withPh (futPhys π1 γB)) (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
              cfg.UnsafeNoFsync' Qo1 i0 (bm1 is) Pr1 Hk1 -∗
            applyThreadQ γA (1 : Qp).half.half.half s -∗
            |NC={⊤ \ ↑ciN, E_swap}=>
              applyThread γA s ∗ dghostVar π1.wr (DFrac.own 1) false ∗
              dghostVar γA.bt (DFrac.own (1 : Qp).half) false ∗
              ghostVar π1.mt (1 : Qp).half.half π1.m0.1 ∗
              (ghostVar γA.cur (1 : Qp).half.half (futPhys π1 γB) ={E_swap, ⊤ \ ↑ciN}=∗
                openOutMH (config.backendPathOf cfg.DataDir') γB Pn W1
                  (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                    (TM1 p.1 (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
                  (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                    (TM1h p.1 (γA.withPh (futPhys π1 γB)) (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
                  cfg.UnsafeNoFsync' Qo1' i0 (bm1 is) Pr1 Hk1))) ∗
      □ (∀ (j : w64) (D0 : Data), ⌜uint.Z γA.m0.1 < uint.Z j⌝ -∗
          bStopView γo P0 W0 Pk0 D0 ∗ applyThreadQ γA (1 : Qp).half.half.half s ={⊤}=∗
          bStopView γo P0 W0 Pk0 D0 ∗ applyThreadQ γA (1 : Qp).half.half.half s ∗ ⌜Tie j D0⌝) }}
    (App (App (App (App (App (Val (@! recoverSnapshot)) (Val #cfg)) (Val #(rsbBe bo))) (Val #beExist))
      (Val #hk)) (Val #(ciIface cil)))
  {{ (sn : Loc) (be err : GoInterface), RET (PairV (PairV #sn #be) #err);
      bootTok γA ∗ WPost ∗
      (((Er err ∗ ⌜sn = null ∧ be = rsbBe bo⌝) ∗
          applyThreadQ γA (1 : Qp).half.half s ∗ ciOwner cil (rsbBe bo) ∗ ciRaftTerm γA.ci rt ∗
          (if beExist then metaSlot γo Po bo else iprop(True)) ∗ Rh) ∨
       (⌜err = GoInterface.nil ∧ sn = null ∧ be = rsbBe bo⌝ ∗ PostEmpty ∗
          applyThreadQ γA (1 : Qp).half.half s ∗ ciOwner cil (rsbBe bo) ∗ ciRaftTerm γA.ci rt ∗
          (if beExist then metaSlot γo Po bo else iprop(True)) ∗ Rh) ∨
       (⌜err = GoInterface.nil⌝ ∗
          ∃ p : w64 × w64, PostPair p ∗
          (∃ co : Option CSC, ownSnapCC sn (DFrac.own 1) ⟨none, some ⟨co, some p.1, some p.2, []⟩, []⟩) ∗
          ((⌜uint.Z p.1 ≤ uint.Z γA.m0.1 ∧ be = rsbBe bo⌝ ∗
              applyThreadQ γA (1 : Qp).half.half { s with k := γA.m0.1 } ∗ ciOwner cil (rsbBe bo) ∗ ciRaftTerm γA.ci rt ∗
              (if beExist then metaSlot γo Po bo else iprop(True)) ∗ Rh) ∨
           (⌜uint.Z γA.m0.1 < uint.Z p.1⌝ ∗
              ∃ (π1 : ApplyPhys) (D1 : Data) (G1 : BNames → Data → IProp GF)
                (W1 : BNames → IProp GF) (Ex1 : BNames → IProp GF) (γd1 : VDB)
                (R1 K1 : IProp GF)
                (bm1 : Fs.Ino → BModeF HasLC.hasLC GF)
                (Qc1 Qo1' : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
                (Qr1 : Fs.Ino → IProp GF)
                (Ir1 : BNames → IProp GF) (Qm1 : BNames → w64 → IProp GF)
                (Pr1 : BNames → GMap GoString BktData → IProp GF) (Hk1 : BNames → Data → IProp GF),
                ⌜π1.m0.1 = p.1 ∧ RecOk p D1 π1 G1 W1 Ex1 R1 K1 bm1 Qc1 Qo1' Qr1 Ir1 Qm1 Pr1 Hk1⌝ ∗ Y ∗ K1 ∗
              (∃ D0 : Data, bStopView γo P0 W0 iprop(True) D0 ∗ bClosedM γo t D0) ∗
              ∃ (is : Fs.Ino) (b : Loc) (γB : BNames) (i0 : Fs.Ino), ⌜be = rsbBe b⌝ ∗
                applyThreadQ (γA.withPh (futPhys π1 γB)) (1 : Qp).half.half
                  ⟨if beExist then π1.m0.1 else W64 0, π1.m0.1, W64 0, false⟩ ∗
                applyRegd (γA.withPh (futPhys π1 γB)) ∗ ciOwner cil (rsbBe b) ∗ ciRaftTerm γA.ci rt ∗
                recSnapNewMPrInSelGH G1 (γA.withPh (futPhys π1 γB)) γB Pn W1
                  (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                    (TM1 p.1 (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
                  (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                    (TM1h p.1 (γA.withPh (futPhys π1 γB)) (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
                  b D1 ((bm1 is).at i0).tagOf Pr1 Hk1 ∗
                Ex1 γB ∗
                hooksAt b (interface.mkOk (go.GoType.PointerType
                  go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
                openOutMH (config.backendPathOf cfg.DataDir') γB Pn W1
                  (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                    (TM1 p.1 (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
                  (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                    (TM1h p.1 (γA.withPh (futPhys π1 γB)) (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
                  cfg.UnsafeNoFsync' Qo1' i0 (bm1 is) Pr1 Hk1 ∗ R1 ∗
                bFile γB (config.backendPathOf cfg.DataDir') ∗
                renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') p.1)
                  (config.backendPathOf cfg.DataDir'))))) }}

/-- At `errNe`: from `specVseSelTMGH` (p2-su-err). -/
theorem recoverSnapshot.specVseSelTMGHErr_errNe {cfg : go_etcd_io.etcd.server.v3.config.ServerConfig} {E_swap : CoPset}
    {WPre : Bool → IProp GF} {WPost PostEmpty : IProp GF} {PostPair : w64 × w64 → IProp GF} {Tk : w64 → IProp GF}
    (h : recoverSnapshot.specVseSelTMGH (GF := GF) (hG := hG) cfg E_swap WPre WPost PostEmpty PostPair Tk) :
    recoverSnapshot.specVseSelTMGHErr errNe (GF := GF) (hG := hG) cfg E_swap WPre WPost PostEmpty PostPair Tk := by
  intro _ _ _ bo hk cil beExist CP γA s rt γo Po P0 W0 Pk0 X Y t TM1 TM1h Pn Rh Lk c2 s2 Tie Pr0 RecOk h1 h2 h3 h4 h5 h6
  iintro %Φ Hpre HΦ
  wp_apply (h bo hk cil beExist CP γA s rt γo Po P0 W0 Pk0 X Y t TM1 TM1h Pn Rh Lk c2 s2 Tie Pr0 RecOk h1 h2 h3 h4 h5 h6) $$ Hpre as %sn %be %err ⟨Htok, HW, Hr⟩
  iapply HΦ
  iframe Htok HW
  icases Hr with (⟨%h, Hr⟩ | Hr)
  · ileft
    iframe Hr
    isplitr
    · ipureintro; exact h.1
    · ipureintro; exact h.2
  · iright
    iexact Hr

/-- From `errNe`, `specVseSelTMGH` (p2-su-err). -/
theorem recoverSnapshot.specVseSelTMGH_of_err {cfg : go_etcd_io.etcd.server.v3.config.ServerConfig} {E_swap : CoPset}
    {WPre : Bool → IProp GF} {WPost PostEmpty : IProp GF} {PostPair : w64 × w64 → IProp GF} {Tk : w64 → IProp GF}
    (h : recoverSnapshot.specVseSelTMGHErr errNe (GF := GF) (hG := hG) cfg E_swap WPre WPost PostEmpty PostPair Tk) :
    recoverSnapshot.specVseSelTMGH (GF := GF) (hG := hG) cfg E_swap WPre WPost PostEmpty PostPair Tk := by
  intro _ _ _ bo hk cil beExist CP γA s rt γo Po P0 W0 Pk0 X Y t TM1 TM1h Pn Rh Lk c2 s2 Tie Pr0 RecOk h1 h2 h3 h4 h5 h6
  iintro %Φ Hpre HΦ
  wp_apply (h bo hk cil beExist CP γA s rt γo Po P0 W0 Pk0 X Y t TM1 TM1h Pn Rh Lk c2 s2 Tie Pr0 RecOk h1 h2 h3 h4 h5 h6) $$ Hpre as %sn %be %err ⟨Htok, HW, Hr⟩
  iapply HΦ
  iframe Htok HW
  icases Hr with (⟨⟨%h1, %h2⟩, Hr⟩ | Hr)
  · ileft
    iframe Hr
    ipureintro; exact ⟨h1, h2⟩
  · iright
    iexact Hr

/-- At the first open, let the creator use the seeded reader and its
initial lower bound. The output is available to the caller even if
recovery takes the alternate backend and retires this one. -/
def bootstrapBackend.firstOpen (P : BParams) (D : Data) (m0 : MetaCI)
    (G : ApplyNames → ApplyPhys → BNames → Data → IProp GF)
    (TM : ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (TMh : ApplyNames → ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (Pr : ApplyNames → Data → IProp GF)
    (md : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF)
    (Before After : ApplyNames → ApplyPhys → GName → BNames → IProp GF) : Prop :=
  ∀ (γA : ApplyNames) (π : ApplyPhys) (gx : GName) (Hk : BNames → Data → IProp GF),
    π.m0 = m0 →
    let read := fun γ => Pr (γA.withPh (futPhys π γ))
    let pack := snapOpenKR_TMGH (G γA π) TM γA π P D Ir Q read
    ∃ Seed : BNames → IProp GF,
      (∀ γ, monoNatLbOwn π.ls (uint.nat m0.1) ∗ Before γA π gx γ ∗ read γ (rbData P D) ⊢
        |={⊤}=> read γ (rbData P D) ∗ Seed γ) ∧
      handsOffCommit P (fun _ => mvcc.api.mvccW gx)
        (fun γ => batchLockInv (γA.withPh (futPhys π γ)) (TM (futPhys π γ) γ P (Ir γ) (Q γ)))
        (fun γ => batchLockInv (γA.withPh (futPhys π γ))
          (TMh (γA.withPh (futPhys π γ)) (futPhys π γ) γ P (Ir γ) (Q γ)))
        (pack Seed) (pack (After γA π gx)) (md γA π) D read Hk

theorem bootstrapBackend.firstOpen_same (P : BParams) (D : Data) (m0 : MetaCI)
    (G : ApplyNames → ApplyPhys → BNames → Data → IProp GF)
    (TM : ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (TMh : ApplyNames → ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (Pr : ApplyNames → Data → IProp GF)
    (md : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF)
    (Ex : ApplyNames → ApplyPhys → GName → BNames → IProp GF) :
    bootstrapBackend.firstOpen P D m0 G TM TMh Ir Q Pr md Ex Ex := by
  intro γA π gx Hk _ read pack
  refine ⟨Ex γA π gx, ?_, ?_⟩
  · intro γ
    iintro ⟨-, HK, Hr⟩
    imodintro
    iframe Hr HK
  intro i0 γ path hns
  cases md γA π <;> simp only [BModeF.at, kbIcMRH, kbIcMR, commitHandoff]
  · iintro ⟨HK, -⟩; iexact HK
  iintro ⟨HK, %Last, %ht, HL, #Hlaw⟩
  ihave #Hc := Hlaw $$ %(⟨path, hns⟩ : ∃ p : GoString, γ.db.ns = dbNs p)
  iexists Last
  iframe HL Hc
  isplitr
  · ipureintro; exact ht
  iintro -
  iexact HK

/-- Guarded + distinct-`Pkh` selected-owner `bootstrapBackend(cfg, true)` contract over
`restartPendingGuard`, `OpenBackend.specInGH`, `RecoverSnapshotBackend.specPrInGH`, `bootCursor`/`ciSaved`,
and linear `ExOut0` / `ExOutJ`. -/
abbrev bootstrapBackend.specVseSelTMGH (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E_swap : CoPset)
    (WPre WPost PostEmpty : IProp GF) (PostPair : w64 × w64 → IProp GF) (Tk : w64 → IProp GF)
    (XE : Bool → IProp GF)
    (rd : Bool := false) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (N : Nat) (cl : Cluster) (lw : GName) (R : IProp GF) (D : backend.Data) (m0 : MetaCI) (Rk : IProp GF)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF)
    (G0 : ApplyNames → ApplyPhys → BNames → Data → IProp GF)
    (GJ : w64 → Data → ApplyNames → ApplyPhys → BNames → Data → IProp GF)
    (TM0 : ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (TM0h : ApplyNames → ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (TMJ : w64 → ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (TMJh : w64 → ApplyNames → ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (ExOut0 : ApplyNames → ApplyPhys → GName → BNames → IProp GF)
    (ExOutJ : w64 → Data → ApplyNames → ApplyPhys → GName → BNames → IProp GF)
    (Pr0 : ApplyNames → GMap GoString backend.BktData → IProp GF)
    (HkOk0 : (backend.BNames → backend.Data → IProp GF) → Prop)
    (Fx : IProp GF)
    (md0 : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF)
    (Qu0 Qc0 QcS Qc0Out QcSOut Qs : ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Kp : IProp GF) (xb : Prop)
    (c2 : Qp) (s2 : Option Qp)
    (bmJ : w64 → Data → ApplyNames → ApplyPhys → Fs.Ino → BModeF HasLC.hasLC GF)
    (QuJ QcJ QcJOut : w64 → ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (QrJ : w64 → Data → Fs.Ino → IProp GF)
    (Pr1 : ApplyNames → GMap GoString backend.BktData → IProp GF)
    (HkOk1 : w64 → (backend.BNames → backend.Data → IProp GF) → Prop)
    (RecPost : w64 → Data → IProp GF)
    (ExIn0 : ApplyNames → ApplyPhys → GName → BNames → IProp GF)
    (ExInJ : w64 → Data → ApplyNames → ApplyPhys → GName → BNames → IProp GF),
  bootstrapBackend.firstOpen (bootP (storage.openLimit cfg)) D m0 G0 TM0 TM0h Ir Q Pr0 md0 ExIn0 ExOut0 →
  (∀ j Dj is, bootstrapBackend.firstOpen (bootP (storage.openLimit cfg)) Dj (j, metaTermOf Dj)
    (GJ j Dj) (TMJ j) (TMJh j) Ir Q Pr1 (fun γ π => bmJ j Dj γ π is) (ExInJ j Dj) (ExOutJ j Dj)) →
  cfg.DataDir'.length < 2 ^ 60 →
  cfg.DedicatedWALDir' ≠ [] →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  fracRest c2 s2 →
  (∀ γ π γB P Ir' Q' m, TM0h γ π γB P Ir' Q' m ⊢ TM0 π γB P Ir' Q' m) →
  (∀ j γ π γB P Ir' Q' m, TMJh j γ π γB P Ir' Q' m ⊢ TMJ j π γB P Ir' Q' m) →
  (∀ γ0 π0 γB, (⊢ □ (∀ st : BSess, G0 γ0 π0 γB st.S -∗ G0 γ0 π0 γB (st.create mvcc.metaBI).S))) →
  (∀ (π : ApplyPhys) (γB : BNames) (P : BParams) (Ir' : IProp GF) (Q' : w64 → IProp GF) (mm : MetaCI) (D0 : Data),
    ciKeys P →
    (TM0 π γB P Ir' Q' mm ∗ hkOwn γB (hkData P D0) ⊢
      TM0 π γB P Ir' Q' mm ∗ hkOwn γB (hkData P D0) ∗ ⌜metaIs D0 mm⌝)) →
  ({{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
    {{ (b : Bool), RET #b; Fx ∗ ⌜(b = false → D = ∅) ∧ (b = true → xb)⌝ ∗ XE b }}) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos cl ∗
      ⌜metaIs D m0 ∧ mvcc.svKeyOk D⌝ ∗
      WPre ∗ Fx ∗
      (Fx -∗ £ 1 -∗ ∀ (γ0 : ApplyNames) (π0 : ApplyPhys),
        inv applyN (consInv γ0 TRow.triv Lk) -∗
        ghostVar γ0.cur (1 : Qp).half γ0.ph -∗
        dghostVar π0.wr (DFrac.own 1) false -∗
        dghostVar γ0.bt (DFrac.own (1 : Qp).half) false -∗
        ghostVar π0.mt (1 : Qp).half.half π0.m0.1 -∗
        ∀ (P : BParams) (W Pk : BNames → IProp GF),
          newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D (Qu0 γ0 π0) (Qc0 γ0 π0)
            P W Pk (md0 γ0 π0)) ∗
      bootOpenLawRPTMGH R cl (fun gBoot γA => ciSaved gBoot cl γA) G0 TM0 TM0h
        (bootP (storage.openLimit cfg)) md0 D Lk Ir Q Pr0 HkOk0 ExIn0 ∗
      □ (∀ (γ0 : ApplyNames) (π0 : ApplyPhys) (W : IProp GF),
          ⌜metaIs D π0.m0 ∧ metaRaftTermOf D = π0.rk0 ∧ π0.rs = γ0.ci.rs⌝ -∗
          batchWrites lw π0.q π0.m0.1 -∗
          snapCreateLawTM cl TM0 γ0 π0 (bootP (storage.openLimit cfg)) D W Lk Ir Q
            (fun γB => Pr0 (γ0.withPh (futPhys π0 γB)))) ∗
      (∀ γ0 π0, bootSyncLaw (md0 γ0 π0) (Qc0 γ0 π0) (QcS γ0 π0)) ∗
      □ (∀ γ0 π0 y, Qc0Out γ0 π0 y -∗ |NC={⊤}=> Qs γ0 π0 y) ∗
      □ (∀ γ0 π0 y, QcSOut γ0 π0 y -∗ |NC={⊤}=> Qs γ0 π0 y) ∗
      □ (∀ (γ0 : ApplyNames) (π0 : ApplyPhys) (γB : BNames) (io : Fs.Ino) (gx : GName)
          (Hk0 : BNames → Data → IProp GF) (b : Bool),
        inv applyN (consInv γ0 TRow.triv Lk) -∗
        openOutMH (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (TM0 (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (TM0h (γ0.withPh (futPhys π0 γB)) (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          cfg.UnsafeNoFsync' (if b then Qc0 γ0 π0 else QcS γ0 π0) io (md0 γ0 π0)
          (fun γB => Pr0 (γ0.withPh (futPhys π0 γB))) Hk0 -∗
        ghostVar γ0.st (1 : Qp).half (⟨W64 0, W64 0, W64 0, false⟩ : ApplyState) -∗
        |NC={⊤ \ ↑ciN, E_swap}=>
          applyThread γ0 ⟨W64 0, W64 0, W64 0, false⟩ ∗ dghostVar π0.wr (DFrac.own 1) false ∗
          dghostVar γ0.bt (DFrac.own (1 : Qp).half) false ∗
          ghostVar π0.mt (1 : Qp).half.half π0.m0.1 ∗
          (ghostVar γ0.cur (1 : Qp).half.half (futPhys π0 γB) ={E_swap, ⊤ \ ↑ciN}=∗
            openOutMH (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
              (fun _ => mvcc.api.mvccW gx)
              (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
                (TM0 (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
              (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
                (TM0h (γ0.withPh (futPhys π0 γB)) (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
              cfg.UnsafeNoFsync' (if b then Qc0Out γ0 π0 else QcSOut γ0 π0) io (md0 γ0 π0)
              (fun γB => Pr0 (γ0.withPh (futPhys π0 γB))) Hk0)) ∗
      Kp ∗
      (⌜m0.1 = W64 0⌝ ∨ □ srvCIPair cl m0.1 m0.2) ∗ Rk ∗
      (∀ (p : w64 × w64) (i0 : Fs.Ino) (γo : BNames) (gx0 : GName)
          (γ0 : ApplyNames) (π0 : ApplyPhys) (Hk0 : BNames → Data → IProp GF),
        (let γA := γ0.withPh (futPhys π0 γo);
         let P0 := bootP (storage.openLimit cfg);
         let W0 : BNames → IProp GF := fun _ => mvcc.api.mvccW gx0;
         let Pk0 : BNames → IProp GF := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
           (TM0 (futPhys π0 γB) γB P0 (Ir γB) (Q γB));
         let Pkh0 : BNames → IProp GF := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
           (TM0h (γ0.withPh (futPhys π0 γB)) (futPhys π0 γB) γB P0 (Ir γB) (Q γB));
        iprop(⌜uint.Z m0.1 < uint.Z p.1 ∧ HkOk0 Hk0 ∧ π0.m0 = m0⌝ -∗
        inv applyN (consInv γA TRow.triv Lk) -∗
        Tk p.1 -∗ PostPair p -∗ Rk -∗ Kp -∗
        ExOut0 γ0 π0 gx0 γo -∗
        bViewC γo 1 (vData P0 (D, ⟨∅, W64 0⟩)) true -∗
        fkCl γo P0 D -∗
        dghostVar (futPhys π0 γo).ck (DFrac.own (1 : Qp).half) (claimOfP P0 D) -∗
        openOutMH (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 Pkh0 cfg.UnsafeNoFsync' (Qs γ0 π0) i0 (md0 γ0 π0)
          (fun γB => Pr0 (γ0.withPh (futPhys π0 γB))) Hk0 -∗ £ 1 -∗
        |NC={⊤}=> ∃ (Dj : backend.Data) (c1R : Qp) (s1R : Option Qp) (js : Fs.Ino) (FR : Fs.Ino → IProp GF),
          ⌜fracRest c1R s1R ∧ storage.snapOpensOk⌝ ∗
          □ (∀ S, G0 γ0 π0 γo S) ∗
          PostPair p ∗
          snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') p.1) c1R js FR (RecPost p.1 Dj) ∗
          ⌜metaIs Dj (p.1, metaTermOf Dj) ∧ mvcc.svKeyOk Dj⌝ ∗ (⌜p.1 = W64 0⌝ ∨ □ srvCIPair cl p.1 (metaTermOf Dj)) ∗
          (∀ γB : backend.BNames, Ir γB) ∗ (∀ γB : backend.BNames, Q γB p.1) ∗
          (∀ (πJ : ApplyPhys),
            ⌜πJ.m0 = (p.1, metaTermOf Dj) ∧ πJ.rk0 = metaRaftTermOf Dj ∧
              πJ.bP = P0 ∧ πJ.rs = γA.ci.rs⌝ -∗
            dghostVar πJ.wr (DFrac.own 1) false -∗
            dghostVar γA.bt (DFrac.own (1 : Qp).half) false -∗
            ghostVar πJ.mt (1 : Qp).half.half πJ.m0.1 -∗
            ghostVar γA.cur (1 : Qp).half.half.half γA.ph -∗
            |NC={⊤}=>
              bootOpenLawRFPTMGH R cl (fun gBoot γA => ciSaved gBoot cl γA) (GJ p.1 Dj) (TMJ p.1) (TMJh p.1)
                P0 (bmJ p.1 Dj) Dj Lk Ir Q Pr1 (HkOk1 p.1) (ExInJ p.1 Dj) ∗
              (∀ (W : IProp GF),
                batchWrites lw πJ.q πJ.m0.1 -∗
                snapCreateLawTM cl (TMJ p.1) γA πJ P0 Dj W Lk Ir Q
                  (fun γB' => Pr1 (γA.withPh (futPhys πJ γB')))) ∗
              (∀ (P : BParams) (W Pk : BNames → IProp GF),
                bkRecPartsQ cfg p.1 Dj γo ((md0 γ0 π0).at i0).tagOf s1R js FR c2 s2
                  (bmJ p.1 Dj γA πJ) (QuJ p.1 γA πJ) (QcJ p.1 γA πJ) (QrJ p.1 Dj) P W Pk) ∗
              (∀ (is i1 : Fs.Ino) (γB2 : BNames) (gxJ : GName) (HkJ : BNames → Data → IProp GF),
                openOutMH (config.backendPathOf cfg.DataDir') γB2 P0
                  (fun _ => mvcc.api.mvccW gxJ)
                  (fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
                    (TMJ p.1 (futPhys πJ γB') γB' P0 (Ir γB') (Q γB')))
                  (fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
                    (TMJh p.1 (γA.withPh (futPhys πJ γB')) (futPhys πJ γB') γB' P0 (Ir γB') (Q γB')))
                  cfg.UnsafeNoFsync' (QcJ p.1 γA πJ) i1 (bmJ p.1 Dj γA πJ is)
                  (fun γB' => Pr1 (γA.withPh (futPhys πJ γB'))) HkJ -∗
                applyThreadQ γA (1 : Qp).half.half.half ⟨m0.1, m0.1, W64 0, false⟩ -∗
                |NC={⊤ \ ↑ciN, E_swap}=>
                  applyThread γA ⟨m0.1, m0.1, W64 0, false⟩ ∗ dghostVar πJ.wr (DFrac.own 1) false ∗
                  dghostVar γA.bt (DFrac.own (1 : Qp).half) false ∗
                  ghostVar πJ.mt (1 : Qp).half.half πJ.m0.1 ∗
                  (ghostVar γA.cur (1 : Qp).half.half (futPhys πJ γB2) ={E_swap, ⊤ \ ↑ciN}=∗
                    openOutMH (config.backendPathOf cfg.DataDir') γB2 P0
                      (fun _ => mvcc.api.mvccW gxJ)
                      (fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
                        (TMJ p.1 (futPhys πJ γB') γB' P0 (Ir γB') (Q γB')))
                      (fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
                        (TMJh p.1 (γA.withPh (futPhys πJ γB')) (futPhys πJ γB') γB' P0 (Ir γB') (Q γB')))
                      cfg.UnsafeNoFsync' (QcJOut p.1 γA πJ) i1 (bmJ p.1 Dj γA πJ is)
                      (fun γB' => Pr1 (γA.withPh (futPhys πJ γB'))) HkJ)))))) ∗
      Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗ (∀ γB : backend.BNames, Q γB m0.1) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      ⌜err ≠ GoInterface.nil⌝ ∨
      (⌜err = GoInterface.nil⌝ ∗ WPost ∗
        ((PostEmpty ∗ Rk ∗ Kp ∗
          ∃ (gBoot : GName) (bk : bootstrappedBackend) (γ0 : ApplyNames) (π0 : ApplyPhys) (cil : Loc)
            (d : mvcc.KBReal) (i0 : Fs.Ino) (Hk : backend.BNames → backend.Data → IProp GF),
            (let γA := γ0.withPh (futPhys π0 d.γB);
            iprop(bkl ↦ bk ∗ ⌜bk.snapshot' = null ∧ (bk.beExist' = false → D = ∅) ∧ (bk.beExist' = true → xb) ∧
              bootBackendDataR γA D ∧ γA.m0 = m0 ∧ π0.m0 = m0⌝ ∗ ⌜HkOk0 Hk⌝ ∗
            backend.wbTok d.γB ∗
            lastWriteHalf γA.ph.q γA.ph.m0.1 ∗
            ExOut0 γ0 π0 d.gx d.γB ∗
            bootBackendRowsRXQSG R cfg bk gBoot TM0 γA (1 : Qp).half.half cil d cl
              (openOutMH (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
                (fun γB => batchLockInv γA (TM0 γA.ph γB d.P (Ir γB) (Q γB)))
                (fun γB => batchLockInv γA (TM0h γA γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync'
                (cond bk.beExist' (Qc0Out γ0 π0) (QcSOut γ0 π0)) i0 (md0 γ0 π0) (fun _ => Pr0 γA) (fun _ => Hk d.γB))
              (Lk := Lk) (rd := rd) ∗
            bootBackendNewInMSelTMGH (G0 γ0 π0) TM0 (TM0h γA) N γA d D ((md0 γ0 π0).at i0).tagOf
              (Ir := Ir) (Q := Q) (Pr := Pr0 γA) (Hk := Hk d.γB)))) ∨
         (∃ p : w64 × w64, PostPair p ∗
          ∃ (gBoot : GName) (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data),
            bkl ↦ bk ∗ ⌜(bk.beExist' = false → D = ∅) ∧ (bk.beExist' = true → xb) ∧ bootBackendDataR γA Dn ∧
              d.P = bootP (storage.openLimit cfg)⌝ ∗
            (∃ co : Option CSC, ownSnapCC bk.snapshot' (DFrac.own 1)
              ⟨none, some ⟨co, some p.1, some p.2, []⟩, []⟩) ∗
            backend.wbTok d.γB ∗
            ((⌜uint.Z p.1 ≤ uint.Z m0.1 ∧ Dn = D ∧ γA.m0 = m0⌝ ∗ Rk ∗ Kp ∗
                ∃ (γ0 : ApplyNames) (π0 : ApplyPhys) (i0 : Fs.Ino) (Hk : backend.BNames → backend.Data → IProp GF),
                  ⌜γA = γ0.withPh (futPhys π0 d.γB) ∧ π0.m0 = m0 ∧ HkOk0 Hk⌝ ∗
                lastWriteHalf γA.ph.q γA.ph.m0.1 ∗
                ExOut0 γ0 π0 d.gx d.γB ∗
                bootBackendRowsRXQSG R cfg bk gBoot TM0 γA (1 : Qp).half.half cil d cl
                  (openOutMH (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
                    (fun γB => batchLockInv γA (TM0 γA.ph γB d.P (Ir γB) (Q γB)))
                    (fun γB => batchLockInv γA (TM0h γA γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync'
                    (cond bk.beExist' (Qc0Out γ0 π0) (QcSOut γ0 π0)) i0 (md0 γ0 π0) (fun _ => Pr0 γA) (fun _ => Hk d.γB))
                  (Lk := Lk) (rd := rd) ∗
                bootBackendNewInMSelTMGH (G0 γ0 π0) TM0 (TM0h γA) N γA d Dn ((md0 γ0 π0).at i0).tagOf
                  (Ir := Ir) (Q := Q) (Pr := Pr0 γA) (Hk := Hk d.γB)) ∨
             (⌜uint.Z m0.1 < uint.Z p.1 ∧ γA.m0 = (p.1, metaTermOf Dn)⌝ ∗ RecPost p.1 Dn ∗
                renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') p.1)
                  (config.backendPathOf cfg.DataDir') ∗
                ∃ (γA0 : ApplyNames) (πJ : ApplyPhys) (Hk : backend.BNames → backend.Data → IProp GF) (is i1 : Fs.Ino),
                  ⌜γA = γA0.withPh (futPhys πJ d.γB) ∧ HkOk1 p.1 Hk⌝ ∗
                  lastWriteHalf γA.ph.q γA.ph.m0.1 ∗
                  ExOutJ p.1 Dn γA0 πJ d.gx d.γB ∗
                  bootBackendRowsRXQSG R cfg bk gBoot (TMJ p.1) γA (1 : Qp).half.half cil d cl
                    (openOutMH (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
                      (fun γB => batchLockInv γA (TMJ p.1 γA.ph γB d.P (Ir γB) (Q γB)))
                      (fun γB => batchLockInv γA (TMJh p.1 γA γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync'
                      (QcJOut p.1 γA0 πJ) i1 (bmJ p.1 Dn γA0 πJ is) (fun _ => Pr1 γA) (fun _ => Hk d.γB))
                    (Lk := Lk) (rd := rd) ∗
                  bootBackendNewInMSelTMGH (GJ p.1 Dn γA0 πJ) (TMJ p.1) (TMJh p.1 γA) N γA d Dn
                    ((bmJ p.1 Dn γA0 πJ is).at i1).tagOf (Ir := Ir) (Q := Q)
                    (Pr := Pr1 γA) (Hk := Hk d.γB)))))) }}

/-- `bootstrapBackend.specVseSelTMGH` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`): at `errNe` it is that text (p2-su-err). -/
abbrev bootstrapBackend.specVseSelTMGHErr (Er : GoInterface → IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E_swap : CoPset)
    (WPre WPost PostEmpty : IProp GF) (PostPair : w64 × w64 → IProp GF) (Tk : w64 → IProp GF)
    (XE : Bool → IProp GF)
    (rd : Bool := false) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (N : Nat) (cl : Cluster) (lw : GName) (R : IProp GF) (D : backend.Data) (m0 : MetaCI) (Rk : IProp GF)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF)
    (G0 : ApplyNames → ApplyPhys → BNames → Data → IProp GF)
    (GJ : w64 → Data → ApplyNames → ApplyPhys → BNames → Data → IProp GF)
    (TM0 : ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (TM0h : ApplyNames → ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (TMJ : w64 → ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (TMJh : w64 → ApplyNames → ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (ExOut0 : ApplyNames → ApplyPhys → GName → BNames → IProp GF)
    (ExOutJ : w64 → Data → ApplyNames → ApplyPhys → GName → BNames → IProp GF)
    (Pr0 : ApplyNames → GMap GoString backend.BktData → IProp GF)
    (HkOk0 : (backend.BNames → backend.Data → IProp GF) → Prop)
    (Fx : IProp GF)
    (md0 : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF)
    (Qu0 Qc0 QcS Qc0Out QcSOut Qs : ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Kp : IProp GF) (xb : Prop)
    (c2 : Qp) (s2 : Option Qp)
    (bmJ : w64 → Data → ApplyNames → ApplyPhys → Fs.Ino → BModeF HasLC.hasLC GF)
    (QuJ QcJ QcJOut : w64 → ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (QrJ : w64 → Data → Fs.Ino → IProp GF)
    (Pr1 : ApplyNames → GMap GoString backend.BktData → IProp GF)
    (HkOk1 : w64 → (backend.BNames → backend.Data → IProp GF) → Prop)
    (RecPost : w64 → Data → IProp GF)
    (ExIn0 : ApplyNames → ApplyPhys → GName → BNames → IProp GF)
    (ExInJ : w64 → Data → ApplyNames → ApplyPhys → GName → BNames → IProp GF),
  bootstrapBackend.firstOpen (bootP (storage.openLimit cfg)) D m0 G0 TM0 TM0h Ir Q Pr0 md0 ExIn0 ExOut0 →
  (∀ j Dj is, bootstrapBackend.firstOpen (bootP (storage.openLimit cfg)) Dj (j, metaTermOf Dj)
    (GJ j Dj) (TMJ j) (TMJh j) Ir Q Pr1 (fun γ π => bmJ j Dj γ π is) (ExInJ j Dj) (ExOutJ j Dj)) →
  cfg.DataDir'.length < 2 ^ 60 →
  cfg.DedicatedWALDir' ≠ [] →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  fracRest c2 s2 →
  (∀ γ π γB P Ir' Q' m, TM0h γ π γB P Ir' Q' m ⊢ TM0 π γB P Ir' Q' m) →
  (∀ j γ π γB P Ir' Q' m, TMJh j γ π γB P Ir' Q' m ⊢ TMJ j π γB P Ir' Q' m) →
  (∀ γ0 π0 γB, (⊢ □ (∀ st : BSess, G0 γ0 π0 γB st.S -∗ G0 γ0 π0 γB (st.create mvcc.metaBI).S))) →
  (∀ (π : ApplyPhys) (γB : BNames) (P : BParams) (Ir' : IProp GF) (Q' : w64 → IProp GF) (mm : MetaCI) (D0 : Data),
    ciKeys P →
    (TM0 π γB P Ir' Q' mm ∗ hkOwn γB (hkData P D0) ⊢
      TM0 π γB P Ir' Q' mm ∗ hkOwn γB (hkData P D0) ∗ ⌜metaIs D0 mm⌝)) →
  ({{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
    {{ (b : Bool), RET #b; Fx ∗ ⌜(b = false → D = ∅) ∧ (b = true → xb)⌝ ∗ XE b }}) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos cl ∗
      ⌜metaIs D m0 ∧ mvcc.svKeyOk D⌝ ∗
      WPre ∗ Fx ∗
      (Fx -∗ £ 1 -∗ ∀ (γ0 : ApplyNames) (π0 : ApplyPhys),
        inv applyN (consInv γ0 TRow.triv Lk) -∗
        ghostVar γ0.cur (1 : Qp).half γ0.ph -∗
        dghostVar π0.wr (DFrac.own 1) false -∗
        dghostVar γ0.bt (DFrac.own (1 : Qp).half) false -∗
        ghostVar π0.mt (1 : Qp).half.half π0.m0.1 -∗
        ∀ (P : BParams) (W Pk : BNames → IProp GF),
          newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D (Qu0 γ0 π0) (Qc0 γ0 π0)
            P W Pk (md0 γ0 π0)) ∗
      bootOpenLawRPTMGH R cl (fun gBoot γA => ciSaved gBoot cl γA) G0 TM0 TM0h
        (bootP (storage.openLimit cfg)) md0 D Lk Ir Q Pr0 HkOk0 ExIn0 ∗
      □ (∀ (γ0 : ApplyNames) (π0 : ApplyPhys) (W : IProp GF),
          ⌜metaIs D π0.m0 ∧ metaRaftTermOf D = π0.rk0 ∧ π0.rs = γ0.ci.rs⌝ -∗
          batchWrites lw π0.q π0.m0.1 -∗
          snapCreateLawTM cl TM0 γ0 π0 (bootP (storage.openLimit cfg)) D W Lk Ir Q
            (fun γB => Pr0 (γ0.withPh (futPhys π0 γB)))) ∗
      (∀ γ0 π0, bootSyncLaw (md0 γ0 π0) (Qc0 γ0 π0) (QcS γ0 π0)) ∗
      □ (∀ γ0 π0 y, Qc0Out γ0 π0 y -∗ |NC={⊤}=> Qs γ0 π0 y) ∗
      □ (∀ γ0 π0 y, QcSOut γ0 π0 y -∗ |NC={⊤}=> Qs γ0 π0 y) ∗
      □ (∀ (γ0 : ApplyNames) (π0 : ApplyPhys) (γB : BNames) (io : Fs.Ino) (gx : GName)
          (Hk0 : BNames → Data → IProp GF) (b : Bool),
        inv applyN (consInv γ0 TRow.triv Lk) -∗
        openOutMH (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (TM0 (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (TM0h (γ0.withPh (futPhys π0 γB)) (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          cfg.UnsafeNoFsync' (if b then Qc0 γ0 π0 else QcS γ0 π0) io (md0 γ0 π0)
          (fun γB => Pr0 (γ0.withPh (futPhys π0 γB))) Hk0 -∗
        ghostVar γ0.st (1 : Qp).half (⟨W64 0, W64 0, W64 0, false⟩ : ApplyState) -∗
        |NC={⊤ \ ↑ciN, E_swap}=>
          applyThread γ0 ⟨W64 0, W64 0, W64 0, false⟩ ∗ dghostVar π0.wr (DFrac.own 1) false ∗
          dghostVar γ0.bt (DFrac.own (1 : Qp).half) false ∗
          ghostVar π0.mt (1 : Qp).half.half π0.m0.1 ∗
          (ghostVar γ0.cur (1 : Qp).half.half (futPhys π0 γB) ={E_swap, ⊤ \ ↑ciN}=∗
            openOutMH (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
              (fun _ => mvcc.api.mvccW gx)
              (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
                (TM0 (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
              (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
                (TM0h (γ0.withPh (futPhys π0 γB)) (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
              cfg.UnsafeNoFsync' (if b then Qc0Out γ0 π0 else QcSOut γ0 π0) io (md0 γ0 π0)
              (fun γB => Pr0 (γ0.withPh (futPhys π0 γB))) Hk0)) ∗
      Kp ∗
      (⌜m0.1 = W64 0⌝ ∨ □ srvCIPair cl m0.1 m0.2) ∗ Rk ∗
      (∀ (p : w64 × w64) (i0 : Fs.Ino) (γo : BNames) (gx0 : GName)
          (γ0 : ApplyNames) (π0 : ApplyPhys) (Hk0 : BNames → Data → IProp GF),
        (let γA := γ0.withPh (futPhys π0 γo);
         let P0 := bootP (storage.openLimit cfg);
         let W0 : BNames → IProp GF := fun _ => mvcc.api.mvccW gx0;
         let Pk0 : BNames → IProp GF := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
           (TM0 (futPhys π0 γB) γB P0 (Ir γB) (Q γB));
         let Pkh0 : BNames → IProp GF := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
           (TM0h (γ0.withPh (futPhys π0 γB)) (futPhys π0 γB) γB P0 (Ir γB) (Q γB));
        iprop(⌜uint.Z m0.1 < uint.Z p.1 ∧ HkOk0 Hk0 ∧ π0.m0 = m0⌝ -∗
        inv applyN (consInv γA TRow.triv Lk) -∗
        Tk p.1 -∗ PostPair p -∗ Rk -∗ Kp -∗
        ExOut0 γ0 π0 gx0 γo -∗
        bViewC γo 1 (vData P0 (D, ⟨∅, W64 0⟩)) true -∗
        fkCl γo P0 D -∗
        dghostVar (futPhys π0 γo).ck (DFrac.own (1 : Qp).half) (claimOfP P0 D) -∗
        openOutMH (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 Pkh0 cfg.UnsafeNoFsync' (Qs γ0 π0) i0 (md0 γ0 π0)
          (fun γB => Pr0 (γ0.withPh (futPhys π0 γB))) Hk0 -∗ £ 1 -∗
        |NC={⊤}=> ∃ (Dj : backend.Data) (c1R : Qp) (s1R : Option Qp) (js : Fs.Ino) (FR : Fs.Ino → IProp GF),
          ⌜fracRest c1R s1R ∧ storage.snapOpensOk⌝ ∗
          □ (∀ S, G0 γ0 π0 γo S) ∗
          PostPair p ∗
          snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') p.1) c1R js FR (RecPost p.1 Dj) ∗
          ⌜metaIs Dj (p.1, metaTermOf Dj) ∧ mvcc.svKeyOk Dj⌝ ∗ (⌜p.1 = W64 0⌝ ∨ □ srvCIPair cl p.1 (metaTermOf Dj)) ∗
          (∀ γB : backend.BNames, Ir γB) ∗ (∀ γB : backend.BNames, Q γB p.1) ∗
          (∀ (πJ : ApplyPhys),
            ⌜πJ.m0 = (p.1, metaTermOf Dj) ∧ πJ.rk0 = metaRaftTermOf Dj ∧
              πJ.bP = P0 ∧ πJ.rs = γA.ci.rs⌝ -∗
            dghostVar πJ.wr (DFrac.own 1) false -∗
            dghostVar γA.bt (DFrac.own (1 : Qp).half) false -∗
            ghostVar πJ.mt (1 : Qp).half.half πJ.m0.1 -∗
            ghostVar γA.cur (1 : Qp).half.half.half γA.ph -∗
            |NC={⊤}=>
              bootOpenLawRFPTMGH R cl (fun gBoot γA => ciSaved gBoot cl γA) (GJ p.1 Dj) (TMJ p.1) (TMJh p.1)
                P0 (bmJ p.1 Dj) Dj Lk Ir Q Pr1 (HkOk1 p.1) (ExInJ p.1 Dj) ∗
              (∀ (W : IProp GF),
                batchWrites lw πJ.q πJ.m0.1 -∗
                snapCreateLawTM cl (TMJ p.1) γA πJ P0 Dj W Lk Ir Q
                  (fun γB' => Pr1 (γA.withPh (futPhys πJ γB')))) ∗
              (∀ (P : BParams) (W Pk : BNames → IProp GF),
                bkRecPartsQ cfg p.1 Dj γo ((md0 γ0 π0).at i0).tagOf s1R js FR c2 s2
                  (bmJ p.1 Dj γA πJ) (QuJ p.1 γA πJ) (QcJ p.1 γA πJ) (QrJ p.1 Dj) P W Pk) ∗
              (∀ (is i1 : Fs.Ino) (γB2 : BNames) (gxJ : GName) (HkJ : BNames → Data → IProp GF),
                openOutMH (config.backendPathOf cfg.DataDir') γB2 P0
                  (fun _ => mvcc.api.mvccW gxJ)
                  (fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
                    (TMJ p.1 (futPhys πJ γB') γB' P0 (Ir γB') (Q γB')))
                  (fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
                    (TMJh p.1 (γA.withPh (futPhys πJ γB')) (futPhys πJ γB') γB' P0 (Ir γB') (Q γB')))
                  cfg.UnsafeNoFsync' (QcJ p.1 γA πJ) i1 (bmJ p.1 Dj γA πJ is)
                  (fun γB' => Pr1 (γA.withPh (futPhys πJ γB'))) HkJ -∗
                applyThreadQ γA (1 : Qp).half.half.half ⟨m0.1, m0.1, W64 0, false⟩ -∗
                |NC={⊤ \ ↑ciN, E_swap}=>
                  applyThread γA ⟨m0.1, m0.1, W64 0, false⟩ ∗ dghostVar πJ.wr (DFrac.own 1) false ∗
                  dghostVar γA.bt (DFrac.own (1 : Qp).half) false ∗
                  ghostVar πJ.mt (1 : Qp).half.half πJ.m0.1 ∗
                  (ghostVar γA.cur (1 : Qp).half.half (futPhys πJ γB2) ={E_swap, ⊤ \ ↑ciN}=∗
                    openOutMH (config.backendPathOf cfg.DataDir') γB2 P0
                      (fun _ => mvcc.api.mvccW gxJ)
                      (fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
                        (TMJ p.1 (futPhys πJ γB') γB' P0 (Ir γB') (Q γB')))
                      (fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
                        (TMJh p.1 (γA.withPh (futPhys πJ γB')) (futPhys πJ γB') γB' P0 (Ir γB') (Q γB')))
                      cfg.UnsafeNoFsync' (QcJOut p.1 γA πJ) i1 (bmJ p.1 Dj γA πJ is)
                      (fun γB' => Pr1 (γA.withPh (futPhys πJ γB'))) HkJ)))))) ∗
      Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗ (∀ γB : backend.BNames, Q γB m0.1) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      Er err ∨
      (⌜err = GoInterface.nil⌝ ∗ WPost ∗
        ((PostEmpty ∗ Rk ∗ Kp ∗
          ∃ (gBoot : GName) (bk : bootstrappedBackend) (γ0 : ApplyNames) (π0 : ApplyPhys) (cil : Loc)
            (d : mvcc.KBReal) (i0 : Fs.Ino) (Hk : backend.BNames → backend.Data → IProp GF),
            (let γA := γ0.withPh (futPhys π0 d.γB);
            iprop(bkl ↦ bk ∗ ⌜bk.snapshot' = null ∧ (bk.beExist' = false → D = ∅) ∧ (bk.beExist' = true → xb) ∧
              bootBackendDataR γA D ∧ γA.m0 = m0 ∧ π0.m0 = m0⌝ ∗ ⌜HkOk0 Hk⌝ ∗
            backend.wbTok d.γB ∗
            lastWriteHalf γA.ph.q γA.ph.m0.1 ∗
            ExOut0 γ0 π0 d.gx d.γB ∗
            bootBackendRowsRXQSG R cfg bk gBoot TM0 γA (1 : Qp).half.half cil d cl
              (openOutMH (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
                (fun γB => batchLockInv γA (TM0 γA.ph γB d.P (Ir γB) (Q γB)))
                (fun γB => batchLockInv γA (TM0h γA γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync'
                (cond bk.beExist' (Qc0Out γ0 π0) (QcSOut γ0 π0)) i0 (md0 γ0 π0) (fun _ => Pr0 γA) (fun _ => Hk d.γB))
              (Lk := Lk) (rd := rd) ∗
            bootBackendNewInMSelTMGH (G0 γ0 π0) TM0 (TM0h γA) N γA d D ((md0 γ0 π0).at i0).tagOf
              (Ir := Ir) (Q := Q) (Pr := Pr0 γA) (Hk := Hk d.γB)))) ∨
         (∃ p : w64 × w64, PostPair p ∗
          ∃ (gBoot : GName) (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data),
            bkl ↦ bk ∗ ⌜(bk.beExist' = false → D = ∅) ∧ (bk.beExist' = true → xb) ∧ bootBackendDataR γA Dn ∧
              d.P = bootP (storage.openLimit cfg)⌝ ∗
            (∃ co : Option CSC, ownSnapCC bk.snapshot' (DFrac.own 1)
              ⟨none, some ⟨co, some p.1, some p.2, []⟩, []⟩) ∗
            backend.wbTok d.γB ∗
            ((⌜uint.Z p.1 ≤ uint.Z m0.1 ∧ Dn = D ∧ γA.m0 = m0⌝ ∗ Rk ∗ Kp ∗
                ∃ (γ0 : ApplyNames) (π0 : ApplyPhys) (i0 : Fs.Ino) (Hk : backend.BNames → backend.Data → IProp GF),
                  ⌜γA = γ0.withPh (futPhys π0 d.γB) ∧ π0.m0 = m0 ∧ HkOk0 Hk⌝ ∗
                lastWriteHalf γA.ph.q γA.ph.m0.1 ∗
                ExOut0 γ0 π0 d.gx d.γB ∗
                bootBackendRowsRXQSG R cfg bk gBoot TM0 γA (1 : Qp).half.half cil d cl
                  (openOutMH (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
                    (fun γB => batchLockInv γA (TM0 γA.ph γB d.P (Ir γB) (Q γB)))
                    (fun γB => batchLockInv γA (TM0h γA γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync'
                    (cond bk.beExist' (Qc0Out γ0 π0) (QcSOut γ0 π0)) i0 (md0 γ0 π0) (fun _ => Pr0 γA) (fun _ => Hk d.γB))
                  (Lk := Lk) (rd := rd) ∗
                bootBackendNewInMSelTMGH (G0 γ0 π0) TM0 (TM0h γA) N γA d Dn ((md0 γ0 π0).at i0).tagOf
                  (Ir := Ir) (Q := Q) (Pr := Pr0 γA) (Hk := Hk d.γB)) ∨
             (⌜uint.Z m0.1 < uint.Z p.1 ∧ γA.m0 = (p.1, metaTermOf Dn)⌝ ∗ RecPost p.1 Dn ∗
                renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') p.1)
                  (config.backendPathOf cfg.DataDir') ∗
                ∃ (γA0 : ApplyNames) (πJ : ApplyPhys) (Hk : backend.BNames → backend.Data → IProp GF) (is i1 : Fs.Ino),
                  ⌜γA = γA0.withPh (futPhys πJ d.γB) ∧ HkOk1 p.1 Hk⌝ ∗
                  lastWriteHalf γA.ph.q γA.ph.m0.1 ∗
                  ExOutJ p.1 Dn γA0 πJ d.gx d.γB ∗
                  bootBackendRowsRXQSG R cfg bk gBoot (TMJ p.1) γA (1 : Qp).half.half cil d cl
                    (openOutMH (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
                      (fun γB => batchLockInv γA (TMJ p.1 γA.ph γB d.P (Ir γB) (Q γB)))
                      (fun γB => batchLockInv γA (TMJh p.1 γA γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync'
                      (QcJOut p.1 γA0 πJ) i1 (bmJ p.1 Dn γA0 πJ is) (fun _ => Pr1 γA) (fun _ => Hk d.γB))
                    (Lk := Lk) (rd := rd) ∗
                  bootBackendNewInMSelTMGH (GJ p.1 Dn γA0 πJ) (TMJ p.1) (TMJh p.1 γA) N γA d Dn
                    ((bmJ p.1 Dn γA0 πJ is).at i1).tagOf (Ir := Ir) (Q := Q)
                    (Pr := Pr1 γA) (Hk := Hk d.γB)))))) }}

end vseSelGHSpec

section proofsGH
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

private instance vseSelGH_walSnapsAt_persistent (ps : List Loc) (snaps : List (w64 × w64)) :
    Persistent (walSnapsAt (GF := GF) ps snaps) := by unfold walSnapsAt; infer_instance

private theorem vseSelGH_walSnapsAt_lookup (ps : List Loc) (snaps : List (w64 × w64)) (k : Nat) (p : Loc)
    (hp : ps[k]? = some p) :
    walSnapsAt (GF := GF) ps snaps ⊢ walSnapIdTerm p (snaps.getD k (W64 0, W64 0)) := by
  unfold walSnapsAt
  iintro #H
  ihave %hl := BigSepL2.bigSepL2_length $$ H
  have hk : k < snaps.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.1 hp).1
  ihave Hk := BigSepL2.bigSepL2_lookup hp (List.getElem?_eq_getElem hk) $$ H
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  iexact Hk

private theorem selGH_batchLockInv_mono (γ : ApplyNames) (TM1 TM2 : MetaCI → IProp GF)
    (h : ∀ m, TM1 m ⊢ TM2 m) :
    batchLockInv (GF := GF) γ TM1 ⊢ batchLockInv γ TM2 := by
  unfold batchLockInv
  iintro ⟨%m, Hmt, Htm, Hrest⟩
  iexists m; iframe Hmt Hrest
  iapply h m $$ Htm

private theorem selGH_openOutMH_stop {path : GoString} {γ : BNames} {P : BParams}
    {W Pk Pkh : BNames → IProp GF} {nf : Bool}
    {Qc Qs : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr : BNames → GMap GoString BktData → IProp GF} {Hk : BNames → Data → IProp GF} :
    ⊢ □ (∀ y, Qc y -∗ |NC={⊤}=> Qs y) -∗ storage.openOutMH path γ P W Pk Pkh nf Qc i0 md Pr Hk -∗
      |NC={⊤}=> storage.openOutMH path γ P W Pk Pkh nf Qs i0 md Pr Hk := by
  cases md with
  | plain =>
    simp only [storage.openOutMH]
    iintro - H Hnc
    imodintro; iframe
  | crash KB IC Out gic gout γt gq h1 h2 =>
    simp only [storage.openOutMH]
    iintro #Hs ⟨Hi, ⟨%oc, HQ⟩, Hf⟩ Hnc
    imod Hs $$ %(oc, i0) HQ Hnc with ⟨Hnc, HQ⟩
    imodintro
    iframe Hnc Hi Hf
    iexists oc; iexact HQ

private theorem selGH_openOutMH_congrR {path : GoString} {γ γ' : BNames} {P P' : BParams}
    {W W' Pk Pk' Pkh Pkh' : BNames → IProp GF} {nf : Bool}
    {Qo Qo' : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr Pr' : BNames → GMap GoString BktData → IProp GF} {Hk Hk' : BNames → Data → IProp GF}
    (hγ : γ = γ') (hP : P = P') (hW : W γ = W' γ') (hPk : Pk γ = Pk' γ') (hPkh : Pkh γ = Pkh' γ')
    (hQo : Qo = Qo') (hPr : Pr γ = Pr' γ') (hHk : Hk γ = Hk' γ') :
    ⊢ storage.openOutMH path γ P W Pk Pkh nf Qo i0 md Pr Hk -∗
      storage.openOutMH path γ' P' W' Pk' Pkh' nf Qo' i0 md Pr' Hk' := by
  subst hγ hP hQo
  cases md with
  | plain => simp only [storage.openOutMH]; iintro H; iexact H
  | crash KB IC Out gic gout γt gq h1 h2 =>
    simp only [storage.openOutMH]; rw [hW, hPk, hPkh, hPr, hHk]; iintro H; iexact H

open Fs in
private theorem selGH_wp_syncBackendDir_outH (hSBD : syncBackendDir.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : cfg.DataDir'.length < 2 ^ 60)
    {γ : BNames} {P : BParams} {W Pk Pkh : BNames → IProp GF} {nf : Bool}
    {Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr : BNames → GMap GoString BktData → IProp GF} {Hk : BNames → Data → IProp GF} :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        storage.openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh nf Qo i0 md Pr Hk }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.syncBackendDir)) (Val #cfg))
    {{ RET #GoInterface.nil; storage.openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh nf Qo i0 md Pr Hk }} := by
  iintro %Φ ⟨#Hpkg, Hout⟩ HΦ
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · cases md with
    | plain =>
      isimp only [storage.openOutMH, backend.bPath, onFs_none hfs] at Hout
      icases Hout with ⟨Hf, -⟩; iexfalso; iexact Hf
    | crash KB IC Out gic gout γt gq hc1 hc2 =>
      isimp only [storage.openOutMH, onFs_none hfs] at Hout
      icases Hout with ⟨-, -, Hf, -⟩; iexfalso; iexact Hf
  obtain ⟨Sio, hino, hpS, hs1, hs2⟩ := nex.ok
  have hne : Fs.FsNoErrOn (· = config.snapDirOf cfg.DataDir') := ⟨Sio, hino, hs1, hs2, fun p _ => hpS p⟩
  imod osLogLb_0 with #Hlb
  cases md with
  | plain =>
    isimp only [storage.openOutMH, backend.bPath, onFs_some hfs, backend.nameAtF] at Hout
    icases Hout with ⟨⟨%i, Hbi, %R, %d, %b, %dq, %j, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hcp, Hn⟩, Hopt⟩
    obtain ⟨hpath, hb, hi, hfit⟩ := hp
    have hd := snap.backendPath_dir hb hpath; subst hd
    have hfd : Fs.PathFits (config.snapDirOf cfg.DataDir') :=
      Fs.pathFits_of_child (by rw [← hpath]; exact hfit)
    wp_apply (hSBD cfg R j dq qc 0 hdd hne hfd) $$ [$Hpkg $Hinv $Hsh $Hp $Hcp $Hlb] as ⟨Hp, Hcp, -⟩
    iapply HΦ
    isimp only [storage.openOutMH, backend.bPath, onFs_some hfs, backend.nameAtF]
    iframe Hopt; iexists i; iframe Hbi
    iexists R, config.snapDirOf cfg.DataDir', b, dq, j, qc, h
    iframe Hinv Hsh Hp Hcp Hn; ipureintro; exact ⟨hpath, hb, hi, hfit⟩
  | crash KB IC Out gic gout γt gq hc1 hc2 =>
    isimp only [storage.openOutMH, onFs_some hfs, backend.nameDirF] at Hout
    icases Hout with ⟨Hck, Hqo, ⟨%j, %b, %R, %d, %dq, %qc, %hp, #Hinv, #Hsh, Hp, Hcp⟩, Hino⟩
    obtain ⟨hpath, hb, hfit⟩ := hp
    have hd := snap.backendPath_dir hb hpath; subst hd
    have hfd : Fs.PathFits (config.snapDirOf cfg.DataDir') :=
      Fs.pathFits_of_child (by rw [← hpath]; exact hfit)
    wp_apply (hSBD cfg R j dq qc 0 hdd hne hfd) $$ [$Hpkg $Hinv $Hsh $Hp $Hcp $Hlb] as ⟨Hp, Hcp, -⟩
    iapply HΦ
    isimp only [storage.openOutMH, onFs_some hfs, backend.nameDirF]
    iframe Hck Hqo Hino
    iexists j, b, R, config.snapDirOf cfg.DataDir', dq, qc
    iframe Hinv Hsh Hp Hcp; ipureintro; exact ⟨hpath, hb, hfit⟩

open Fs in
private theorem selGH_wp_syncBackendDir_outLH (hSBD : syncBackendDir.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : cfg.DataDir'.length < 2 ^ 60)
    {γ : BNames} {P : BParams} {W Pk Pkh : BNames → IProp GF} {nf : Bool}
    {Qo Qs : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr : BNames → GMap GoString BktData → IProp GF} {Hk : BNames → Data → IProp GF} :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        storage.openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh nf Qo i0 md Pr Hk ∗ bootSyncLaw md Qo Qs }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.syncBackendDir)) (Val #cfg))
    {{ RET #GoInterface.nil; storage.openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh nf Qs i0 md Pr Hk }} := by
  cases md with
  | plain =>
    iintro %Φ ⟨#Hpkg, Hout, -⟩ HΦ
    wp_apply (selGH_wp_syncBackendDir_outH hSBD cfg hdd (Qo := Qo)) $$ [$Hpkg $Hout] as Hout
    iapply HΦ; simp only [storage.openOutMH]; iexact Hout
  | crash KB IC Out gic gout γt gq hc1 hc2 =>
    iintro %Φ ⟨#Hpkg, Hout, Hlaw⟩ HΦ
    rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
    · isimp only [storage.openOutMH, onFs_none hfs] at Hout
      icases Hout with ⟨-, -, Hf, -⟩; iexfalso; iexact Hf
    obtain ⟨Sio, hino, hpS, hs1, hs2⟩ := nex.ok
    have hne : Fs.FsNoErrOn (· = config.snapDirOf cfg.DataDir') := ⟨Sio, hino, hs1, hs2, fun p _ => hpS p⟩
    isimp only [bootSyncLaw, hfs] at Hlaw
    isimp only [storage.openOutMH, onFs_some hfs, backend.nameDirF] at Hout
    icases Hout with ⟨Hck, ⟨%oc, Hqo⟩, ⟨%j, %b, %R, %d, %dq, %qc, %hp, #Hinv, #Hsh, Hp, Hcp⟩, Hino⟩
    imod Hlaw $$ Hqo with ⟨%n, #Hlb, Hw⟩
    obtain ⟨hpath, hb, hfit⟩ := hp
    have hd := snap.backendPath_dir hb hpath; subst hd
    have hfd : Fs.PathFits (config.snapDirOf cfg.DataDir') :=
      Fs.pathFits_of_child (by rw [← hpath]; exact hfit)
    wp_apply (hSBD cfg R j dq qc n hdd hne hfd) $$ [$Hpkg $Hinv $Hsh $Hp $Hcp $Hlb] as ⟨Hp, Hcp, #Hcm⟩
    iapply HΦ
    isimp only [storage.openOutMH, onFs_some hfs, backend.nameDirF]
    iframe Hck Hino
    isplitl [Hw]
    · iexists oc; iapply Hw $$ Hcm
    iexists j, b, R, config.snapDirOf cfg.DataDir', dq, qc
    iframe Hinv Hsh Hp Hcp; ipureintro; exact ⟨hpath, hb, hfit⟩

/-- **Restart-guard `SetBackend.specNC` boot-swap combinator**:
takes `ghostVar π'.mt (1/4) π'.m0.1` on the stack, extracts `applyThread γ s ∗ dghostVar π'.wr 1 false ∗
dghostVar γ.bt (1/2) false ∗ ghostVar π'.mt (1/4) π'.m0.1` from `restartPendingGuard` via `Hswap`,
recombines `π'.mt` to `(1/2)`, runs `ci_swap_bootR_E` with `dghostVar γ.bt (1/2) false` (= `bootTok γ`),
and returns `applyThreadQ (γ.withPh π') (1/4) s' ∗ bootTok γ ∗ P_out`. -/
theorem wp_ci_swapBoot_au_rt (hSBNC : consistentIndex.SetBackend.specNC (GF := GF) (hG := hG))
    (E_swap : CoPset) (hE_swap : (↑applyN : CoPset) ⊆ E_swap)
    (CP : w64 → w64 → w64 → IProp GF)
    (γ : ApplyNames) (ci : Loc) (s s' : ApplyState) (π' : ApplyPhys) (j : Nat) (γc : GName)
    (b be : GoInterface) (rt x : w64)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh π') s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π'.m0.1) (hp' : s'.p = π'.m0.1) (Lk : TLink GF := TLink.triv)
    (P_in P_out : IProp GF) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI ci γ.ci CP ∗ inv applyN (consInv γ TRow.triv Lk) ∗ ghostVar γ.mt (1 : Qp).half x ∗
        ciOwner ci b ∗ ciRaftTerm γ.ci rt ∗
        ghostVar π'.mt (1 : Qp).half.half π'.m0.1 ∗ lsOwn π' ∗ token γc ∗
        monoListIdxOwn γ.fut j (π', γc) ∗ P_in ∗
        (P_in -∗ |NC={⊤ \ ↑ciN, E_swap}=>
          applyThread γ s ∗ dghostVar π'.wr (DFrac.own 1) false ∗
          dghostVar γ.bt (DFrac.own (1 : Qp).half) false ∗
          ghostVar π'.mt (1 : Qp).half.half π'.m0.1 ∗
          (ghostVar γ.cur (1 : Qp).half.half π' ={E_swap, ⊤ \ ↑ciN}=∗ P_out))) -∗
      (applyThreadQ (γ.withPh π') (1 : Qp).half.half s' ∗ applyRegd (γ.withPh π') ∗ futStash π' ∗
        bootTok γ ∗ ciOwner ci be ∗ ciRaftTerm γ.ci rt ∗ P_out -∗ Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty @!! go!"SetBackend"))
        (Val #be)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hx, Hown, Hrt, HmtA, Hls, Htc, #Hidx, Hpin, Hswap⟩ HΦ
  iapply (hSBNC ci γ.ci CP b be rt) $$ [Hown Hrt] [HΦ Hx HmtA Hls Htc Hpin Hswap]
  · iframe Hpkg Hci Hown Hrt
  iintro Hnc
  imod Hswap $$ Hpin Hnc with ⟨Hnc, Hst, Hwr', Hbt, HmtB, Hclose⟩
  ihave Hmt : ghostVar π'.mt (1 : Qp).half π'.m0.1 $$ [HmtA HmtB]
  · iapply (ghostVar_split_half π'.mt (1 : Qp).half π'.m0.1).2 $$ [$HmtA $HmtB]
  ihave Htok : bootTok γ $$ [Hbt]
  · iunfold bootTok; iexact Hbt
  imod (ci_swap_bootR_E E_swap hE_swap γ s s' π' j γc
      iprop(|={E_swap, ⊤ \ ↑ciN}=> ciOwner ci be -∗ ciRaftTerm γ.ci rt -∗ Φ #())
      x hk' hps' hok hle hp' Lk)
    $$ Hinv Htok Hx Hst Hmt Hwr' Hls Htc Hidx [HΦ Hclose] with ⟨%k0, Hk, Hkback⟩
  · iintro Hst' #Hreg' Hfs' Htok
    icases (applyThread_splitQ (γ.withPh π') s').1 $$ Hst' with ⟨HstQ, HcurQ⟩
    imod Hclose $$ HcurQ with Hpout
    imodintro
    iintro Hown Hrt
    iapply HΦ
    iframe HstQ Hreg' Hfs' Htok Hown Hrt Hpout
  imodintro
  iframe Hnc
  iexists k0
  iframe Hk
  iintro Hk0
  imod Hkback $$ Hk0 with Hres
  imod Hres with Hres
  imodintro; iexact Hres

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 100000 in
/-- `recoverSnapshot.wp_proofVseSelTMGH` for any predicate of the error (p2-su-err). -/
theorem recoverSnapshot.wp_proofVseSelTMGHErr (Er : GoInterface → IProp GF) [hA : ErrAny Er] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E_swap : CoPset) (hE_swap : (↑applyN : CoPset) ⊆ E_swap)
    (WPre : Bool → IProp GF) (WPost PostEmpty : IProp GF) (PostPair : w64 × w64 → IProp GF)
    (Tk : w64 → IProp GF)
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hVSE : wal.ValidSnapshotEntries.specVseSelGHErr Er (GF := GF) (hG := hG) cfg WPre WPost PostEmpty PostPair Tk)
    (hNSE : newestSnapshotEntry.spec (GF := GF) (hG := hG))
    (hGT : ∀ [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.spec (GF := GF) (hG := hG))
    (hGI : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.spec (GF := GF) (hG := hG))
    (hClone : proto.CloneWalCs.spec (GF := GF) (hG := hG))
    (hMGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hSize : proto.SizeSnapshot.spec (GF := GF) (hG := hG))
    (hCSS : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hRSB : storage.RecoverSnapshotBackend.specPrInGHWith (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hSBNC : consistentIndex.SetBackend.specNC (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG)) :
    recoverSnapshot.specVseSelTMGHErr Er (GF := GF) (hG := hG) cfg E_swap WPre WPost PostEmpty PostPair Tk := by
  intro _ _ _inj bo hk cil beExist CP γA s rt γo Po P0 W0 Pk0 X Y t TM1 TM1h Pn Rh Lk c2 s2 Tie Pr0 RecOk
    hdd hdne hws hbe hc2 hrel1
  wp_start as ⟨#Hzlg, HWpre, #HisCI, #Hinv, Hst, Hown, Hrt, Htok, #HW0, #Hsup, Hslot, HRh, Hrec, #Htie⟩
  ihave ⟨Hslot, #HbM⟩ : iprop((if beExist then metaSlot γo Po bo else iprop(True)) ∗
      □ (if beExist then bootMetaAt γA γo Po bo (rsbBe bo) else iprop(True))) $$ [Hslot]
  · cases beExist
    · simp only [Bool.false_eq_true, ↓reduceIte]
      isplitl
      · itrivial
      · imodintro; itrivial
    · simp only [↓reduceIte]
      icases Hslot with ⟨Hsl, #Hb⟩
      iframe Hsl
      imodintro; iexact Hb
  ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hwpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hrpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hppkg : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  wp_auto_lc 1
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' hdne) $$ [$Hcfgpkg $DedicatedWALDirF] as -
  wp_apply (hVSE beExist γA γo Po bo (rsbBe bo) hbe) $$ [HWpre] as %sl %err ⟨HWpost, Hr⟩
  · iframe HWpre; iframe #
  cases err with
  | ok ti =>
    wp_auto
    iapply HΦ
    iframe Htok HWpost
    ileft
    iframe Hst Hown Hrt Hslot HRh
    icases Hr with (He | ⟨%h, -⟩)
    · iframe He; ipureintro; exact ⟨rfl, rfl⟩
    · cases h
  | nil =>
  icases Hr with (He | ⟨-, %ps, %snaps, #Hsl, #Hsn, (⟨%hemp, Hpe⟩ | ⟨%p, %hp, Hpp, HT⟩)⟩)
  · ihave %hne := hA.ne _ $$ He
    exact absurd rfl hne
  · subst hemp
    ihave %hl : ⌜ps.length = 0⌝ $$ []
    · unfold walSnapsAt; iapply BigSepL2.bigSepL2_length $$ Hsn
    ihave %Hsll := ownSlice_len $$ Hsl
    try wp_auto
    wp_if_destruct
    · exfalso; obtain ⟨h1, h2⟩ := Hsll; word
    try wp_auto
    wp_apply hInfo
    · iexact Hzlg
    try wp_auto
    iapply HΦ
    iframe Htok HWpost
    iright; ileft
    iframe Hpe Hst Hown Hrt Hslot HRh
    ipureintro
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨hsne, hsnp⟩ := hp
    ihave %hl : ⌜ps.length = snaps.length⌝ $$ []
    · unfold walSnapsAt; iapply BigSepL2.bigSepL2_length $$ Hsn
    ihave %Hsll := ownSlice_len $$ Hsl
    have hlpos : 0 < ps.length := by rw [hl]; exact List.length_pos_iff.2 hsne
    try wp_auto
    wp_if_destruct
    rotate_left
    · exfalso; apply Hif; word
    wp_apply (hNSE sl ps snaps) $$ [Hsl Hsn]
    · iframe #
    try wp_auto
    have hmx := newestSnapIdx_max snaps hsne
    have hpair := newestSnapIdx_pair snaps hsne
    rw [hsnp] at hpair
    injection hpair with hpair
    generalize hf : newestSnapIdx snaps = f at hmx hpair ⊢
    have hfl : f < ps.length := by omega
    obtain ⟨y, hy⟩ : ∃ y, ps[f]? = some y := ⟨_, List.getElem?_eq_getElem hfl⟩
    ihave #Hy : walSnapIdTerm (GF := GF) y p $$ []
    · rw [hpair]; iapply vseSelGH_walSnapsAt_lookup ps snaps f y hy $$ Hsn
    have hf0 : 0 ≤ sint.Z (W64 (f : Int)) := by word
    have hfs : (sint.Z (W64 (f : Int))).toNat = f := by word
    have hfb : 0 ≤ sint.Z (W64 (f : Int)) ∧ sint.Z (W64 (f : Int)) < sint.Z sl.len := by
      obtain ⟨h1, h2⟩ := Hsll; constructor <;> word
    simp only [hfb, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index (t := go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty)
      sl (sint.Z (W64 (f : Int))) ps DFrac.discard y hf0) $$ [Hsl] as -
    · iframe #; ipureintro; rw [hfs]; exact hy
    wp_apply (hGT y p) $$ [Hy]
    · iexact Hy
    try wp_auto
    irename «$v0» => HTc
    generalize «$v0_ptr» = ptT
    simp only [hfb, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index (t := go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty)
      sl (sint.Z (W64 (f : Int))) ps DFrac.discard y hf0) $$ [Hsl] as -
    · iframe #; ipureintro; rw [hfs]; exact hy
    wp_apply (hGI y p) $$ [Hy]
    · iexact Hy
    try wp_auto
    irename «$v1» => HIc
    generalize «$v1_ptr» = ptI
    irename «$v0» => Hmd
    generalize «$v0_ptr» = pm
    irename «$r0» => Hsnp
    generalize «$r0_ptr» = sn
    ipersist HTc
    ipersist HIc
    ihave %Hpmn := typedPointsto_not_null $$ Hmd
    ihave %Hsnn := typedPointsto_not_null $$ Hsnp
    icases typedPointsto_split _ _ _ $$ Hmd with Hmd
    icases typedPointsto_split _ _ _ $$ Hsnp with Hsnp
    simp only [TypedPointsto.typedPointstoDef]
    icases Hmd with ⟨mstate, mCS, mIdx, mTerm, muf, msc, -⟩
    icases Hsnp with ⟨sstate, sData, sMeta, suf, ssc, -⟩
    ihave #Hy' := Hy
    iunfold walSnapIdTerm at Hy'
    icases Hy' with ⟨%c, #Hroc, %hc⟩
    iunfold walSnapRoC at Hroc
    icases Hroc with ⟨%rpi, %rpt, %rpc, %hyn, #HyI, #HyIc, #HyT, #HyTc, #HyC, #HyCc, #Hyh⟩
    ihave %hpcn := walCsOptRoC_null rpc c.confState $$ HyCc
    try wp_auto
    simp only [hfb, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index (t := go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty)
      sl (sint.Z (W64 (f : Int))) ps DFrac.discard y hf0) $$ [Hsl] as -
    · iframe #; ipureintro; rw [hfs]; exact hy
    try wp_auto
    wp_join iprop(∃ (pcs : Loc) (co : Option CSC),
        pm.[raftpb.SnapshotMetadata, go!"ConfState"] ↦ pcs ∗ csOptCC pcs (DFrac.own 1) co ∗
        walSnaps_ptr ↦ sl ∗ idx_ptr ↦ W64 (f : Int) ∗ snapshot_ptr ↦ sn ∗
        sn.[raftpb.Snapshot, go!"Metadata"] ↦ pm) with [mCS walSnaps idx snapshot sMeta]
      as ⟨%pcs, %co, mCS, Hcs, walSnaps, idx, snapshot, sMeta⟩
    · iexists null, none
      iframe
      simp only [csOptCC]
      try (ipureintro; trivial)
    · try wp_auto
      try simp only [hfb, _root_.and_self, ↓reduceIte]
      wp_apply (wp_load_slice_index (t := go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty)
        sl (sint.Z (W64 (f : Int))) ps DFrac.discard y hf0) $$ [Hsl] as -
      · iframe #; ipureintro; rw [hfs]; exact hy
      try wp_auto
      obtain ⟨cs0, hcs0⟩ : ∃ cs0, c.confState = some cs0 := by
        cases h : c.confState with
        | none => exact absurd (hpcn.2 h) Hif
        | some cs0 => exact ⟨cs0, rfl⟩
      ihave #Hcs0 : walCsRoC (GF := GF) rpc cs0 $$ []
      · have e : walCsOptRoC (GF := GF) rpc (some cs0) = walCsRoC rpc cs0 := rfl
        rw [← e, ← hcs0]; iexact HyCc
      wp_apply (hClone rpc cs0) $$ [Hcs0] as %p' Hp'
      · iframe #
      try wp_auto
      wp_join_done
      iexists p', some cs0.csc
      iframe
      simp only [csOptCC]
      ileft; iexact Hp'
    ihave Hnil1 : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
    · iapply ownSlice_nil
    imod pbMsg_alloc raftpb.SnapshotMetadata pm _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [mstate msc muf Hnil1] with #Hpbm
    · iframe
    ihave Hsm : smOptCC (GF := GF) pm (DFrac.own 1) (some (⟨co, some p.1, some p.2, []⟩ : SnapMetaC))
        $$ [mCS Hcs mIdx mTerm]
    · simp only [smOptCC, smPtsCC, optCell]
      iexists pcs, ptI, ptT
      isplitr
      · ipureintro; exact Hpmn
      iframe; iframe #
    ihave Hnil2 : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
    · iapply ownSlice_nil
    imod pbMsg_alloc raftpb.Snapshot sn _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [sstate ssc suf Hnil2] with #Hpbs
    · iframe
    wp_apply hMGI $$ [$Hrpb $Hsm] as Hsm
    wp_apply hU64 as %f1 -
    try (· iframe #)
    ihave Hsa : ownSnapCC (GF := GF) sn (DFrac.own 1)
        (⟨none, some (⟨co, some p.1, some p.2, []⟩ : SnapMetaC), []⟩ : SnapC) $$ [sData sMeta Hsm]
    · simp only [ownSnapCC, bytesCC, smOptCC]
      iexists slice.nil, pm
      isplitr
      · ipureintro; exact Hsnn
      iframe; iframe #
      try (ipureintro; rfl)
    try wp_auto
    wp_apply hSize $$ [$Hppkg $Hsa] as %n Hsa
    wp_apply hInt as %f2 -
    try (· iframe #)
    isimp only [ownSnapCC, bytesCC, smOptCC, smPtsCC] at Hsa
    icases Hsa with ⟨%ds', %pm', %-, sData, %Hds', sMeta, ⟨%pc', %pi', %pt', %Hpmn', HC', Hc', HI', #cI', HT', #cT', #Hpb'⟩, -⟩
    try wp_auto
    wp_apply hCSS $$ [$Hrpb $Hc'] as %str Hc'
    wp_apply hStr as %f3 -
    try (· iframe #)
    try wp_auto
    wp_apply hInt as %f4 -
    try (· iframe #)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    try wp_auto
    wp_apply hInfo
    try (· iframe #)
    try wp_auto
    wp_if_destruct
    · exfalso; simp_all
    ihave Hsm : smOptCC (GF := GF) pm' (DFrac.own 1) (some (⟨co, some p.1, some p.2, []⟩ : SnapMetaC))
        $$ [HC' Hc' HI' HT']
    · simp only [smOptCC, smPtsCC]
      iexists pc', pi', pt'
      isplitr
      · ipureintro; exact Hpmn'
      iframe; iframe #
    ihave #Hview := pureMeta_open_eq (GF := GF) γA.m0 (⊤ \ ↑applyN)
    icases (applyThreadQ_split γA (1 : Qp).half.half s).1 $$ Hst with ⟨Hst8, Hcu8⟩
    ihave ⟨HRpre, HstF⟩ : iprop((if beExist then
          iprop(isMetaBackend (rsbBe bo) (⊤ \ ↑applyN) (pureMeta γA.m0)
              iprop(metaSlot γo Po bo ∗ applyThreadQ γA (1 : Qp).half.half.half s)
              iprop(metaBL γA γo Po bo Loc.null (default : backend.DBNames) ((∅ : backend.Data), (⟨∅, W64 0⟩ : backend.RBuf)) ∗
                applyThreadQ γA (1 : Qp).half.half.half s) ∗
            iprop(metaSlot γo Po bo ∗ applyThreadQ γA (1 : Qp).half.half.half s) ∗
            □ (|={⊤, ⊤ \ ↑applyN}=> ∃ m : MetaCI, pureMeta γA.m0 m ∗ ⌜m.1 = γA.m0.1⌝ ∗
              (pureMeta γA.m0 m ={⊤ \ ↑applyN, ⊤}=∗ True)))
         else iprop(⌜γA.m0.1 = W64 0⌝)) ∗
        (if beExist then iprop(True) else applyThreadQ γA (1 : Qp).half.half.half s)) $$ [Hslot Hst8]
    · cases beExist
      · simp only [Bool.false_eq_true, ↓reduceIte]
        iframe Hst8
        ipureintro; exact hbe rfl
      · simp only [↓reduceIte]
        ihave #Hg := bootMetaAt_gateQ γA (1 : Qp).half.half.half γo Po bo (rsbBe bo) s hws (Lk := Lk) $$ Hinv HbM
        iframe Hg Hslot Hst8 Hview
    ihave Hrd : iprop(|NC={⊤}=> ∃ (π1 : ApplyPhys) (D1 : Data) (G1 : BNames → Data → IProp GF)
        (W1 : BNames → IProp GF) (Ex1 : BNames → IProp GF)
        (γd1 : VDB) (R1 K1 Rh1 : IProp GF) (Ir1 : BNames → IProp GF) (Qm1 : BNames → w64 → IProp GF)
        (bm1 : Fs.Ino → BModeF HasLC.hasLC GF)
        (Qc1 Qo1 Qo1' : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qr1 : Fs.Ino → IProp GF)
        (c1' : Qp) (s1' : Option Qp) (F1 : Fs.Ino → IProp GF)
        (Pr1 : BNames → GMap GoString BktData → IProp GF) (Hk1 : BNames → Data → IProp GF),
        ⌜fracRest c1' s1' ∧
          (uint.Z γA.m0.1 < uint.Z p.1 →
            π1.m0.1 = p.1 ∧ storage.snapOpensOk ∧ RecOk p D1 π1 G1 W1 Ex1 R1 K1 bm1 Qc1 Qo1' Qr1 Ir1 Qm1 Pr1 Hk1) ∧
          (uint.Z p.1 ≤ uint.Z γA.m0.1 → Rh1 = iprop(Rh ∗ ghostVar γA.cur (1 : Qp).half.half.half γA.ph ∗ bootTok γA))⌝ ∗
        PostPair p ∗ Rh1 ∗
        (⌜uint.Z γA.m0.1 < uint.Z p.1⌝ -∗ (if beExist then metaSlot γo Po bo else iprop(True)) -∗ Rh1 -∗
          recSnapPreMPrSelTMGH G1 cfg bo hk (SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)) γo P0 W0 Pk0 X Y t
            (TM1 p.1) (TM1h p.1) γA π1 Pn D1 W1 γd1 R1 CP rt K1 c1' s1' F1 c2 s2 bm1 Qc1 Qo1 Qr1 Ir1 Qm1
            (Tie (SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)).Index') Pr0 Pr1 Hk1 Ex1) ∗
        (⌜uint.Z γA.m0.1 < uint.Z p.1⌝ -∗
          ∀ (is i0 : Fs.Ino) (γB : BNames),
            openOutMH (config.backendPathOf cfg.DataDir') γB Pn W1
              (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                (TM1 p.1 (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
              (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                (TM1h p.1 (γA.withPh (futPhys π1 γB)) (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
              cfg.UnsafeNoFsync' Qo1 i0 (bm1 is) Pr1 Hk1 -∗
            applyThreadQ γA (1 : Qp).half.half.half s -∗
            |NC={⊤ \ ↑ciN, E_swap}=>
              applyThread γA s ∗ dghostVar π1.wr (DFrac.own 1) false ∗
              dghostVar γA.bt (DFrac.own (1 : Qp).half) false ∗
              ghostVar π1.mt (1 : Qp).half.half π1.m0.1 ∗
              (ghostVar γA.cur (1 : Qp).half.half (futPhys π1 γB) ={E_swap, ⊤ \ ↑ciN}=∗
                openOutMH (config.backendPathOf cfg.DataDir') γB Pn W1
                  (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                    (TM1 p.1 (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
                  (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                    (TM1h p.1 (γA.withPh (futPhys π1 γB)) (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
                  cfg.UnsafeNoFsync' Qo1' i0 (bm1 is) Pr1 Hk1)))
        $$ [Hpp HT HRh Hcu8 Htok Hrec Hlc1]
    · by_cases hltp : uint.Z γA.m0.1 < uint.Z p.1
      · icases HT with (HT | %hle)
        rotate_left
        · exfalso; omega
        have hmdI : (SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)).Index' = p.1 := rfl
        iintro Hnc
        iunfold bootTok at Htok
        imod Hrec $$ %p %(SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC))
            %(⟨hmdI, hltp⟩ : _ ∧ _) HT Hpp HRh Hcu8 Htok Hlc1 Hnc
          with ⟨Hnc, %π1, %D1, %G1, %W1, %Ex1, %γd1, %R1, %K1, %c1R, %s1R, %FR, %bm1, %Qc1, %Qo1, %Qo1', %Qr1,
            %Ir1, %Qm1, %Pr1, %Hk1, %hπ1, Hpp, HW, Hsw1⟩
        imodintro
        iframe Hnc Hpp
        iexists π1, D1, G1, W1, Ex1, γd1, R1, K1, iprop(True), Ir1, Qm1, bm1, Qc1, Qo1, Qo1', Qr1, c1R, s1R, FR, Pr1, Hk1
        isplitr
        · ipureintro
          exact ⟨hπ1.2.1, fun _ => ⟨hπ1.1, hπ1.2.2.1, hπ1.2.2.2⟩, fun h => absurd h (by omega)⟩
        isplitr; · itrivial
        isplitl [HW]
        · iintro %_ Hsl -
          iapply HW $$ Hsl
        iintro %_
        iexact Hsw1
      · iintro Hnc
        imodintro
        iframe Hnc Hpp
        iexists γA.ph, ∅, (fun _ _ => iprop(True)), (fun _ => iprop(True)), (fun _ => iprop(True)),
          γo.db, iprop(True), iprop(True),
          iprop(Rh ∗ ghostVar γA.cur (1 : Qp).half.half.half γA.ph ∗ bootTok γA),
          (fun _ => iprop(True)), (fun _ _ => iprop(True)), (fun _ => .plain),
          (fun _ => iprop(True)), (fun _ => iprop(True)), (fun _ => iprop(True)), (fun _ => iprop(True)),
          c2, s2, (fun _ => iprop(True)),
          (fun _ _ => iprop(True)), (fun _ _ => iprop(True))
        isplitr
        · ipureintro; exact ⟨hc2, fun h => absurd h hltp, fun _ => rfl⟩
        isplitl [HRh Hcu8 Htok]
        · iframe HRh Hcu8 Htok
        isplitr
        · iintro %h; exfalso; exact hltp h
        iintro %h; exfalso; exact hltp h
    iapply (wp_ncfupd _ _ rfl)
    iintro Hnc
    imod Hrd $$ Hnc with ⟨Hnc, %π1, %D1, %G1, %W1, %Ex1, %γd1, %R1, %K1, %Rh1, %Ir1, %Qm1, %bm1, %Qc1, %Qo1, %Qo1', %Qr1,
      %c1', %s1', %F1, %Pr1, %Hk1, %hrd, Hpp, HRh1, Hwand1, Hsw1⟩
    imodintro
    iframe Hnc
    wp_apply (hRSB G1 cfg bo sn pm' hk (DFrac.own 1) (DFrac.own 1)
        (SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC))
        (some (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)) beExist γA.m0.1 (⊤ \ ↑applyN) (pureMeta γA.m0)
        iprop(metaSlot γo Po bo ∗ applyThreadQ γA (1 : Qp).half.half.half s)
        iprop(metaBL γA γo Po bo Loc.null (default : backend.DBNames) ((∅ : backend.Data), (⟨∅, W64 0⟩ : backend.RBuf)) ∗
          applyThreadQ γA (1 : Qp).half.half.half s)
        γo P0 W0 Pk0 X Y t Pn D1 W1
        (fun γB => batchLockInv (γA.withPh (futPhys π1 γB)) (TM1 p.1 (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
        (fun γB => batchLockInv (γA.withPh (futPhys π1 γB)) (TM1h p.1 (γA.withPh (futPhys π1 γB)) (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
        (snapOpenKR_TMGH G1 (TM1 p.1) γA π1 Pn D1 Ir1 Qm1 Pr1 Ex1) γd1 R1
        iprop((ghostVar π1.mt (1 : Qp).half.half π1.m0.1 ∗ lsOwn π1 ∗
            □ (bootIdx γA.reg γA.dn π1.m0.1 -∗ ⌜π1.m0.1 = W64 0⌝ ∨ □ CP π1.m0.1 π1.m0.2 rt) ∗ K1) ∗
          applyThreadQ γA (1 : Qp).half.half.half s)
        iprop(Rh1 ∗ (if beExist then iprop(True) else applyThreadQ γA (1 : Qp).half.half.half s))
        c1' s1' F1 c2 s2 bm1 Qc1 Qo1 Qr1
        (Tie (SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)).Index')
        Pr0 Pr1 Hk1
        (fun γB => selGH_batchLockInv_mono _ _ _ (hrel1 p.1 _ _ _ _ _ _))
        hdd rfl hrd.1 hc2)
      $$ [sMeta Hsm HRpre HRh1 HstF Hwand1] as %be' %err' ⟨sMeta, Hsm, Hr⟩
    · iframe sMeta Hsm HRpre HRh1 HstF; iframe #
      isplitl [Hwand1]
      · iintro %hlt HRT ⟨HRh, HstF⟩
        ihave ⟨HsB, HstB⟩ : iprop((if beExist then metaSlot γo Po bo else iprop(True)) ∗
            applyThreadQ γA (1 : Qp).half.half.half s) $$ [HRT HstF]
        · cases beExist
          · simp only [Bool.false_eq_true, ↓reduceIte]
            isplitr; · itrivial
            iexact HstF
          · simp only [↓reduceIte]; iexact HRT
        ihave Hp := Hwand1 $$ %hlt HsB HRh
        iunfold recSnapPreMPrSelTMGH at Hp
        icases Hp with ⟨Hrec, Hmt, Hls, #Hsp, HKr⟩
        iframe Hrec Hmt Hls HKr HstB Hsp
      iintro !> %D0 %hlt ⟨Hsv, HK, HstK⟩
      imod Htie $$ %(SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)).Index' %D0 %hlt [Hsv HstK]
        with ⟨Hsv, HstK, %ht⟩
      · iframe Hsv HstK
      imodintro
      iframe Hsv HK HstK
      ipureintro; exact ht
    try dsimp only at *
    icases Hr with (⟨%hsk, HRT, HRh1, HstF⟩ | ⟨%hlt, HY, ⟨⟨Hmt, Hls, #Hsp, HK1⟩, Hst8⟩, ⟨%D0, Hsv, Hcl⟩, Hres⟩)
    · -- Skip recovery
      obtain ⟨hle, rfl, rfl⟩ := hsk
      have hlep : uint.Z p.1 ≤ uint.Z γA.m0.1 := by simpa [SnapMetaC.model] using hle
      obtain rfl := hrd.2.2 hlep
      icases HRh1 with ⟨HRh1, Hcu8, Htok⟩
      ihave ⟨Hslot, Hst8⟩ : iprop((if beExist then metaSlot γo Po bo else iprop(True)) ∗
          applyThreadQ γA (1 : Qp).half.half.half s) $$ [HRT HstF]
      · cases beExist
        · simp only [Bool.false_eq_true, ↓reduceIte]; iframe HstF
        · simp only [↓reduceIte]; iexact HRT
      ihave Hst : applyThreadQ γA (1 : Qp).half.half s $$ [Hst8 Hcu8]
      · iapply (applyThreadQ_split γA (1 : Qp).half.half s).2 $$ [$Hst8 $Hcu8]
      try wp_auto
      wp_apply (vse_wp_ci_resetQ hSB γA (1 : Qp).half.half cil CP s (rsbBe bo) (rsbBe bo) rt hws Lk)
        $$ [Hst Hown Hrt Htok] as ⟨Hst, Hown, Hrt, Htok⟩
      · iframe Hst Hown Hrt Htok; iframe #
      cases beExist
      · have h0 : γA.m0.1 = W64 0 := hbe rfl
        ihave Hsnap : iprop(∃ co' : Option CSC, ownSnapCC sn (DFrac.own 1)
            ⟨none, some ⟨co', some p.1, some p.2, []⟩, []⟩) $$ [sData sMeta Hsm]
        · iexists co
          iunfold ownSnapCC
          iexists ds', pm'
          isplitr; · ipureintro; exact Hsnn
          iframe sData sMeta Hsm Hpbs
          simp only [bytesCC]; ipureintro; exact Hds'
        try wp_auto
        iapply HΦ
        iframe Htok HWpost
        iright; iright
        isplitr; · ipureintro; rfl
        iexists p
        iframe Hpp Hsnap
        ileft
        rw [h0]
        iframe Hst Hown Hrt Hslot HRh1
        ipureintro
        rw [← h0]; exact ⟨hlep, rfl⟩
      · simp only [↓reduceIte]
        ihave Hat := applyMetaAt_of_boot γA γo Po bo (rsbBe bo) $$ [Hslot HbM]
        · iframe Hslot HbM
        try wp_auto
        wp_apply (wp_ci_getAtQ hCIg CP γA (1 : Qp).half.half cil γo Po bo (rsbBe bo) rt { s with k := W64 0 } hws.1 Lk
            (bootTok γA) (lkMoveK_boot γA Lk))
          $$ [Hst Hown Hat Hrt Htok] as ⟨Hst, Hown, Hat, Hrt, Htok⟩
        · iframe Hst Hown Hat Hrt Htok; iframe #
          icases Hsup with (%h | #h)
          · ileft; ipureintro; intro _; exact h
          · iright; iexact h
        try wp_auto
        wp_apply hMGI $$ [$Hrpb $Hsm] as Hsm
        ihave Hsnap : iprop(∃ co' : Option CSC, ownSnapCC sn (DFrac.own 1)
            ⟨none, some ⟨co', some p.1, some p.2, []⟩, []⟩) $$ [sData sMeta Hsm]
        · iexists co
          iunfold ownSnapCC
          iexists ds', pm'
          isplitr; · ipureintro; exact Hsnn
          iframe sData sMeta Hsm Hpbs
          simp only [bytesCC]; ipureintro; exact Hds'
        try rw [show ((Option.map SnapMetaC.model (some (⟨co, some p.1, some p.2, []⟩ : SnapMetaC))).getD metaZero).Index' = p.1 from rfl]
        try wp_auto
        have hc : ¬ (uint.Z (ciEff γA (W64 0)) < uint.Z p.1) := by
          simp only [ciEff, ↓reduceIte]; word
        rw [show decide (uint.Z (ciEff γA (W64 0)) < uint.Z p.1) = false from decide_eq_false hc]
        try wp_auto
        have hsl : stLoaded γA { k := W64 0, p := s.p, eff := s.eff, pending := s.pending } =
            { s with k := γA.m0.1 } := by simp [stLoaded]
        rw [hsl]
        iunfold applyMetaAt at Hat
        icases Hat with ⟨-, Hslot, -⟩
        iapply HΦ
        iframe Htok HWpost
        iright; iright
        isplitr; · ipureintro; rfl
        iexists p
        iframe Hpp Hsnap
        ileft
        iframe Hst Hown Hrt Hslot HRh1
        ipureintro; exact ⟨hlep, rfl⟩
    · -- Recovery arm
      have hltp : uint.Z γA.m0.1 < uint.Z p.1 := by simpa [SnapMetaC.model] using hlt
      obtain ⟨hπ1, hsok', hrecOk⟩ := hrd.2.1 hltp
      icases Hcl with (Hcl | %hcl)
      rotate_left
      · exact absurd hsok'.2.2 hcl
      icases Hres with (⟨%herr, %is, %b, %γB, %i0, %hbe', Hnew, #HhkAt, Hpath, HR', #Hbfile, Hren⟩ | ⟨%herr, -, -⟩)
      rotate_left
      · obtain ⟨-, -, ss, hss⟩ := herr
        exact absurd ⟨hsok'.1 ss, hsok'.2.1 _ _⟩ hss
      subst herr hbe'
      try wp_auto
      iunfold newPostKMGInH at Hnew
      icases Hnew with ⟨#HnBS, #HnSC, HnK, HnV, HnH, HnRB, HnRd, HnDl, HnFk, HnSr, HnTok, HnOk⟩
      iunfold snapOpenKR_TMGH at HnK
      icases HnK with ⟨HnK, HmetaNG, HEx1⟩
      iunfold snapOpenKR_TM at HnK
      icases HnK with ⟨HnCls, HnCk, -, %jf, %γcf, Htcf, #Hidxf⟩
      let π' := futPhys π1 γB
      have hok : stOk (γA.withPh (futPhys π1 γB)) ⟨W64 0, π1.m0.1, W64 0, false⟩ := by
        refine ⟨?_, ?_⟩ <;> simp only [ciEff, ↓reduceIte] <;> word
      have hle' : uint.Z (ciEff γA s.k) ≤ uint.Z (futPhys π1 γB).m0.1 := by
        rw [bootWinSt_ciEff hws]
        show uint.Z γA.m0.1 ≤ uint.Z π1.m0.1
        rw [hπ1]; word
      iunfold bStopView at Hsv
      icases Hsv with ⟨HWv, HPk0v, Hsv⟩
      ihave Hsv : bStopView (GF := GF) γo P0 W0 iprop(True) D0 $$ [HWv Hsv]
      · iunfold bStopView; iframe HWv Hsv
      ihave ⟨%x, Hx⟩ := HW0 $$ HPk0v
      ihave Hls : lsOwn (GF := GF) (futPhys π1 γB) $$ [Hls]
      · iunfold lsOwn; iunfold lsOwn at Hls; iexact Hls
      ihave Hsw1 := Hsw1 $$ %hltp %is %i0 %γB
      wp_apply (wp_ci_swapBoot_au_rt hSBNC E_swap hE_swap CP γA cil s ⟨W64 0, π1.m0.1, W64 0, false⟩
          (futPhys π1 γB) jf γcf (rsbBe bo) (rsbBe b) rt x rfl rfl hok hle'
          (by first | rfl | simp [futPhys]) Lk
          iprop(openOutMH (config.backendPathOf cfg.DataDir') γB Pn W1
              (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                (TM1 p.1 (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
              (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                (TM1h p.1 (γA.withPh (futPhys π1 γB)) (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
              cfg.UnsafeNoFsync' Qo1 i0 (bm1 is) Pr1 Hk1 ∗
            applyThreadQ γA (1 : Qp).half.half.half s)
          (openOutMH (config.backendPathOf cfg.DataDir') γB Pn W1
            (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
              (TM1 p.1 (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
            (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
              (TM1h p.1 (γA.withPh (futPhys π1 γB)) (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
            cfg.UnsafeNoFsync' Qo1' i0 (bm1 is) Pr1 Hk1))
        $$ [Hown Hrt Hmt Hls Htcf Hx Hpath Hst8 Hsw1] as ⟨Hst, #Hreg', Hfs', Htok, Hown, Hrt, Hpath⟩
      · iframe Hown Hrt Hmt Hls Htcf Hx Hpath Hst8; iframe #
        iintro ⟨Hp, Hs8⟩
        iapply Hsw1 $$ Hp Hs8
      iunfold futStash at Hfs'
      icases Hfs' with ⟨Hnwb, Hnop⟩
      ihave Hnop1 : backend.bOpen (GF := GF) γB 1 $$ [Hnop HnCls]
      · iunfold backend.bOpen; iframe Hnop HnCls
      icases (backend.bOpen_one_pool γB).1 $$ Hnop1 with ⟨Hoh, Hop, Hos⟩
      have hstk : 1 ≤ backend.rdStockN := by have := backend.rdStockN_val; omega
      icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos with ⟨Hos, HoM⟩
      icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd with ⟨HnRd, HrdM⟩
      ihave Hsl : metaSlot (GF := GF) γB Pn b $$ [HrdM HoM]
      · iunfold metaSlot; iframe HrdM HoM
      ihave #HnBi := backend.isBackendSG_isBackendG (G1 γB) _ _ _ _ _ _ _ (Pr1 γB) $$ HnBS
      ihave HmB := HmetaNG $$ %(Ir1 γB) %(Qm1 γB) %(W1 γB) %b HnBi Hsl
      cases beExist
      · try wp_auto
        ihave Hsnap : iprop(∃ co' : Option CSC, ownSnapCC sn (DFrac.own 1)
            ⟨none, some ⟨co', some p.1, some p.2, []⟩, []⟩) $$ [sData sMeta Hsm]
        · iexists co
          iunfold ownSnapCC
          iexists ds', pm'
          isplitr; · ipureintro; exact Hsnn
          iframe sData sMeta Hsm Hpbs
          simp only [bytesCC]; ipureintro; exact Hds'
        iunfold applyMetaAt at HmB
        icases HmB with ⟨%Hbq, Hsl, #Hmeta⟩
        iunfold metaSlot at Hsl
        icases Hsl with ⟨HrdM, HoM⟩
        ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
        · iframe HnRd HrdM
        ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
        · iframe Hos HoM
        ihave Hnop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
        · iframe Hoh Hop Hos
        simp only [Bool.false_eq_true, ↓reduceIte]
        iapply HΦ
        iframe Htok HWpost
        iright; iright
        isplitr; · ipureintro; rfl
        iexists p
        iframe Hpp Hsnap
        iright
        isplitr; · ipureintro; exact hltp
        iexists π1, D1, G1, W1, Ex1, γd1, R1, K1, bm1, Qc1, Qo1', Qr1, Ir1, Qm1, Pr1, Hk1
        isplitr; · ipureintro; exact ⟨hπ1, hrecOk⟩
        iframe HY HK1
        isplitl [Hsv Hcl]
        · iexists D0; iframe Hsv Hcl
        iexists is, b, γB, i0
        isplitr; · ipureintro; rfl
        iframe Hst Hreg' Hown Hrt HEx1 HhkAt Hpath HR' Hbfile Hren
        iunfold recSnapNewMPrInSelGH
        isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk Hnop1 Hnwb]
        · iunfold newPostKMGInH
          dsimp only
          iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk Hnop1 Hnwb
        isplitr [HnCk]
        · iunfold bootMetaAt
          isplitr; · ipureintro; exact Hbq
          iexact Hmeta
        iexact HnCk
      · simp only [↓reduceIte]
        try wp_auto
        ihave #Hinv' : inv applyN (consInv (GF := GF) (γA.withPh (futPhys π1 γB)) TRow.triv Lk) $$ []
        · rw [show consInv (GF := GF) (γA.withPh (futPhys π1 γB)) TRow.triv Lk = consInv γA TRow.triv Lk
            from rfl]; iexact Hinv
        iunfold applyThreadQ at Hst
        icases Hst with ⟨Hst, Hcu⟩
        rw [show bootTok (GF := GF) γA = bootTok (γA.withPh (futPhys π1 γB)) from rfl]
        imod boot_mintQ (Rw := TRow.triv) (γA.withPh (futPhys π1 γB)) (1 : Qp).half.half Lk $$ Hinv' Htok Hcu
          with ⟨Htok, Hcu, #Hbi⟩
        ihave Hst : applyThreadQ (GF := GF) (γA.withPh (futPhys π1 γB)) (1 : Qp).half.half
            ⟨W64 0, π1.m0.1, W64 0, false⟩ $$ [Hst Hcu]
        · iunfold applyThreadQ; iframe Hst Hcu
        ihave #Hsp' : iprop(⌜π1.m0.1 = W64 0⌝ ∨ □ CP π1.m0.1 π1.m0.2 rt) $$ []
        · iapply Hsp; iexact Hbi
        wp_apply (wp_ci_getAtQ hCIg CP (γA.withPh (futPhys π1 γB)) (1 : Qp).half.half cil γB Pn b (rsbBe b) rt
            ⟨W64 0, π1.m0.1, W64 0, false⟩ rfl Lk (bootTok (γA.withPh (futPhys π1 γB)))
            (lkMoveK_boot (γA.withPh (futPhys π1 γB)) Lk))
          $$ [Hst Hown HmB Hrt Htok] as ⟨Hst, Hown, HmB, Hrt, Htok⟩
        · iframe Hst Hown HmB Hrt Htok
          isplitr; · iexact HisCI
          isplitr; · iexact Hinv'
          icases Hsp' with (%h | #h)
          · ileft; ipureintro; intro _; exact h
          · iright; iexact h
        try wp_auto
        wp_apply hMGI $$ [$Hrpb $Hsm] as Hsm
        try rw [show ((Option.map SnapMetaC.model (some (⟨co, some p.1, some p.2, []⟩ : SnapMetaC))).getD metaZero).Index' = p.1 from rfl]
        try wp_auto
        have hc : ¬ (uint.Z (ciEff (γA.withPh (futPhys π1 γB)) (W64 0)) < uint.Z p.1) := by
          simp only [ciEff, ↓reduceIte]
          show ¬ (uint.Z π1.m0.1 < uint.Z p.1)
          rw [hπ1]; word
        rw [show decide (uint.Z (ciEff (γA.withPh (futPhys π1 γB)) (W64 0)) < uint.Z p.1) = false
          from decide_eq_false hc]
        try wp_auto
        have hsl : stLoaded (γA.withPh (futPhys π1 γB)) ⟨W64 0, π1.m0.1, W64 0, false⟩ =
            ⟨π1.m0.1, π1.m0.1, W64 0, false⟩ := by simp [stLoaded]
        rw [hsl]
        iunfold applyMetaAt at HmB
        icases HmB with ⟨%Hbq, Hsl, #Hmeta⟩
        iunfold metaSlot at Hsl
        icases Hsl with ⟨HrdM, HoM⟩
        ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
        · iframe HnRd HrdM
        ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
        · iframe Hos HoM
        ihave Hnop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
        · iframe Hoh Hop Hos
        iapply HΦ
        iframe Htok HWpost
        iright; iright
        isplitr; · ipureintro; rfl
        iexists p
        iframe Hpp
        isplitl [sData sMeta Hsm]
        · iexists co
          iunfold ownSnapCC
          iexists ds', pm'
          isplitr; · ipureintro; exact Hsnn
          iframe sData sMeta Hsm Hpbs
          simp only [bytesCC]; ipureintro; exact Hds'
        iright
        isplitr; · ipureintro; exact hltp
        iexists π1, D1, G1, W1, Ex1, γd1, R1, K1, bm1, Qc1, Qo1', Qr1, Ir1, Qm1, Pr1, Hk1
        isplitr; · ipureintro; exact ⟨hπ1, hrecOk⟩
        iframe HY HK1
        isplitl [Hsv Hcl]
        · iexists D0; iframe Hsv Hcl
        iexists is, b, γB, i0
        isplitr; · ipureintro; rfl
        iframe Hst Hreg' Hown Hrt HEx1 HhkAt Hpath HR' Hbfile Hren
        iunfold recSnapNewMPrInSelGH
        isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk Hnop1 Hnwb]
        · iunfold newPostKMGInH
          dsimp only
          iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk Hnop1 Hnwb
        isplitr [HnCk]
        · iunfold bootMetaAt
          isplitr; · ipureintro; exact Hbq
          iexact Hmeta
        iexact HnCk

/-- Proof of `recoverSnapshot.specVseSelTMGH`. -/
theorem recoverSnapshot.wp_proofVseSelTMGH (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E_swap : CoPset) (hE_swap : (↑applyN : CoPset) ⊆ E_swap)
    (WPre : Bool → IProp GF) (WPost PostEmpty : IProp GF) (PostPair : w64 × w64 → IProp GF)
    (Tk : w64 → IProp GF)
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hVSE : wal.ValidSnapshotEntries.specVseSelGH (GF := GF) (hG := hG) cfg WPre WPost PostEmpty PostPair Tk)
    (hNSE : newestSnapshotEntry.spec (GF := GF) (hG := hG))
    (hGT : ∀ [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.spec (GF := GF) (hG := hG))
    (hGI : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.spec (GF := GF) (hG := hG))
    (hClone : proto.CloneWalCs.spec (GF := GF) (hG := hG))
    (hMGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hSize : proto.SizeSnapshot.spec (GF := GF) (hG := hG))
    (hCSS : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hRSB : storage.RecoverSnapshotBackend.specPrInGHWith (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hSBNC : consistentIndex.SetBackend.specNC (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG)) :
    recoverSnapshot.specVseSelTMGH (GF := GF) (hG := hG) cfg E_swap WPre WPost PostEmpty PostPair Tk :=
  recoverSnapshot.specVseSelTMGH_of_err (recoverSnapshot.wp_proofVseSelTMGHErr errNe cfg E_swap hE_swap WPre WPost PostEmpty PostPair Tk hWALDir (wal.ValidSnapshotEntries.specVseSelGHErr_errNe hVSE) hNSE hGT hGI hClone hMGI hSize hCSS hU64 hInt hStr hInfo hRSB hSB hSBNC hCIg)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
/-- `bootstrapBackend.wp_proofVseSelTMGH` for any predicate of the error (p2-su-err). -/
theorem bootstrapBackend.wp_proofVseSelTMGHErr (Er : GoInterface → IProp GF) [hA : ErrAny Er] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E_swap : CoPset) (hE_swap : (↑applyN : CoPset) ⊆ E_swap)
    (WPre WPost PostEmpty : IProp GF) (PostPair : w64 × w64 → IProp GF) (Tk : w64 → IProp GF)
    (XE : Bool → IProp GF) (rd : Bool)
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.specG (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.specInGHWith (GF := GF) (hG := hG))
    (hSBNC : consistentIndex.SetBackend.specNC (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.specG (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.specG (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF))
    (hMS : bootstrapBackend.metaSnap.lawAtG_TM (GF := GF) rd)
    (hRT0Q : bootstrapBackend.metaRT0Q.lawG (GF := GF))
    (hRS : recoverSnapshot.specVseSelTMGHErr Er (GF := GF) (hG := hG) cfg E_swap (fun b => iprop(WPre ∗ XE b)) WPost PostEmpty
      PostPair Tk)
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.specG (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.specErr Er (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.specG (GF := GF) (hG := hG))
    (hSBD : syncBackendDir.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specVseSelTMGHErr Er (GF := GF) (hG := hG) cfg E_swap WPre WPost PostEmpty PostPair Tk XE rd := by
  intro _ _ N cl lw R D m0 Rk Lk Ir Q G0 GJ TM0 TM0h TMJ TMJh ExOut0 ExOutJ Pr0 HkOk0 Fx md0
    Qu0 Qc0 QcS Qc0Out QcSOut Qs Kp xb c2 s2 bmJ QuJ QcJ QcJOut QrJ Pr1 HkOk1 RecPost ExIn0 ExInJ hOpen hOpenJ
    hdd hdne hcfg hN hdbo hfr hrel0 hrelJ hG0Cr hMetaTM0 hExH
  wp_start as ⟨#Hzlg, #Hfg, #Hvoff, #Htp, %hm0P, HWpre, Hfile, HnewF, HolL0, #Hcr0, Hlaw, #Hstop, #HstopS, #Hswap0, HKp, #Hpr0, HRk, Htw, HLB, HIr, HQ⟩
  obtain ⟨hm0, hsv0⟩ := hm0P
  wp_auto
  wp_apply (lc := 2) wp_with_defer as %defer defer
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  wp_apply (hBP cfg_ptr DFrac.discard cfg.DataDir' hdd) $$ [$Hcfgpkg $DataDirF] as -
  ihave #Hfupkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  wp_apply hExH $$ [$Hfupkg $Hfile] as %beE ⟨Hfile, %hbeE, HXE⟩
  (try wp_auto)
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  imod (mono_list_own_alloc (GF := GF) ([] : List ApplyPhys)) with ⟨%greg, Hreg0, -⟩
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%gdn, Hdn0, -⟩
  imod (begin_cursor_lb (GF := GF)) with ⟨%gBoot, Hcur0, #Hseal0⟩
  wp_apply (hNCI GoInterface.nil (ciSavedAt gBoot cl greg gdn)) $$ [$Hcipkg] as %cil %γci ⟨#HisCI, Hidx, Happ, Hown, Hrt⟩
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  wp_apply (hNBH R cfg.Logger' ⟨go.GoType.PointerType cindex.consistentIndex.ty, #cil⟩) $$ [$Hspkg]
    as %bh #Hbh
  (try wp_auto)
  imod (ghostVar_alloc (GF := GF) (W64 0)) with ⟨%γmt0, Hmt0⟩
  imod (ghostVar_alloc (GF := GF) m0.1) with ⟨%γmtB, HmtB⟩
  icases ghostVar_halves γmtB _ $$ HmtB with ⟨HmtBa, HmtBb⟩
  icases (ghostVar_split_half γmtB (1 : Qp).half m0.1).1 $$ HmtBb with ⟨HmtBb1, HmtBb2⟩
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γwr0, Hwr0⟩
  imod (token_alloc (GF := GF)) with ⟨%γpd0, Hpd0⟩
  imod (dghostVar_alloc (GF := GF) (claimOfP (bootP (storage.openLimit cfg)) D)) with ⟨%γck0, HckB⟩
  imod (lsOwn_alloc (GF := GF) (uint.nat m0.1)) with ⟨%γls0, Hls0, Hls0P⟩
  imod (batchWrites_alloc (GF := GF) lw m0.1) with ⟨%γq0, Hq0, -, Hbw0, Hlwh0⟩
  imod consInv_alloc (GF := GF) γci greg gdn (W64 0, W64 0) γmt0 γmt0 γmt0 ⊤ (Lk := Lk) (rd := rd) $$ Hidx Hreg0 Hdn0 HLB
    with ⟨%γ0, %Hγ0, #Hinv, Hst, HmtP, -, -, Hbtok⟩
  obtain ⟨hγci, hγm0, -, hγreg, hγdn, hγrd⟩ := Hγ0
  let π0 : ApplyPhys := ⟨γmtB, γwr0, γpd0, m0, γmtB, γmtB, γmtB, metaRaftTermOf D, γck0, γls0, γq0, γmtB, default, (bootBT, 4, storage.openLimit cfg), γci.rs⟩
  imod hWA with ⟨%gx, HwReg, HlateW⟩
  have hlim0 := hcfg.2.1
  have hlim1 := hcfg.2.2.1
  obtain ⟨hbr, hciK, hhP, hWf, -, hlpP, halP, hauP, hauuP, haurP, hmbP, hmrP, hclP⟩ :=
    bootKB_P (Classical.ofNonempty) null gx (storage.openLimit cfg) hlim0 hlim1
  ihave #HesPkgV1 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #HmS0 : iprop(□ ∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
      ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
      backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
      backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
      ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
        backend.isBackend γB P W (batchLockInv (γ0.withPh π) (TM0 π γB P Ir' Q')) b
          (Pr0 (γ0.withPh (futPhys π0 γB))) -∗
        metaSlot γB P b -∗
        applyMetaAt (γ0.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) $$ []
  · iintro !> %π %γB %P %D %hc Hhk Hbf
    ihave #HmSP := bootstrapBackend.metaSnap.rowsAtG_TM hMS TM0 γ0 hγrd Lk (Pr0 (γ0.withPh (futPhys π0 γB))) $$ [$Hinv $HesPkgV1]
    icases HmSP $$ %π %γB %P %D %hc Hhk Hbf with ⟨Hhk, Hbf, HmW⟩
    iframe Hhk Hbf
    iintro %Ir' %Q' %W %b #Hb Hsl
    iapply HmW $$ %(fun _ => iprop(True)) %Ir' %Q' %W %b [] Hsl
    iapply backend.isBackendG_of_true $$ Hb
  have hrs0 : π0.rs = γ0.ci.rs := by first | rfl | (rw [hγci]) | (show _ = γ0.ci.rs; rw [hγci])
  ihave Hcreate := Hcr0 $$ %γ0 %π0 %(mvcc.api.mvccW gx) %(⟨hm0, rfl, hrs0⟩ : _ ∧ _ ∧ _) Hbw0 HmS0 Hpr0 Hinv Hpd0 HmtBa HckB HlateW HIr HQ
  ihave #HisCI0 : isCI cil γ0.ci (ciSaved gBoot cl γ0) $$ []
  · rw [ciSaved_eq_at, hγci, hγreg, hγdn]; iexact HisCI
  ihave Hrt0 : ciRaftTerm (GF := GF) γ0.ci (W64 0) $$ [Hrt]
  · rw [hγci]; iexact Hrt
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  iunfold bootOpenLawRPTMGH at HolL0
  imod HolL0 $$ %gBoot %γ0 %π0 %gx %bh %cil %cfg.Logger' [] Hspkg Hbpkg Hschpkg Hcipkg Hbh HisCI0 Htp Hinv
    with ⟨%Hk0, %hHk0, #HhkR0, Hcert0, #Hseed0⟩
  · ipureintro; exact hm0
  iunfold applyThread at Hst
  icases Hst with ⟨Hs0, Hcu0⟩
  iunfold curOwn at Hcu0
  iunfold bootTok at Hbtok
  obtain ⟨Seed, hseed, hpass⟩ := hOpen γ0 π0 gx Hk0 rfl
  ihave #HlsLb := monoNatLbOwn_get γls0 (1 : Qp).half (uint.nat m0.1) $$ Hls0P
  wp_apply (hOB (G0 γ0 π0) cfg (storage.hooksIface bh) (bootP (storage.openLimit cfg)) D
      (fun _ => mvcc.api.mvccW gx)
      (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
        (TM0 (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
        (TM0h (γ0.withPh (futPhys π0 γB)) (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      (snapOpenKR_TMGH (G0 γ0 π0) TM0 γ0 π0 (bootP (storage.openLimit cfg)) D Ir Q
        (fun γB => Pr0 (γ0.withPh (futPhys π0 γB))) (ExOut0 γ0 π0 gx))
      (md0 γ0 π0) (Qu0 γ0 π0) (Qc0 γ0 π0)
      (fun γB => Pr0 (γ0.withPh (futPhys π0 γB))) Hk0
      (fun γB => selGH_batchLockInv_mono _ _ _ (hrel0 _ _ _ _ _ _))
      (snapOpenKR_TMGH (G0 γ0 π0) TM0 γ0 π0 (bootP (storage.openLimit cfg)) D Ir Q
        (fun γB => Pr0 (γ0.withPh (futPhys π0 γB))) Seed) hpass)
      $$ [Hfile HnewF Hlc1 Hcu0 Hwr0 Hbtok HmtBb1 Hcert0 Hcreate Hq0 Hls0P]
    as %b %γB %io ⟨Hnew, #HhkAt, #Hbfile, Hpath⟩
  · isplitl [Hfile HnewF Hlc1 Hcu0 Hwr0 Hbtok HmtBb1]
    · iapply HnewF $$ Hfile Hlc1 %γ0 %π0 Hinv Hcu0 Hwr0 Hbtok HmtBb1
    iunfold storage.openPreRGH
    iframe Hfg HhkR0 Hvoff Hzlg
    isplitr
    · ipureintro; exact ⟨hdbo, hcfg.1, bootP_WfAt hWf hm0 hsv0, rfl, hdd⟩
    iintro %i0 %γ ⟨Hhk, Hhc, Hbf⟩
    imod Hcert0 $$ %i0 %γ Hq0 with ⟨Hq0, Hic0, HG0, HEx0⟩
    ihave #HmSP := bootstrapBackend.metaSnap.rowsAtG_TM hMS TM0 γ0 hγrd Lk (Pr0 (γ0.withPh (futPhys π0 γ))) $$ [$Hinv $HesPkgV1]
    icases HmSP $$ %(futPhys π0 γ) %γ %(bootP (storage.openLimit cfg)) %D [] Hhk Hbf with ⟨Hhk, Hbf, HmW⟩
    · ipureintro; exact ⟨hciK, hm0, rfl, rfl, rfl, rfl⟩
    imod Hcreate $$ Hq0 %γ [Hhk Hhc Hbf] with ⟨HW, HPk, HK, Hlaw⟩
    · iframe Hhk Hhc Hbf
    ihave HPr0 := Hseed0 $$ %γ [Hls0P]
    · iExactEq Hls0P; rfl
    imod hseed γ $$ [HEx0 HPr0] with ⟨HPr0, HEx0⟩
    · isplitr
      · iExactEq HlsLb; rfl
      iframe HEx0 HPr0
    imodintro
    iframe HW HPk Hic0 HPr0 HG0 Hlaw
    iunfold snapOpenKR_TMGH
    iframe HK HEx0
    iintro %Ir' %Q' %W %b' Hb Hsl
    iapply HmW $$ %(G0 γ0 π0 γ) %Ir' %Q' %W %b' Hb Hsl
  (try wp_auto)
  iunfold backend.newPostKMGInH at Hnew
  icases Hnew with ⟨#HnBS, #HnSC, HnK, HnV, HnH, HnRB, HnRd, HnDl, HnFk, HnSr, HnTok, HnOk⟩
  ihave #HnB := backend.isBackendSG_isBackendG (G0 γ0 π0 γB) _ _ _ _ _ _ b (Pr0 (γ0.withPh (futPhys π0 γB))) $$ HnBS
  iunfold snapOpenKR_TMGH at HnK
  icases HnK with ⟨HnK, HmetaNG, HEx0⟩
  iunfold snapOpenKR_TM at HnK
  icases HnK with ⟨HnCls, HnCk, -, %jf, %γcf, Htcf, #Hidxf⟩
  generalize hnb : (!beE) = nb
  ihave Hlaw0 := Hlaw $$ %γ0 %π0
  wp_join iprop("Hpath" ∷ storage.openOutMH (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
      (fun _ => mvcc.api.mvccW gx)
      (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
        (TM0 (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
        (TM0h (γ0.withPh (futPhys π0 γB)) (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      cfg.UnsafeNoFsync' (if beE then Qc0 γ0 π0 else QcS γ0 π0) io (md0 γ0 π0)
      (fun γB => Pr0 (γ0.withPh (futPhys π0 γB))) Hk0 ∗
      "err" ∷ err_ptr ↦ GoInterface.nil)
    with [Hpath Hlaw0 err] as ⟨Hpath, err⟩
  · have hbeT : beE = true := by cases beE <;> simp only [Bool.not_true, Bool.not_false] at hnb ⊢ <;> cases hnb
    subst hbeT
    iframe err
    simp only [↓reduceIte]
    iexact Hpath
  · have hbeF : beE = false := by cases beE <;> simp only [Bool.not_true, Bool.not_false] at hnb ⊢ <;> cases hnb
    subst hbeF
    wp_apply (selGH_wp_syncBackendDir_outLH hSBD cfg hdd) $$ [$Hpkg $Hpath $Hlaw0] as Hpath
    (try wp_auto)
    wp_join_done
  ihave #HstopB : □ (∀ y, (if beE then Qc0Out γ0 π0 else QcSOut γ0 π0) y -∗ |NC={⊤}=> Qs γ0 π0 y) $$ []
  · cases beE
    · simp only [Bool.false_eq_true, ↓reduceIte]; iintro !> %y; iapply HstopS $$ %γ0 %π0 %y
    · simp only [↓reduceIte]; iintro !> %y; iapply Hstop $$ %γ0 %π0 %y
  let π' := futPhys π0 γB
  have hok : stOk (γ0.withPh π') ⟨W64 0, m0.1, W64 0, false⟩ := by
    refine ⟨?_, ?_⟩ <;> simp only [ciEff, ↓reduceIte] <;> word
  have hle : uint.Z (ciEff γ0 (W64 0)) ≤ uint.Z π'.m0.1 := by
    simp only [ciEff, ↓reduceIte, hγm0]; word
  ihave Hls' : lsOwn (GF := GF) π' $$ [Hls0]
  · iunfold lsOwn; iexact Hls0
  wp_apply (wp_ci_swapBoot_au_rt hSBNC E_swap hE_swap (ciSaved gBoot cl γ0) γ0 cil
      ⟨W64 0, W64 0, W64 0, false⟩ ⟨W64 0, m0.1, W64 0, false⟩ π' jf γcf
      GoInterface.nil (interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b) (W64 0) (W64 0, W64 0).1 rfl rfl hok hle
      (by first | rfl | simp [π']) Lk
      iprop(storage.openOutMH (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (TM0 (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (TM0h (γ0.withPh (futPhys π0 γB)) (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          cfg.UnsafeNoFsync' (if beE then Qc0 γ0 π0 else QcS γ0 π0) io (md0 γ0 π0)
          (fun γB => Pr0 (γ0.withPh (futPhys π0 γB))) Hk0 ∗
        ghostVar γ0.st (1 : Qp).half (⟨W64 0, W64 0, W64 0, false⟩ : ApplyState))
      (storage.openOutMH (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
        (fun _ => mvcc.api.mvccW gx)
        (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (TM0 (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (TM0h (γ0.withPh (futPhys π0 γB)) (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        cfg.UnsafeNoFsync' (if beE then Qc0Out γ0 π0 else QcSOut γ0 π0) io (md0 γ0 π0)
        (fun γB => Pr0 (γ0.withPh (futPhys π0 γB))) Hk0))
    $$ [Hown Hrt0 HmtBb2 Hls' Htcf HmtP Hpath Hs0] as ⟨Hst, #Hreg', Hfs, Hbtok, Hown, Hrt0, Hpath⟩
  · iframe HisCI0 Hinv Hown Hrt0 Hls' Htcf Hidxf HmtP Hpath Hs0
    isplitl [HmtBb2]; · iexact HmtBb2
    iintro ⟨Hp, Hs⟩
    iapply Hswap0 $$ %γ0 %π0 %γB %io %gx %Hk0 %beE Hinv Hp Hs
  (try wp_auto)
  let γA := γ0.withPh π'
  ihave #HinvA : inv applyN (consInv (GF := GF) γA TRow.triv Lk) $$ []
  · rw [show consInv (GF := GF) γA TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
  ihave #HisCIA : isCI cil γA.ci (ciSaved gBoot cl γA) $$ []
  · rw [show ciSaved (GF := GF) gBoot cl γA = ciSaved gBoot cl γ0 from rfl]; iexact HisCI0
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  rw [show bootTok (GF := GF) γ0 = bootTok γA from rfl]
  imod mark_openedQ γA (1 : Qp).half.half Lk cl gBoot (W64 0) (by word)
    $$ HinvA Hbtok Hcu Hcur0 [] with ⟨Hbtok, Hcu, Hcur1, #Hsup⟩
  · icases Hpr0 with (%h | #h)
    · ileft; ipureintro; exact h
    · iright; iexact h
  ihave Hst : applyThreadQ (GF := GF) γA (1 : Qp).half.half ⟨W64 0, m0.1, W64 0, false⟩ $$ [Hst Hcu]
  · iunfold applyThreadQ; iframe Hst Hcu
  ihave #Hsup : iprop(⌜γA.m0.1 = W64 0⌝ ∨ □ ciSaved (GF := GF) gBoot cl γ0 γA.m0.1 γA.m0.2 (W64 0)) $$ []
  · rw [show ciSaved (GF := GF) gBoot cl γ0 = ciSaved gBoot cl γA from rfl]; iexact Hsup
  iunfold futStash at Hfs
  icases Hfs with ⟨Hnwb, Hnop⟩
  ihave Hnop1 : backend.bOpen (GF := GF) γB 1 $$ [Hnop HnCls]
  · iunfold backend.bOpen; iframe Hnop HnCls
  icases bOpen_halves γB 1 $$ Hnop1 with ⟨HoA, HoB⟩
  have hwb : N + 7 + 1 + 1 ≤ backend.wbInit := by unfold bootWB at hN; omega
  icases toks_take γB.wb backend.wbInit (N + 7) (by omega) $$ Hnwb with ⟨Hnwb, HwbL⟩
  icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨Hnwb, Hwb1⟩
  icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨-, Hwb2⟩
  wp_apply (hBT (G0 γ0 π0 γB) γB (bootP (storage.openLimit cfg)) _ _ (Pr0 (γ0.withPh (futPhys π0 γB))) b) $$ [$Hbpkg $HnB] as %t #Ht
  ihave #HG0Cr := hG0Cr γ0 π0 γB
  wp_apply (hCMB (G0 γ0 π0 γB) γB (bootP (storage.openLimit cfg)) _ _ (Pr0 (γ0.withPh (futPhys π0 γB))) b t (1 : Qp).half hciK.1 hciK.2.2.2.2.2.2.1)
    $$ [$Hschpkg $HnB $Ht $HoA Hwb1 $HG0Cr] as HoA
  · iunfold backend.wbTok; iexact Hwb1
  (try wp_auto)
  have hdf := hcfg.2.2.2.1
  wp_if_destruct
  rotate_left
  · exact absurd hdf Hif
  ihave HoAB := (backend.bOpen_add (GF := GF) γB (1 : Qp).half (1 : Qp).half).2 $$ [HoA HoB]
  · iframe HoA HoB
  rw [Qp.half_add_half]
  icases (backend.bOpen_one_pool γB).1 $$ HoAB with ⟨Hoh, Hop, Hos⟩
  have hstk : 1 ≤ backend.rdStockN := by have := backend.rdStockN_val; omega
  icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos with ⟨Hos, HoM⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd with ⟨HnRd, HrdM⟩
  ihave Hsl : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HrdM HoM]
  · iunfold metaSlot; iframe HrdM HoM
  ihave HmB := HmetaNG $$ %(Ir γB) %(Q γB) %(mvcc.api.mvccW gx) %b HnB Hsl
  wp_apply (wp_ci_getAtQ (Rw := TRow.triv) hCIg (ciSaved gBoot cl γ0) γA (1 : Qp).half.half cil γB
      (bootP (storage.openLimit cfg)) b _ (W64 0) ⟨W64 0, m0.1, W64 0, false⟩ rfl (Lk := Lk) (M := bootTok γA)
      (hM := lkMoveK_boot γA Lk))
    $$ [Hst Hown HmB Hrt0 Hbtok] as ⟨Hst, Hown, HmB, Hrt, Hbtok⟩
  · iframe Hst Hown HmB Hrt0 Hbtok; isplitr; · iexact HisCI0
    isplitr; · iexact HinvA
    icases Hsup with (%h | #h)
    · ileft; ipureintro; intro _; exact h
    · iright; iexact h
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_apply hU64 as %f0 -
  wp_apply wp_slice_literal
  isplitr; · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply hInfo
  · iexact Hzlg
  (try wp_auto)
  have hsl : stLoaded γA ⟨W64 0, m0.1, W64 0, false⟩ = ⟨m0.1, m0.1, W64 0, false⟩ := by
    simp [stLoaded, γA, π', π0]
  rw [hsl]
  iunfold applyMetaAt at HmB
  icases HmB with ⟨%Hbq, Hsl, #Hmeta⟩
  ihave #HesPkgV2 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #HmSA := bootstrapBackend.metaSnap.rowsAtG_TM hMS TM0 γA hγrd Lk $$ [$HinvA $HesPkgV2]
  ihave #HrtA := hRT0Q γA TRow.triv Lk $$ [$HinvA $HesPkgV2]
  have hHrtAP : ciKeys (bootP (storage.openLimit cfg)) ∧ γA.ph.hkc = γB.hkc ∧ γA.ph.rs = γA.ci.rs :=
    ⟨hciK, rfl, hrs0⟩
  ihave #HrtA := HrtA $$ %(G0 γ0 π0 γB) %γB %(bootP (storage.openLimit cfg)) %hHrtAP HnB
  ihave #HrtAx := HrtA
  iunfold bootMetaAtRT0Q at HrtAx
  icases HrtAx with ⟨-, #HrtAx⟩
  ihave HslE : iprop((if beE then iprop(metaSlot γB (bootP (storage.openLimit cfg)) b ∗
      bootMetaAt γA γB (bootP (storage.openLimit cfg)) b (rsbBe b)) else iprop(True)) ∗
      (if beE then iprop(True) else metaSlot γB (bootP (storage.openLimit cfg)) b)) $$ [Hsl]
  · cases beE
    · simp only [Bool.false_eq_true, ↓reduceIte]; iframe Hsl
    · simp only [↓reduceIte]
      iframe Hsl
      iunfold bootMetaAt
      isplitr; · ipureintro; exact Hbq
      iexact Hmeta
  icases HslE with ⟨HslE, HslN⟩
  ihave HoR : backend.rdOpenRest (GF := GF) γB $$ [Hop Hos]
  · iunfold backend.rdOpenRest; iframe Hop Hos
  have hbe0 : beE = false → γA.m0.1 = W64 0 := by
    intro hbf
    have hD0 := hbeE.1 hbf
    have h1 := hm0.1
    rw [hD0] at h1
    show m0.1 = W64 0
    rcases Classical.em (m0.1 = W64 0) with h0 | hne
    · exact h0
    · unfold encMeta at h1
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at h1
      simp [backend.dget] at h1
  let RecOkV := fun (p : w64 × w64) (D1 : Data) (π1 : ApplyPhys)
      (G1 : BNames → Data → IProp GF) (W1 : BNames → IProp GF) (Ex1 : BNames → IProp GF)
      (R1 K1 : IProp GF)
      (bm1 : Fs.Ino → BModeF HasLC.hasLC GF)
      (Qc1 Qo1' : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
      (Qr1 : Fs.Ino → IProp GF)
      (Ir1 : BNames → IProp GF) (Qm1 : BNames → w64 → IProp GF)
      (Pr1' : BNames → GMap GoString BktData → IProp GF) (Hk1 : BNames → Data → IProp GF) =>
    metaIs D1 (p.1, metaTermOf D1) ∧ π1.m0 = (p.1, metaTermOf D1) ∧ π1.rk0 = metaRaftTermOf D1 ∧
    π1.bP = bootP (storage.openLimit cfg) ∧ π1.rs = γA.ci.rs ∧
    G1 = GJ p.1 D1 γA π1 ∧
    (∃ gxJ, W1 = (fun _ => mvcc.api.mvccW gxJ) ∧
      Ex1 = ExOutJ p.1 D1 γA π1 gxJ ∧
      K1 = iprop(mvcc.api.mvccWReg gxJ ∗ (⌜p.1 = W64 0⌝ ∨ □ srvCIPair cl p.1 (metaTermOf D1)) ∗
        bootCursor gBoot p.1 ∗ lastWriteHalf π1.q p.1)) ∧
    R1 = RecPost p.1 D1 ∧
    bm1 = bmJ p.1 D1 γA π1 ∧ Qc1 = QuJ p.1 γA π1 ∧ Qo1' = QcJOut p.1 γA π1 ∧ Qr1 = QrJ p.1 D1 ∧
    Ir = Ir1 ∧ Q = Qm1 ∧
    Pr1' = (fun γB' => Pr1 (γA.withPh (futPhys π1 γB'))) ∧ HkOk1 p.1 Hk1
  ihave HWpre : iprop(WPre ∗ XE beE) $$ [HWpre HXE]
  · iframe HWpre HXE
  wp_apply (hRS b bh cil beE (ciSaved gBoot cl γ0) γA ⟨m0.1, m0.1, W64 0, false⟩ (W64 0) γB
      (bootP (storage.openLimit cfg)) (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
      (batchLockInv γA (TM0 π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      iprop(True) iprop(True) ((md0 γ0 π0).at io).tagOf TMJ TMJh (bootP (storage.openLimit cfg))
      iprop(backend.bOpen γB (1 : Qp).half ∗ backend.rdOpenRest γB ∗
        (openOutMH (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (TM0 (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (TM0h (γ0.withPh (futPhys π0 γB)) (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          cfg.UnsafeNoFsync' (if beE then Qc0Out γ0 π0 else QcSOut γ0 π0) io (md0 γ0 π0)
          (fun γB => Pr0 (γ0.withPh (futPhys π0 γB))) Hk0 ∗ Kp) ∗
        (if beE then iprop(True) else metaSlot γB (bootP (storage.openLimit cfg)) b) ∗ Rk ∗
        bootCursor gBoot γA.m0.1 ∗
        lastWriteHalf γA.ph.q γA.ph.m0.1 ∗
        ExOut0 γ0 π0 gx γB ∗
        bViewC γB 1 (vData (bootP (storage.openLimit cfg)) (D, ⟨∅, W64 0⟩)) true ∗
        fkCl γB (bootP (storage.openLimit cfg)) D ∗
        dghostVar (futPhys π0 γB).ck (DFrac.own (1 : Qp).half) (claimOfP (bootP (storage.openLimit cfg)) D))
      Lk c2 s2
      (fun j D0 => ∃ m : MetaCI, metaIs D0 m ∧ uint.Z m.1 < uint.Z j)
      (Pr0 (γ0.withPh (futPhys π0 γB))) RecOkV
      hdd hdne ⟨rfl, Or.inr rfl⟩ hbe0 hfr hrelJ)
    $$ [HWpre Hst Hown Hrt Hbtok HslE Hoh HoR Hpath HKp HslN HRk Hcur1 Hlwh0 HEx0 HnV HnFk HnCk Htw]
    as %sn %be' %err' ⟨Hbtok, HWpost, Hr⟩
  · iframe HWpre Hst Hown Hrt Hbtok HslE Hoh HoR Hpath HKp HslN HRk Hcur1 Hlwh0 HEx0 HnV HnFk HnCk
    iframe #
    isplitr
    · iintro !> Hpk
      iunfold batchLockInv at Hpk
      icases Hpk with ⟨%m, Hmt, -⟩
      iexists m.1; iexact Hmt
    isplitl
    rotate_left
    · -- Tie proof via generic `hMetaTM0`
      iintro !> %j %D0 %hj ⟨Hsv, Hst⟩
      iunfold backend.bStopView at Hsv
      icases Hsv with ⟨HW, HPk, HX, Hhk, Hrb, Hfk, HR⟩
      iunfold batchLockInv at HPk
      icases HPk with ⟨%mm, Hmt, HTM, Hbl⟩
      icases hMetaTM0 π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB) mm D0 hciK $$ [HTM Hhk]
        with ⟨HTM, Hhk, %hmD0⟩
      · iframe HTM Hhk
      imod inv_acc (N := applyN) (E := ⊤) (by simp) $$ HinvA with ⟨>Hci, Hclose⟩
      iunfold applyThreadQ at Hst
      icases Hst with ⟨Hs, Hcur⟩
      icases consInv_openQ (Rw := TRow.triv) γA (1 : Qp).half.half.half Lk $$ [$Hci $Hcur] with
        ⟨Hcur, Hcur', %l, %s', %mi, %w, Hpart, Hrest, #Hir, HL⟩
      icases Hpart with (Hat | Hfz)
      rotate_left
      · iexfalso
        iapply frozen_thread_false γA s' _ mi w $$ [$Hfz $Hs]
      iunfold consInvAt at Hat
      icases Hat with ⟨Hci', Hst', Hmt', Hwr', %h1, %h2, %h3, Hfl, Htk, Hhc', %hwm'⟩
      icombine Hs Hst' gives %hs
      icombine Hmt Hmt' gives %hm
      obtain ⟨-, hs⟩ := hs
      obtain ⟨-, hm⟩ := hm
      subst hs
      try simp only at h1 h2
      have ht : ∃ m : MetaCI, metaIs D0 m ∧ uint.Z m.1 < uint.Z j := ⟨mm, hmD0, by rw [hm]; word⟩
      imod Hclose $$ [Hcur' Hrest HL Hci' Hst' Hmt' Hwr' Hfl Htk Hhc'] with -
      · inext
        iapply consInv_close (Rw := TRow.triv) γA l (⟨m0.1, m0.1, W64 0, false⟩ : ApplyState)
          (⟨m0.1, m0.1, W64 0, false⟩ : ApplyState) mi w (Int.le_refl _) _ _ ⟨rfl, rfl⟩ Lk
        iframe Hcur' Hrest Hir HL
        ileft
        iunfold consInvAt
        iframe Hci' Hst' Hmt' Hwr' Hfl Htk Hhc'
        ipureintro; exact ⟨h1, h2, h3, hwm'⟩
      imodintro
      isplitl [HW Hmt HTM Hhk Hbl HX Hrb Hfk HR]
      · iunfold backend.bStopView
        iframe HW HX Hrb Hfk HR Hhk
        iunfold batchLockInv
        iexists mm
        iframe Hmt HTM Hbl
      isplitl [Hs Hcur]
      · iunfold applyThreadQ; iframe Hs Hcur
      ipureintro; exact ht
    · -- Uniform recovery wand: releases `G0` for `bo.Close()`, allocates `πJ`, threads `bootTok` & `πJ.mt (1/4)`
      iintro %p %md %hmd Htk Hpp ⟨Hoh, HoR, ⟨Hpath, HKp⟩, HslN, HRk, Hcur1, -, HEx0, HnV, HnFk, HnCk⟩ Hcu8 Hbt Hlc Hnc
      obtain ⟨hmdI, hltm⟩ := hmd
      have hltm' : uint.Z m0.1 < uint.Z p.1 ∧ HkOk0 Hk0 ∧ π0.m0 = m0 := ⟨hltm, hHk0, rfl⟩
      imod boot_mark gBoot m0.1 p.1 (by omega) $$ [Hcur1] with ⟨HcurJ, #HbmJ⟩
      · iexact Hcur1
      ihave Hpath := selGH_openOutMH_stop $$ HstopB Hpath Hnc
      imod Hpath with ⟨Hnc, Hpath⟩
      ihave Htake := Htw $$ %p %io %γB %gx %γ0 %π0 %Hk0 %hltm' HinvA Htk Hpp HRk HKp HEx0 HnV HnFk HnCk Hpath Hlc Hnc
      imod Htake with ⟨Hnc, %Dj, %c1R, %s1R, %js, %FR, %hfrR, #HG0Rel, Hpp, Hheld, %hmJP, #HprJ, HIrJ, HQJ, Hcont2⟩
      obtain ⟨hmJ, hsvJ⟩ := hmJP
      -- Release `G0` on the old backend so `RecoverSnapshotBackend.specPrInGH` can close `bo` unguarded!
      ihave #HnBS_u := backend.isBackendSG_release (G0 γ0 π0 γB) _ _ _ _ _ _ _ _ _ $$ HnBS HG0Rel
      ihave #HnSC_u := backend.isStopChansMG_release (G0 γ0 π0 γB) _ _ _ _ _ _ _ $$ HnSC HG0Rel
      imod (ghostVar_alloc (GF := GF) p.1) with ⟨%γmtJ, HmtJ⟩
      icases ghostVar_halves γmtJ _ $$ HmtJ with ⟨HmtJa, HmtJb⟩
      icases (ghostVar_split_half γmtJ (1 : Qp).half p.1).1 $$ HmtJb with ⟨HmtJb1, HmtJb2⟩
      imod (dghostVar_alloc (GF := GF) false) with ⟨%γwrJ, HwrJ⟩
      imod (lsOwn_alloc (GF := GF) (uint.nat p.1)) with ⟨%γlsJ, HlsJ0, HlsJP⟩
      imod (batchWrites_alloc (GF := GF) lw p.1) with ⟨%γqJ, HqJ, -, HbwJ, HlwhJ⟩
      imod (token_alloc (GF := GF)) with ⟨%γpdJ, HpdJ⟩
      imod (dghostVar_alloc (GF := GF) (claimOfP (bootP (storage.openLimit cfg)) Dj)) with ⟨%γckJ, HckJ⟩
      imod hWA with ⟨%gxJ, HwRegJ, HlateWJ⟩
      let πJ : ApplyPhys := ⟨γmtJ, γwrJ, γpdJ, (p.1, metaTermOf Dj), γmtJ, γmtJ, γmtJ, metaRaftTermOf Dj, γckJ, γlsJ, γqJ, γmtJ, default, (bootBT, 4, storage.openLimit cfg), γci.rs⟩
      have hπJfacts : πJ.m0 = (p.1, metaTermOf Dj) ∧ πJ.rk0 = metaRaftTermOf Dj ∧
          πJ.bP = bootP (storage.openLimit cfg) ∧ πJ.rs = γA.ci.rs :=
        ⟨rfl, rfl, rfl, hrs0⟩
      imod Hcont2 $$ %πJ %hπJfacts HwrJ Hbt HmtJb1 Hcu8 Hnc with ⟨Hnc, HolLJ, HcrJ, Hbw, HswJ⟩
      ihave HlsJ : lsOwn (GF := GF) πJ $$ [HlsJ0]
      · iunfold lsOwn; iexact HlsJ0
      ihave #HesPkgV3 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
      · iPkgInit
      ihave #HmSJ : iprop(□ ∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
          ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
          backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
          backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
          ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
            backend.isBackend γB P W (batchLockInv (γA.withPh π) (TMJ p.1 π γB P Ir' Q')) b
              (Pr1 (γA.withPh (futPhys πJ γB))) -∗
            metaSlot γB P b -∗
            applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
              go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) $$ []
      · iintro !> %π %γB %P %D %hc Hhk Hbf
        ihave #HmSP := bootstrapBackend.metaSnap.rowsAtG_TM hMS (TMJ p.1) γA hγrd Lk (Pr1 (γA.withPh (futPhys πJ γB))) $$ [$HinvA $HesPkgV3]
        icases HmSP $$ %π %γB %P %D %hc Hhk Hbf with ⟨Hhk, Hbf, HmW⟩
        iframe Hhk Hbf
        iintro %Ir' %Q' %W %b #Hb Hsl
        iapply HmW $$ %(fun _ => iprop(True)) %Ir' %Q' %W %b [] Hsl
        iapply backend.isBackendG_of_true $$ Hb
      iunfold bootOpenLawRFPTMGH at HolLJ
      imod HolLJ $$ %gBoot %γA %πJ %gxJ %bh %cil %cfg.Logger' %hmJ Hspkg Hbpkg Hschpkg Hcipkg Hbh HisCIA Htp HinvA
        with ⟨%HkJ, %hHkJ, #HhkRJ, HcertJ, #HseedJ⟩
      ihave HcreateJ := HcrJ $$ %(mvcc.api.mvccW gxJ) HbwJ HmSJ HprJ HinvA HpdJ HmtJa HckJ HlateWJ HIrJ HQJ
      ihave Hbun := Hbw $$ %(bootP (storage.openLimit cfg)) %(fun _ => mvcc.api.mvccW gxJ)
        %(fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
            (TMJ p.1 (futPhys πJ γB') γB' (bootP (storage.openLimit cfg)) (Ir γB') (Q γB')))
      iunfold bkRecPartsQ at Hbun
      icases Hbun with ⟨%J, HpQ, HrenS, Hcont⟩
      ihave #HspJ : iprop(□ (bootIdx (GF := GF) γA.reg γA.dn πJ.m0.1 -∗
          ⌜πJ.m0.1 = W64 0⌝ ∨ □ ciSaved gBoot cl γ0 πJ.m0.1 πJ.m0.2 (W64 0))) $$ []
      · iintro !> #Hb
        icases HprJ with (%h | #h)
        · ileft; ipureintro; exact h
        · iright; imodintro
          rw [ciSaved_eq_at]; iunfold ciSavedAt
          isplitr
          · iunfold srvCIP; iframe h; iright; iexact Hb
          ileft; iframe HbmJ; ipureintro; rfl
      ihave #HcrJ0 := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg))
        (batchLockInv γA (TM0 π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (batchLockInv γA (TM0h γA π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) iprop(True) b
        (Pr := Pr0 (γ0.withPh (futPhys π0 γB))) (Hk := Hk0 γB)
      imodintro
      iframe Hnc Hpp
      iexists πJ, Dj, (GJ p.1 Dj γA πJ), (fun _ => mvcc.api.mvccW gxJ), (ExOutJ p.1 Dj γA πJ gxJ), γB.db, (RecPost p.1 Dj),
        iprop(mvcc.api.mvccWReg gxJ ∗ (⌜p.1 = W64 0⌝ ∨ □ srvCIPair cl p.1 (metaTermOf Dj)) ∗ bootCursor gBoot p.1 ∗ lastWriteHalf πJ.q p.1),
        c1R, s1R, FR, bmJ p.1 Dj γA πJ, QuJ p.1 γA πJ, QcJ p.1 γA πJ, QcJOut p.1 γA πJ, QrJ p.1 Dj, Ir, Q,
        (fun γB' => Pr1 (γA.withPh (futPhys πJ γB'))), HkJ
      isplitr
      · ipureintro
        exact ⟨rfl, hfrR.1, hfrR.2, hmJ, rfl, rfl, rfl, hπJfacts.2.2.2, rfl, ⟨gxJ, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hHkJ⟩
      isplitr [HswJ]
      rotate_left
      · iintro %is %i1 %γB2
        iapply HswJ $$ %is %i1 %γB2 %gxJ %HkJ
      iintro HslE'
      ihave HslotB : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HslE' HslN]
      · cases beE
        · simp only [Bool.false_eq_true, ↓reduceIte]; iexact HslN
        · simp only [↓reduceIte]; iexact HslE'
      iunfold metaSlot at HslotB
      icases HslotB with ⟨-, HoM⟩
      iunfold backend.rdOpenRest at HoR
      icases HoR with ⟨Hop, Hos⟩
      ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
      · iframe Hos HoM
      ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
      · iframe Hoh Hop Hos
      iunfold recSnapPreMPrSelTMGH
      iunfold rsbRecPreMQPrGHWith
      rw [hmdI]
      iframe HmtJb2 HlsJ HspJ HwRegJ HprJ HcurJ HlwhJ
      iexists (batchLockInv γA (TM0h γA π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))), iprop(True), (Hk0 γB)
      iframe HnBS_u HnSC_u Hop1 HcrJ0
      isplitl [HcertJ HcreateJ HqJ HlsJP]
      · iintro %is
        obtain ⟨SeedJ, hseedJ, hpassJ⟩ := hOpenJ p.1 Dj is γA πJ gxJ HkJ rfl
        iexists (snapOpenKR_TMGH (GJ p.1 Dj γA πJ) (TMJ p.1) γA πJ (bootP (storage.openLimit cfg)) Dj Ir Q
          (fun γB' => Pr1 (γA.withPh (futPhys πJ γB'))) SeedJ)
        isplitr
        · ipureintro; exact hpassJ
        iunfold storage.openPreRGH
        iframe Hfg HhkRJ Hvoff Hzlg
        isplitr; · ipureintro; exact ⟨hdbo, hcfg.1, bootP_WfAt hWf hmJ hsvJ, rfl, hdd⟩
        iintro %i0 %γ' ⟨Hhk, Hhc, Hbf⟩
        imod HcertJ $$ %is %i0 %γ' HqJ with ⟨HqJ, HicJ, HGJ, HExJ⟩
        ihave #HmSPJ := bootstrapBackend.metaSnap.rowsAtG_TM hMS (TMJ p.1) γA hγrd Lk (Pr1 (γA.withPh (futPhys πJ γ'))) $$ [$HinvA $HesPkgV3]
        icases HmSPJ $$ %(futPhys πJ γ') %γ' %(bootP (storage.openLimit cfg)) %Dj [] Hhk Hbf with ⟨Hhk, Hbf, HmWJ⟩
        · ipureintro; exact ⟨hciK, hmJ, rfl, rfl, rfl, rfl⟩
        imod HcreateJ $$ HqJ %γ' [Hhk Hhc Hbf] with ⟨HW, HPk, HK, Hlaw⟩
        · iframe Hhk Hhc Hbf
        ihave #HlsLbJ := monoNatLbOwn_get γlsJ (1 : Qp).half (uint.nat p.1) $$ HlsJP
        ihave HPrJ' := HseedJ $$ %γ' HlsJP
        imod hseedJ γ' $$ [HExJ HPrJ'] with ⟨HPrJ', HExJ⟩
        · isplitr
          · iExactEq HlsLbJ; rfl
          iframe HExJ HPrJ'
        imodintro
        iframe HW HPk HicJ HPrJ' HGJ Hlaw
        iunfold snapOpenKR_TMGH
        iframe HExJ
        isplitl [HK]
        · iExactEq HK; rfl
        iintro %Ir' %Q' %W %b' Hb Hsl
        iapply HmWJ $$ %(GJ p.1 Dj γA πJ γ') %Ir' %Q' %W %b' Hb Hsl
      iexists js
      iframe Hheld
      iexists J
      iframe HpQ Hcont
      iintro %D0 #Hra %ht
      iapply HrenS $$ %D0 Hra %ht
  try dsimp only at *
  (try wp_auto)
  icases Hr with (⟨⟨He, %Hsn, %Hbe'⟩, Hst, Hown, Hrt, HslE, HRh⟩ |
    ⟨⟨%Herr, %Hsn, %Hbe'⟩, Hpe, Hst, Hown, Hrt, HslE, HRh⟩ |
    ⟨%Herr, %p, Hpp, Hsn, Hr⟩)
  · -- recoverSnapshot returned an error: close guarded backend and return error
    subst Hbe'
    ihave %Herr := hA.ne _ $$ He
    cases err' with
    | nil => exact absurd rfl Herr
    | ok ei =>
    (try wp_auto)
    icases HRh with ⟨Hoh, HoR, -, HslN, -, -, -, -, -, -, -⟩
    iunfold backend.rdOpenRest at HoR
    icases HoR with ⟨Hop, Hos⟩
    ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HslE HslN]
    · cases beE
      · simp only [Bool.false_eq_true, ↓reduceIte]; iexact HslN
      · simp only [↓reduceIte]; iexact HslE
    iunfold metaSlot at Hslot
    icases Hslot with ⟨-, HoM⟩
    ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
    · iframe Hos HoM
    ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
    · iframe Hoh Hop Hos
    ihave #Hcr := backend.commitReq_trueG (GF := GF) (G0 γ0 π0 γB) γB (bootP (storage.openLimit cfg))
      (batchLockInv γA (TM0 π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      (batchLockInv γA (TM0h γA π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) iprop(True) b
      (Pr := Pr0 (γ0.withPh (futPhys π0 γB))) (Hk := Hk0 γB)
    wp_apply (hClose (G0 γ0 π0 γB) γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
        (batchLockInv γA (TM0 π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (batchLockInv γA (TM0h γA π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) iprop(True)
        (Pr0 (γ0.withPh (futPhys π0 γB))) (Hk0 γB) b iprop(True) iprop(True) ((md0 γ0 π0).at io).tagOf)
      $$ [Hop1] as %ec -
    · iframe HnBS HnSC Hop1 Hcr
    (try wp_auto)
    iapply HΦ
    ileft
    iexact He
  · -- Empty snaps arm (`sn = null`, `be' = rsbBe b`)
    subst Herr Hsn Hbe'
    (try wp_auto)
    icases HRh with ⟨Hoh, HoR, ⟨Hpath, HKp⟩, HslN, HRk, Hcur1, Hlwh0, HEx0, HnV, HnFk, HnCk⟩
    imod finish_cursor γA Lk gBoot $$ HinvA Hbtok Hcur1 with ⟨#HbtEnd, #Hseal⟩
    iunfold backend.rdOpenRest at HoR
    icases HoR with ⟨Hop, Hos⟩
    ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HslE HslN]
    · cases beE
      · simp only [Bool.false_eq_true, ↓reduceIte]; iexact HslN
      · simp only [↓reduceIte]; iexact HslE
    wp_if_destruct
    · (try wp_auto)
      iunfold metaSlot at Hslot
      icases Hslot with ⟨HrdM, HoM⟩
      ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
      · iframe HnRd HrdM
      ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
      · iframe Hos HoM
      ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
      · iframe Hoh Hop Hos
      obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
        bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
      iapply HΦ
      iright
      isplitr; · ipureintro; rfl
      iframe HWpost
      ileft
      iframe Hpe HRk HKp
      iexists gBoot, _, γ0, π0, cil, bootKB γB b gx (storage.openLimit cfg), io, Hk0
      iframe «$r0» Hlwh0 HEx0
      isplitr; · ipureintro; exact ⟨rfl, hbeE.1, hbeE.2, ⟨hm0, rfl⟩, rfl, rfl⟩
      isplitr; · ipureintro; exact hHk0
      isplitl [Hwb2]; · iunfold backend.wbTok; iexact Hwb2
      ihave Hpath := selGH_openOutMH_congrR rfl rfl rfl rfl rfl (Qo' := QcSOut γ0 π0) (by funext _; rfl) rfl rfl
        (γ := γB) (P := bootP (storage.openLimit cfg))
        (W := fun _ => mvcc.api.mvccW gx)
        (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (TM0 (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (Pkh := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (TM0h (γ0.withPh (futPhys π0 γB)) (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
        (P' := (bootKB γB b gx (storage.openLimit cfg)).P)
        (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
        (Pk' := fun γB' => batchLockInv γA (TM0 γA.ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
        (Pkh' := fun γB' => batchLockInv γA (TM0h γA γA.ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
        (Pr' := fun _ => Pr0 γA) (Hk' := fun _ => Hk0 γB) $$ Hpath
      isplitl [Hst Happ Hown Hrt HwReg Hpath]
      · iunfold bootBackendRowsRXQSG
        iframe Happ Hown Hrt HwReg HisCIA HbtEnd Hseal Hseal0 HhkAt Hbfile HinvA
        isplitr; · ipureintro; rfl
        isplitr; · iexists cfg.Logger'; iexact Hbh
        isplitl [Hst]
        · iexists _
          iframe Hst
          isplitr; · ipureintro; left; rfl
          iapply ciLoadSup_of_loaded
          simp [stLoaded, γA, π', π0]
        isplitr
        · iintro Hsl
          iapply (applyMeta_of_at γA γB (bootP (storage.openLimit cfg)) b _ rfl rfl rfl rfl)
          iunfold applyMetaAt
          isplitr; · ipureintro; exact Hbq
          isplitl [Hsl]; · iExactEq Hsl; rfl
          iexact Hmeta
        isplitr
        · iunfold bootMetaAt
          isplitr; · ipureintro; exact Hbq
          first | iexact Hmeta | (imodintro; iExactEq Hmeta; rfl)
        isplitr
        · iunfold bootMetaAtRT0Q
          isplitr
          · ipureintro; first | exact Hbq | rfl
          first | iexact HrtAx | (imodintro; first | iexact HrtAx | (iExactEq HrtAx; rfl))
        isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
        isplitr; · iexact HmSA
        isplitr
        · ipureintro
          exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩
        iExactEq Hpath; rfl
      · iunfold bootBackendNewInMSelTMGH
        isplitr [HnCk]
        rotate_left
        · rw [bootKB_P_eq]; iExactEq HnCk; rfl
        iunfold backend.newPostKMGInH
        rw [bootKB_P_eq]
        iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk
        iunfold bootLeft; iframe HwbL HoAB
    · ihave #HmSz := backend.metricsInv_of_isBackendG (G0 γ0 π0 γB) γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
        (batchLockInv γA (TM0 π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) b
        (Pr0 (γ0.withPh (futPhys π0 γB))) $$ HnB
      wp_apply (hSize b) $$ [$Hbpkg $HmSz] as %s1 -
      wp_apply (hSIU (G0 γ0 π0 γB) γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
        (batchLockInv γA (TM0 π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (Pr0 (γ0.withPh (futPhys π0 γB))) b) $$ [$Hbpkg $HnB] as %s2 -
      (try wp_auto)
      wp_apply hI64 as %f1 -
      wp_apply hHB as %str1 -
      wp_apply hStr as %f2 -
      wp_apply hI64 as %f3 -
      wp_apply hHB as %str2 -
      wp_apply hStr as %f4 -
      wp_apply wp_slice_literal
      isplitr; · ipureintro; rfl
      iintro %fsl2 -
      wp_auto
      wp_apply hInfo
      · iexact Hzlg
      (try wp_auto)
      ihave #HmV := bootMetaAt_gateQ γA (1 : Qp).half.half γB (bootP (storage.openLimit cfg)) b _
        ⟨γA.m0.1, m0.1, W64 0, false⟩ ⟨rfl, Or.inr rfl⟩ (Lk := Lk) $$ HinvA []
      · iunfold bootMetaAt
        isplitr; · ipureintro; rfl
        iexact Hmeta
      iunfold isMetaBackend at HmV
      icases HmV with ⟨%bi, %Hbi, #HRTx⟩
      cases Hbi
      wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
      wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta γA.m0)
          iprop(metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b ∗
            applyThreadQ γA (1 : Qp).half.half ⟨γA.m0.1, m0.1, W64 0, false⟩))
        $$ [$Hschpkg $Hzlg $Hrtx $Hslot $Hst] as %ev ⟨⟨Hslot, Hst⟩, Hev⟩
      · iapply pureMeta_viewOpen
      (try wp_auto)
      cases ev with
      | ok ei =>
        (try wp_auto)
        wp_apply hZE as %fe -
        wp_apply wp_slice_literal
        isplitr; · ipureintro; rfl
        iintro %fsl3 -
        wp_auto
        wp_apply hErr
        · iexact Hzlg
        (try wp_auto)
        iunfold metaSlot at Hslot
        icases Hslot with ⟨-, HoM⟩
        ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
        · iframe Hos HoM
        ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
        · iframe Hoh Hop Hos
        ihave #Hcr2 := backend.commitReq_trueG (GF := GF) (G0 γ0 π0 γB) γB (bootP (storage.openLimit cfg))
          (batchLockInv γA (TM0 π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          (batchLockInv γA (TM0h γA π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) iprop(True) b
          (Pr := Pr0 (γ0.withPh (futPhys π0 γB))) (Hk := Hk0 γB)
        wp_apply (hClose (G0 γ0 π0 γB) γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
          (batchLockInv γA (TM0 π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          (batchLockInv γA (TM0h γA π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) iprop(True)
          (Pr0 (γ0.withPh (futPhys π0 γB))) (Hk0 γB) b iprop(True) iprop(True) ((md0 γ0 π0).at io).tagOf) $$ [Hop1] as %ec2 -
        · iframe HnBS HnSC Hop1 Hcr2
        (try wp_auto)
        iapply HΦ
        ileft
        iapply errOrNil_ne Er _ (by simp) $$ Hev
      | nil =>
        (try wp_auto)
        iunfold metaSlot at Hslot
        icases Hslot with ⟨HrdM, HoM⟩
        ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
        · iframe HnRd HrdM
        ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
        · iframe Hos HoM
        ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
        · iframe Hoh Hop Hos
        obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
          bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
        iapply HΦ
        iright
        isplitr; · ipureintro; rfl
        iframe HWpost
        ileft
        iframe Hpe HRk HKp
        iexists gBoot, _, γ0, π0, cil, bootKB γB b gx (storage.openLimit cfg), io, Hk0
        iframe «$r0» Hlwh0 HEx0
        isplitr; · ipureintro; exact ⟨rfl, hbeE.1, hbeE.2, ⟨hm0, rfl⟩, rfl, rfl⟩
        isplitr; · ipureintro; exact hHk0
        isplitl [Hwb2]; · iunfold backend.wbTok; iexact Hwb2
        ihave Hpath := selGH_openOutMH_congrR rfl rfl rfl rfl rfl (Qo' := Qc0Out γ0 π0) (by funext _; rfl) rfl rfl
          (γ := γB) (P := bootP (storage.openLimit cfg))
          (W := fun _ => mvcc.api.mvccW gx)
          (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (TM0 (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          (Pkh := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (TM0h (γ0.withPh (futPhys π0 γB)) (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
          (P' := (bootKB γB b gx (storage.openLimit cfg)).P)
          (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
          (Pk' := fun γB' => batchLockInv γA (TM0 γA.ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
          (Pkh' := fun γB' => batchLockInv γA (TM0h γA γA.ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
          (Pr' := fun _ => Pr0 γA) (Hk' := fun _ => Hk0 γB) $$ Hpath
        isplitl [Hst Happ Hown Hrt HwReg Hpath]
        · iunfold bootBackendRowsRXQSG
          iframe Happ Hown Hrt HwReg HisCIA HbtEnd Hseal Hseal0 HhkAt Hbfile HinvA
          isplitr; · ipureintro; rfl
          isplitr; · iexists cfg.Logger'; iexact Hbh
          isplitl [Hst]
          · iexists _
            iframe Hst
            isplitr; · ipureintro; left; rfl
            iapply ciLoadSup_of_loaded
            simp [stLoaded, γA, π', π0]
          isplitr
          · iintro Hsl
            iapply (applyMeta_of_at γA γB (bootP (storage.openLimit cfg)) b _ rfl rfl rfl rfl)
            iunfold applyMetaAt
            isplitr; · ipureintro; exact Hbq
            isplitl [Hsl]; · iExactEq Hsl; rfl
            iexact Hmeta
          isplitr
          · iunfold bootMetaAt
            isplitr; · ipureintro; exact Hbq
            first | iexact Hmeta | (imodintro; iExactEq Hmeta; rfl)
          isplitr
          · iunfold bootMetaAtRT0Q
            isplitr
            · ipureintro; first | exact Hbq | rfl
            first | iexact HrtAx | (imodintro; first | iexact HrtAx | (iExactEq HrtAx; rfl))
          isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
          isplitr; · iexact HmSA
          isplitr
          · ipureintro
            exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩
          iExactEq Hpath; rfl
        · iunfold bootBackendNewInMSelTMGH
          isplitr [HnCk]
          rotate_left
          · rw [bootKB_P_eq]; iExactEq HnCk; rfl
          iunfold backend.newPostKMGInH
          rw [bootKB_P_eq]
          iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk
          iunfold bootLeft; iframe HwbL HoAB
  · -- Non-empty snaps arm (`p`, `Hpp`, `Hsn`)
    subst Herr
    (try wp_auto)
    icases Hr with (⟨⟨%hle, %Hbe'⟩, Hst, Hown, Hrt, HslE, HRh⟩ | Hr)
    · -- Skip recovery
      subst Hbe'
      icases HRh with ⟨Hoh, HoR, ⟨Hpath, HKp⟩, HslN, HRk, Hcur1, Hlwh0, HEx0, HnV, HnFk, HnCk⟩
      imod finish_cursor γA Lk gBoot $$ HinvA Hbtok Hcur1 with ⟨#HbtEnd, #Hseal⟩
      iunfold backend.rdOpenRest at HoR
      icases HoR with ⟨Hop, Hos⟩
      ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HslE HslN]
      · cases beE
        · simp only [Bool.false_eq_true, ↓reduceIte]; iexact HslN
        · simp only [↓reduceIte]; iexact HslE
      wp_if_destruct
      · (try wp_auto)
        iunfold metaSlot at Hslot
        icases Hslot with ⟨HrdM, HoM⟩
        ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
        · iframe HnRd HrdM
        ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
        · iframe Hos HoM
        ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
        · iframe Hoh Hop Hos
        obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
          bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
        iapply HΦ
        iright
        isplitr; · ipureintro; rfl
        iframe HWpost
        iright
        iexists p
        iframe Hpp
        iexists gBoot, _, γA, cil, bootKB γB b gx (storage.openLimit cfg), D
        iframe «$r0» Hsn
        isplitr; · ipureintro; exact ⟨hbeE.1, hbeE.2, ⟨hm0, rfl⟩, bootKB_P_eq γB b gx (storage.openLimit cfg)⟩
        isplitl [Hwb2]; · iunfold backend.wbTok; iexact Hwb2
        ileft
        iframe HRk HKp
        isplitr; · ipureintro; exact ⟨hle, rfl, rfl⟩
        iexists γ0, π0, io, Hk0
        iframe Hlwh0 HEx0
        isplitr; · ipureintro; exact ⟨rfl, rfl, hHk0⟩
        ihave Hpath := selGH_openOutMH_congrR rfl rfl rfl rfl rfl (Qo' := QcSOut γ0 π0) (by funext _; rfl) rfl rfl
          (γ := γB) (P := bootP (storage.openLimit cfg))
          (W := fun _ => mvcc.api.mvccW gx)
          (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (TM0 (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          (Pkh := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (TM0h (γ0.withPh (futPhys π0 γB)) (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
          (P' := (bootKB γB b gx (storage.openLimit cfg)).P)
          (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
          (Pk' := fun γB' => batchLockInv γA (TM0 γA.ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
          (Pkh' := fun γB' => batchLockInv γA (TM0h γA γA.ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
          (Pr' := fun _ => Pr0 γA) (Hk' := fun _ => Hk0 γB) $$ Hpath
        isplitl [Hst Happ Hown Hrt HwReg Hpath]
        · iunfold bootBackendRowsRXQSG
          iframe Happ Hown Hrt HwReg HisCIA HbtEnd Hseal Hseal0 HhkAt Hbfile HinvA
          isplitr; · ipureintro; rfl
          isplitr; · iexists cfg.Logger'; iexact Hbh
          isplitl [Hst]
          · iexists _
            iframe Hst
            isplitr; · ipureintro; left; rfl
            iapply ciLoadSup_of_loaded
            simp [stLoaded, γA, π', π0]
          isplitr
          · iintro Hsl
            iapply (applyMeta_of_at γA γB (bootP (storage.openLimit cfg)) b _ rfl rfl rfl rfl)
            iunfold applyMetaAt
            isplitr; · ipureintro; exact Hbq
            isplitl [Hsl]; · iExactEq Hsl; rfl
            iexact Hmeta
          isplitr
          · iunfold bootMetaAt
            isplitr; · ipureintro; exact Hbq
            first | iexact Hmeta | (imodintro; iExactEq Hmeta; rfl)
          isplitr
          · iunfold bootMetaAtRT0Q
            isplitr
            · ipureintro; first | exact Hbq | rfl
            first | iexact HrtAx | (imodintro; first | iexact HrtAx | (iExactEq HrtAx; rfl))
          isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
          isplitr; · iexact HmSA
          isplitr
          · ipureintro
            exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩
          iExactEq Hpath; rfl
        · iunfold bootBackendNewInMSelTMGH
          isplitr [HnCk]
          rotate_left
          · rw [bootKB_P_eq]; iExactEq HnCk; rfl
          iunfold backend.newPostKMGInH
          rw [bootKB_P_eq]
          iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk
          iunfold bootLeft; iframe HwbL HoAB
      · ihave #HmSz := backend.metricsInv_of_isBackendG (G0 γ0 π0 γB) γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
          (batchLockInv γA (TM0 π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) b
          (Pr0 (γ0.withPh (futPhys π0 γB))) $$ HnB
        wp_apply (hSize b) $$ [$Hbpkg $HmSz] as %s1 -
        wp_apply (hSIU (G0 γ0 π0 γB) γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
          (batchLockInv γA (TM0 π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          (Pr0 (γ0.withPh (futPhys π0 γB))) b) $$ [$Hbpkg $HnB] as %s2 -
        (try wp_auto)
        wp_apply hI64 as %f1 -
        wp_apply hHB as %str1 -
        wp_apply hStr as %f2 -
        wp_apply hI64 as %f3 -
        wp_apply hHB as %str2 -
        wp_apply hStr as %f4 -
        wp_apply wp_slice_literal
        isplitr; · ipureintro; rfl
        iintro %fsl2 -
        wp_auto
        wp_apply hInfo
        · iexact Hzlg
        (try wp_auto)
        ihave #HmV := bootMetaAt_gateQ γA (1 : Qp).half.half γB (bootP (storage.openLimit cfg)) b _
          ⟨γA.m0.1, m0.1, W64 0, false⟩ ⟨rfl, Or.inr rfl⟩ (Lk := Lk) $$ HinvA []
        · iunfold bootMetaAt
          isplitr; · ipureintro; rfl
          iexact Hmeta
        iunfold isMetaBackend at HmV
        icases HmV with ⟨%bi, %Hbi, #HRTx⟩
        cases Hbi
        wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
        wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta γA.m0)
            iprop(metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b ∗
              applyThreadQ γA (1 : Qp).half.half ⟨γA.m0.1, m0.1, W64 0, false⟩))
          $$ [$Hschpkg $Hzlg $Hrtx $Hslot $Hst] as %ev ⟨⟨Hslot, Hst⟩, Hev⟩
        · iapply pureMeta_viewOpen
        (try wp_auto)
        cases ev with
        | ok ei =>
          (try wp_auto)
          wp_apply hZE as %fe -
          wp_apply wp_slice_literal
          isplitr; · ipureintro; rfl
          iintro %fsl3 -
          wp_auto
          wp_apply hErr
          · iexact Hzlg
          (try wp_auto)
          iunfold metaSlot at Hslot
          icases Hslot with ⟨-, HoM⟩
          ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
          · iframe Hos HoM
          ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
          · iframe Hoh Hop Hos
          ihave #Hcr2 := backend.commitReq_trueG (GF := GF) (G0 γ0 π0 γB) γB (bootP (storage.openLimit cfg))
            (batchLockInv γA (TM0 π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
            (batchLockInv γA (TM0h γA π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) iprop(True) b
            (Pr := Pr0 (γ0.withPh (futPhys π0 γB))) (Hk := Hk0 γB)
          wp_apply (hClose (G0 γ0 π0 γB) γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
            (batchLockInv γA (TM0 π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
            (batchLockInv γA (TM0h γA π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) iprop(True)
            (Pr0 (γ0.withPh (futPhys π0 γB))) (Hk0 γB) b iprop(True) iprop(True) ((md0 γ0 π0).at io).tagOf) $$ [Hop1] as %ec2 -
          · iframe HnBS HnSC Hop1 Hcr2
          (try wp_auto)
          iapply HΦ
          ileft
          iapply errOrNil_ne Er _ (by simp) $$ Hev
        | nil =>
          (try wp_auto)
          iunfold metaSlot at Hslot
          icases Hslot with ⟨HrdM, HoM⟩
          ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
          · iframe HnRd HrdM
          ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
          · iframe Hos HoM
          ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
          · iframe Hoh Hop Hos
          obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
            bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
          iapply HΦ
          iright
          isplitr; · ipureintro; rfl
          iframe HWpost
          iright
          iexists p
          iframe Hpp
          iexists gBoot, _, γA, cil, bootKB γB b gx (storage.openLimit cfg), D
          iframe «$r0» Hsn
          isplitr; · ipureintro; exact ⟨hbeE.1, hbeE.2, ⟨hm0, rfl⟩, bootKB_P_eq γB b gx (storage.openLimit cfg)⟩
          isplitl [Hwb2]; · iunfold backend.wbTok; iexact Hwb2
          ileft
          iframe HRk HKp
          isplitr; · ipureintro; exact ⟨hle, rfl, rfl⟩
          iexists γ0, π0, io, Hk0
          iframe Hlwh0 HEx0
          isplitr; · ipureintro; exact ⟨rfl, rfl, hHk0⟩
          ihave Hpath := selGH_openOutMH_congrR rfl rfl rfl rfl rfl (Qo' := Qc0Out γ0 π0) (by funext _; rfl) rfl rfl
            (γ := γB) (P := bootP (storage.openLimit cfg))
            (W := fun _ => mvcc.api.mvccW gx)
            (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
              (TM0 (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
            (Pkh := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
              (TM0h (γ0.withPh (futPhys π0 γB)) (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
            (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
            (P' := (bootKB γB b gx (storage.openLimit cfg)).P)
            (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
            (Pk' := fun γB' => batchLockInv γA (TM0 γA.ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
            (Pkh' := fun γB' => batchLockInv γA (TM0h γA γA.ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
            (Pr' := fun _ => Pr0 γA) (Hk' := fun _ => Hk0 γB) $$ Hpath
          isplitl [Hst Happ Hown Hrt HwReg Hpath]
          · iunfold bootBackendRowsRXQSG
            iframe Happ Hown Hrt HwReg HisCIA HbtEnd Hseal Hseal0 HhkAt Hbfile HinvA
            isplitr; · ipureintro; rfl
            isplitr; · iexists cfg.Logger'; iexact Hbh
            isplitl [Hst]
            · iexists _
              iframe Hst
              isplitr; · ipureintro; left; rfl
              iapply ciLoadSup_of_loaded
              simp [stLoaded, γA, π', π0]
            isplitr
            · iintro Hsl
              iapply (applyMeta_of_at γA γB (bootP (storage.openLimit cfg)) b _ rfl rfl rfl rfl)
              iunfold applyMetaAt
              isplitr; · ipureintro; exact Hbq
              isplitl [Hsl]; · iExactEq Hsl; rfl
              iexact Hmeta
            isplitr
            · iunfold bootMetaAt
              isplitr; · ipureintro; exact Hbq
              first | iexact Hmeta | (imodintro; iExactEq Hmeta; rfl)
            isplitr
            · iunfold bootMetaAtRT0Q
              isplitr
              · ipureintro; first | exact Hbq | rfl
              first | iexact HrtAx | (imodintro; first | iexact HrtAx | (iExactEq HrtAx; rfl))
            isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
            isplitr; · iexact HmSA
            isplitr
            · ipureintro
              exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩
            iExactEq Hpath; rfl
          · iunfold bootBackendNewInMSelTMGH
            isplitr [HnCk]
            rotate_left
            · rw [bootKB_P_eq]; iExactEq HnCk; rfl
            iunfold backend.newPostKMGInH
            rw [bootKB_P_eq]
            iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk
            iunfold bootLeft; iframe HwbL HoAB
    · -- Recovery branch (`uint.Z m0.1 < uint.Z p.1`)
      icases Hr with ⟨%hlt, %πJ, %Dj, %G1, %WJ, %Ex1, %γdJ, %RJ, %KJ, %bm1, %Qc1, %Qo1', %Qr1, %Ir1, %Qm1, %PrJ, %HkJ,
        %hrec, -, HKJ, -, %is, %b2, %γB2, %i1, %Hbe', Hst, #Hregd, Hown, Hrt, HrN, HExJ, #HhkN, HpathN, HRJ, #HbfN, Hren⟩
      obtain ⟨hπJ1, hmJ, hπJm, hπJrk, hπJbP, hπJrs, rfl, ⟨gxJ, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, hIr1, hQm1, rfl, hHkJ⟩ := hrec
      subst hIr1 hQm1 Hbe'
      icases HKJ with ⟨HwReg2, #HprN, HcurJ, HlwhJ⟩
      let γA2 := γA.withPh (futPhys πJ γB2)
      ihave #HinvA2 : inv applyN (consInv (GF := GF) γA2 TRow.triv Lk) $$ []
      · rw [show consInv (GF := GF) γA2 TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
      ihave #HisCIA2 : isCI cil γA2.ci (ciSaved gBoot cl γA2) $$ []
      · rw [show ciSaved (GF := GF) gBoot cl γA2 = ciSaved gBoot cl γ0 from rfl]; iexact HisCI0
      ihave #HesPkgV4 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
      · iPkgInit
      ihave #HmSA2 := bootstrapBackend.metaSnap.rowsAtG_TM hMS (TMJ p.1) γA2 hγrd Lk $$ [$HinvA2 $HesPkgV4]
      iunfold applyThreadQ at Hst
      icases Hst with ⟨Hst, Hcu⟩
      rw [show bootTok (GF := GF) γA = bootTok γA2 from rfl]
      imod boot_mintQ (Rw := TRow.triv) γA2 (1 : Qp).half.half (Lk := Lk) $$ HinvA2 Hbtok Hcu with ⟨Hbtok, Hcu, #Hbi2⟩
      have hγA2m : γA2.m0 = (p.1, metaTermOf Dj) := hπJm
      have hγA2m1 : γA2.m0.1 = p.1 := hπJ1
      imod finish_cursor γA2 Lk gBoot $$ HinvA2 Hbtok [HcurJ] with ⟨#HbtEnd2, #Hseal2⟩
      · rw [hγA2m1]; iexact HcurJ
      ihave #Hsup2 : iprop(⌜(if beE then πJ.m0.1 else W64 0) = γA2.m0.1 ∨ (if beE then πJ.m0.1 else W64 0) = W64 0⌝ ∗
          ciLoadSup (GF := GF) cl γA2 ⟨if beE then πJ.m0.1 else W64 0, γA2.m0.1, W64 0, false⟩) $$ []
      · cases beE
        · simp only [Bool.false_eq_true, ↓reduceIte]
          isplitr; · ipureintro; simp
          iunfold ciLoadSup
          icases HprN with (%h | #h)
          · ileft; ipureintro
            show (stLoaded γA2 ⟨W64 0, γA2.m0.1, W64 0, false⟩ = ⟨W64 0, γA2.m0.1, W64 0, false⟩)
            simp [stLoaded]; rw [hγA2m1]; exact h
          · iright; imodintro; rw [hγA2m]; iframe h; rw [← hγA2m]; iexact Hbi2
        · simp only [↓reduceIte]
          isplitr; · ipureintro; left; rfl
          iapply ciLoadSup_of_loaded
          simp [stLoaded, γA2]
      ihave Hst : applyThreadQ (GF := GF) γA2 (1 : Qp).half.half ⟨if beE then πJ.m0.1 else W64 0, γA2.m0.1, W64 0, false⟩ $$ [Hst Hcu]
      · iunfold applyThreadQ; iframe Hst Hcu
      iunfold recSnapNewMPrInSelGH at HrN
      icases HrN with ⟨HrN, #HbmN, HnCk2⟩
      iunfold backend.newPostKMGInH at HrN
      icases HrN with ⟨#HnBS2, #HnSC2, ⟨Ho2, Hwb2a⟩, HnV2, HnH2, HnRB2, HnRd2, HnDl2, HnFk2, HnSr2, HnTok2, HnOk2⟩
      ihave #HnB2 := backend.isBackendSG_isBackendG (GJ p.1 Dj γA πJ γB2) _ _ _ _ _ _ _ (Pr1 γA2) $$ HnBS2
      ihave #HrtA2 := hRT0Q γA2 TRow.triv Lk $$ [$HinvA2 $HesPkgV4]
      have hHrtA2P : ciKeys (bootP (storage.openLimit cfg)) ∧ γA2.ph.hkc = γB2.hkc ∧ γA2.ph.rs = γA2.ci.rs :=
        ⟨hciK, rfl, hπJrs⟩
      ihave #HrtA2 := HrtA2 $$ %(GJ p.1 Dj γA πJ γB2) %γB2 %(bootP (storage.openLimit cfg)) %hHrtA2P HnB2
      ihave #HrtA2x := HrtA2
      iunfold bootMetaAtRT0Q at HrtA2x
      icases HrtA2x with ⟨-, #HrtA2x⟩
      ihave #HbmN' := HbmN
      iunfold bootMetaAt at HbmN'
      icases HbmN' with ⟨%HbqN, -⟩
      icases toks_take γB2.wb backend.wbInit (N + 7) (by omega) $$ Hwb2a with ⟨Hwb2a, HwbL2⟩
      icases toks_take γB2.wb _ 1 (by omega) $$ Hwb2a with ⟨-, Hwb1N⟩
      icases (backend.bOpen_one_pool γB2).1 $$ Ho2 with ⟨Hoh2, Hop2, Hos2⟩
      icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos2 with ⟨Hos2, HoM⟩
      icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd2 with ⟨HnRd2, HrdM⟩
      ihave Hslot2 : metaSlot (GF := GF) γB2 (bootP (storage.openLimit cfg)) b2 $$ [HrdM HoM]
      · iunfold metaSlot; iframe HrdM HoM
      wp_if_destruct
      · (try wp_auto)
        iunfold metaSlot at Hslot2
        icases Hslot2 with ⟨HrdM, HoM⟩
        ihave HnRd2 := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd2 HrdM]
        · iframe HnRd2 HrdM
        ihave Hos2 := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos2 HoM]
        · iframe Hos2 HoM
        ihave HoAB := (backend.bOpen_one_pool γB2).2 $$ [Hoh2 Hop2 Hos2]
        · iframe Hoh2 Hop2 Hos2
        obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
          bootKB_P γB2 b2 gxJ (storage.openLimit cfg) hlim0 hlim1
        iapply HΦ
        iright
        isplitr; · ipureintro; rfl
        iframe HWpost
        iright
        iexists p
        iframe Hpp
        iexists gBoot, _, γA2, cil, bootKB γB2 b2 gxJ (storage.openLimit cfg), Dj
        iframe «$r0» Hsn
        isplitr; · ipureintro; exact ⟨hbeE.1, hbeE.2, ⟨by rw [hγA2m]; exact hmJ, hπJrk.symm⟩, bootKB_P_eq γB2 b2 gxJ (storage.openLimit cfg)⟩
        isplitl [Hwb1N]; · iunfold backend.wbTok; iexact Hwb1N
        iright
        iframe HRJ Hren
        isplitr; · ipureintro; exact ⟨hlt, hγA2m⟩
        iexists γA, πJ, HkJ, is, i1
        iframe HExJ
        isplitr; · ipureintro; exact ⟨rfl, hHkJ⟩
        isplitl [HlwhJ]; · rw [hγA2m1]; iexact HlwhJ
        ihave HpathN := selGH_openOutMH_congrR rfl rfl rfl rfl rfl rfl rfl rfl (γ := γB2) (P := bootP (storage.openLimit cfg))
          (W := fun _ => mvcc.api.mvccW gxJ)
          (Pk := fun γB => batchLockInv (γA.withPh (futPhys πJ γB))
            (TMJ p.1 (futPhys πJ γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          (Pkh := fun γB => batchLockInv (γA.withPh (futPhys πJ γB))
            (TMJh p.1 (γA.withPh (futPhys πJ γB)) (futPhys πJ γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          (γ' := (bootKB γB2 b2 gxJ (storage.openLimit cfg)).γB)
          (P' := (bootKB γB2 b2 gxJ (storage.openLimit cfg)).P)
          (W' := fun _ => mvcc.api.mvccW (bootKB γB2 b2 gxJ (storage.openLimit cfg)).gx)
          (Pk' := fun γB' => batchLockInv γA2 (TMJ p.1 γA2.ph γB' (bootKB γB2 b2 gxJ (storage.openLimit cfg)).P (Ir γB') (Q γB')))
          (Pkh' := fun γB' => batchLockInv γA2 (TMJh p.1 γA2 γA2.ph γB' (bootKB γB2 b2 gxJ (storage.openLimit cfg)).P (Ir γB') (Q γB')))
          (Pr' := fun _ => Pr1 γA2) (Hk' := fun _ => HkJ γB2) $$ HpathN
        isplitl [Hst Happ Hown Hrt HwReg2 HpathN]
        · iunfold bootBackendRowsRXQSG
          iframe Happ Hown Hrt HpathN HisCIA2 HbtEnd2 Hseal2 Hseal0 HinvA2
          isplitr; · ipureintro; rfl
          isplitr; · iexists cfg.Logger'; iexact Hbh
          isplitl [Hst]
          · iexists _
            iframe Hst
            icases Hsup2 with ⟨%hk, #Hls⟩
            isplitr; · ipureintro; first | exact hk | simp
            iexact Hls
          isplitr
          · iintro Hsl
            iapply (applyMeta_of_at γA2 γB2 (bootP (storage.openLimit cfg)) b2 _ rfl rfl rfl hπJbP.symm)
            iapply applyMetaAt_of_boot
            isplitl [Hsl]; · iExactEq Hsl; rfl
            iexact HbmN
          isplitr; · first | iexact HbmN | (iExactEq HbmN; rfl)
          isplitr
          · iunfold bootMetaAtRT0Q
            isplitr
            · ipureintro; first | exact HbqN | rfl
            first | iexact HrtA2x | (imodintro; first | iexact HrtA2x | (iExactEq HrtA2x; rfl))
          isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hπJbP, hγrd⟩
          isplitr; · iexact HmSA2
          isplitr
          · ipureintro
            exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩
          iframe HhkN HwReg2 HbfN
        · iunfold bootBackendNewInMSelTMGH
          isplitr [HnCk2]
          rotate_left
          · rw [bootKB_P_eq]; iExactEq HnCk2; rfl
          iunfold backend.newPostKMGInH
          rw [bootKB_P_eq]
          iframe HnBS2 HnSC2 HnV2 HnH2 HnRB2 HnRd2 HnDl2 HnFk2 HnSr2 HnTok2 HnOk2
          iunfold bootLeft; iframe HwbL2 HoAB
      · ihave #HmSz := backend.metricsInv_of_isBackendG (GJ p.1 Dj γA πJ γB2) γB2 (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gxJ)
          (batchLockInv γA2 (TMJ p.1 (futPhys πJ γB2) γB2 (bootP (storage.openLimit cfg)) (Ir γB2) (Q γB2))) b2
          (Pr1 γA2) $$ HnB2
        wp_apply (hSize b2) $$ [$Hbpkg $HmSz] as %s1 -
        wp_apply (hSIU (GJ p.1 Dj γA πJ γB2) γB2 (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gxJ)
          (batchLockInv γA2 (TMJ p.1 (futPhys πJ γB2) γB2 (bootP (storage.openLimit cfg)) (Ir γB2) (Q γB2)))
          (Pr1 γA2) b2) $$ [$Hbpkg $HnB2] as %s2 -
        (try wp_auto)
        wp_apply hI64 as %f1 -
        wp_apply hHB as %str1 -
        wp_apply hStr as %f2 -
        wp_apply hI64 as %f3 -
        wp_apply hHB as %str2 -
        wp_apply hStr as %f4 -
        wp_apply wp_slice_literal
        isplitr; · ipureintro; rfl
        iintro %fsl2 -
        wp_auto
        wp_apply hInfo
        · iexact Hzlg
        (try wp_auto)
        ihave #HmV := bootMetaAt_gateQ γA2 (1 : Qp).half.half γB2 (bootP (storage.openLimit cfg)) b2 _
          ⟨πJ.m0.1, γA2.m0.1, W64 0, false⟩ ⟨rfl, Or.inr rfl⟩ (Lk := Lk) $$ HinvA2 []
        · iunfold bootMetaAt
          isplitr; · ipureintro; rfl
          iunfold bootMetaAt at HbmN
          icases HbmN with ⟨-, #HbmN⟩
          iexact HbmN
        iunfold isMetaBackend at HmV
        icases HmV with ⟨%bi, %Hbi, #HRTx⟩
        cases Hbi
        wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
        try isimp only [↓reduceIte] at Hst
        wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta γA2.m0)
            iprop(metaSlot (GF := GF) γB2 (bootP (storage.openLimit cfg)) b2 ∗
              applyThreadQ γA2 (1 : Qp).half.half ⟨πJ.m0.1, γA2.m0.1, W64 0, false⟩))
          $$ [$Hschpkg $Hzlg $Hrtx $Hslot2 $Hst] as %ev ⟨⟨Hslot2, Hst⟩, Hev⟩
        · iapply pureMeta_viewOpen
        (try wp_auto)
        cases ev with
        | ok ei =>
          (try wp_auto)
          wp_apply hZE as %fe -
          wp_apply wp_slice_literal
          isplitr; · ipureintro; rfl
          iintro %fsl3 -
          wp_auto
          wp_apply hErr
          · iexact Hzlg
          (try wp_auto)
          iunfold metaSlot at Hslot2
          icases Hslot2 with ⟨-, HoM⟩
          ihave Hos2 := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos2 HoM]
          · iframe Hos2 HoM
          ihave Hop1 := (backend.bOpen_one_pool γB2).2 $$ [Hoh2 Hop2 Hos2]
          · iframe Hoh2 Hop2 Hos2
          ihave #Hcr2 := backend.commitReq_trueG (GF := GF) (GJ p.1 Dj γA πJ γB2) γB2 (bootP (storage.openLimit cfg))
            (batchLockInv γA2 (TMJ p.1 (futPhys πJ γB2) γB2 (bootP (storage.openLimit cfg)) (Ir γB2) (Q γB2)))
            (batchLockInv γA2 (TMJh p.1 γA2 (futPhys πJ γB2) γB2 (bootP (storage.openLimit cfg)) (Ir γB2) (Q γB2)))
            iprop(True) b2 (Pr := Pr1 γA2) (Hk := HkJ γB2)
          wp_apply (hClose (GJ p.1 Dj γA πJ γB2) γB2 (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gxJ)
            (batchLockInv γA2 (TMJ p.1 (futPhys πJ γB2) γB2 (bootP (storage.openLimit cfg)) (Ir γB2) (Q γB2)))
            (batchLockInv γA2 (TMJh p.1 γA2 (futPhys πJ γB2) γB2 (bootP (storage.openLimit cfg)) (Ir γB2) (Q γB2)))
            iprop(True) (Pr1 γA2) (HkJ γB2) b2 iprop(True) iprop(True) ((bmJ p.1 Dj γA πJ is).at i1).tagOf) $$ [Hop1] as %ec2 -
          · iframe HnBS2 HnSC2 Hop1 Hcr2
          (try wp_auto)
          iapply HΦ
          ileft
          iapply errOrNil_ne Er _ (by simp) $$ Hev
        | nil =>
          (try wp_auto)
          iunfold metaSlot at Hslot2
          icases Hslot2 with ⟨HrdM, HoM⟩
          ihave HnRd2 := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd2 HrdM]
          · iframe HnRd2 HrdM
          ihave Hos2 := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos2 HoM]
          · iframe Hos2 HoM
          ihave HoAB := (backend.bOpen_one_pool γB2).2 $$ [Hoh2 Hop2 Hos2]
          · iframe Hoh2 Hop2 Hos2
          obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
            bootKB_P γB2 b2 gxJ (storage.openLimit cfg) hlim0 hlim1
          iapply HΦ
          iright
          isplitr; · ipureintro; rfl
          iframe HWpost
          iright
          iexists p
          iframe Hpp
          iexists gBoot, _, γA2, cil, bootKB γB2 b2 gxJ (storage.openLimit cfg), Dj
          iframe «$r0» Hsn
          isplitr; · ipureintro; exact ⟨hbeE.1, hbeE.2, ⟨by rw [hγA2m]; exact hmJ, hπJrk.symm⟩, bootKB_P_eq γB2 b2 gxJ (storage.openLimit cfg)⟩
          isplitl [Hwb1N]; · iunfold backend.wbTok; iexact Hwb1N
          iright
          iframe HRJ Hren
          isplitr; · ipureintro; exact ⟨hlt, hγA2m⟩
          iexists γA, πJ, HkJ, is, i1
          iframe HExJ
          isplitr; · ipureintro; exact ⟨rfl, hHkJ⟩
          isplitl [HlwhJ]; · rw [hγA2m1]; iexact HlwhJ
          ihave HpathN := selGH_openOutMH_congrR rfl rfl rfl rfl rfl rfl rfl rfl (γ := γB2) (P := bootP (storage.openLimit cfg))
            (W := fun _ => mvcc.api.mvccW gxJ)
            (Pk := fun γB => batchLockInv (γA.withPh (futPhys πJ γB))
              (TMJ p.1 (futPhys πJ γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
            (Pkh := fun γB => batchLockInv (γA.withPh (futPhys πJ γB))
              (TMJh p.1 (γA.withPh (futPhys πJ γB)) (futPhys πJ γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
            (γ' := (bootKB γB2 b2 gxJ (storage.openLimit cfg)).γB)
            (P' := (bootKB γB2 b2 gxJ (storage.openLimit cfg)).P)
            (W' := fun _ => mvcc.api.mvccW (bootKB γB2 b2 gxJ (storage.openLimit cfg)).gx)
            (Pk' := fun γB' => batchLockInv γA2 (TMJ p.1 γA2.ph γB' (bootKB γB2 b2 gxJ (storage.openLimit cfg)).P (Ir γB') (Q γB')))
            (Pkh' := fun γB' => batchLockInv γA2 (TMJh p.1 γA2 γA2.ph γB' (bootKB γB2 b2 gxJ (storage.openLimit cfg)).P (Ir γB') (Q γB')))
            (Pr' := fun _ => Pr1 γA2) (Hk' := fun _ => HkJ γB2) $$ HpathN
          isplitl [Hst Happ Hown Hrt HwReg2 HpathN]
          · iunfold bootBackendRowsRXQSG
            iframe Happ Hown Hrt HpathN HisCIA2 HbtEnd2 Hseal2 Hseal0 HinvA2
            isplitr; · ipureintro; rfl
            isplitr; · iexists cfg.Logger'; iexact Hbh
            isplitl [Hst]
            · iexists _
              iframe Hst
              icases Hsup2 with ⟨%hk, #Hls⟩
              isplitr; · ipureintro; first | exact hk | simp
              try isimp only [↓reduceIte] at Hls
              iexact Hls
            isplitr
            · iintro Hsl
              iapply (applyMeta_of_at γA2 γB2 (bootP (storage.openLimit cfg)) b2 _ rfl rfl rfl hπJbP.symm)
              iapply applyMetaAt_of_boot
              isplitl [Hsl]; · iExactEq Hsl; rfl
              iexact HbmN
            isplitr; · first | iexact HbmN | (iExactEq HbmN; rfl)
            isplitr
            · iunfold bootMetaAtRT0Q
              isplitr
              · ipureintro; first | exact HbqN | rfl
              first | iexact HrtA2x | (imodintro; first | iexact HrtA2x | (iExactEq HrtA2x; rfl))
            isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hπJbP, hγrd⟩
            isplitr; · iexact HmSA2
            isplitr
            · ipureintro
              exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩
            iframe HhkN HwReg2 HbfN
          · iunfold bootBackendNewInMSelTMGH
            isplitr [HnCk2]
            rotate_left
            · rw [bootKB_P_eq]; iExactEq HnCk2; rfl
            iunfold backend.newPostKMGInH
            rw [bootKB_P_eq]
            iframe HnBS2 HnSC2 HnV2 HnH2 HnRB2 HnRd2 HnDl2 HnFk2 HnSr2 HnTok2 HnOk2
            iunfold bootLeft; iframe HwbL2 HoAB

/-- Proof of `bootstrapBackend.specVseSelTMGH`. -/
theorem bootstrapBackend.wp_proofVseSelTMGH (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E_swap : CoPset) (hE_swap : (↑applyN : CoPset) ⊆ E_swap)
    (WPre WPost PostEmpty : IProp GF) (PostPair : w64 × w64 → IProp GF) (Tk : w64 → IProp GF)
    (XE : Bool → IProp GF) (rd : Bool)
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.specG (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.specInGHWith (GF := GF) (hG := hG))
    (hSBNC : consistentIndex.SetBackend.specNC (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.specG (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.specG (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF))
    (hMS : bootstrapBackend.metaSnap.lawAtG_TM (GF := GF) rd)
    (hRT0Q : bootstrapBackend.metaRT0Q.lawG (GF := GF))
    (hRS : recoverSnapshot.specVseSelTMGH (GF := GF) (hG := hG) cfg E_swap (fun b => iprop(WPre ∗ XE b)) WPost PostEmpty
      PostPair Tk)
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.specG (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.specG (GF := GF) (hG := hG))
    (hSBD : syncBackendDir.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specVseSelTMGH (GF := GF) (hG := hG) cfg E_swap WPre WPost PostEmpty PostPair Tk XE rd :=
  bootstrapBackend.wp_proofVseSelTMGHErr errNe cfg E_swap hE_swap WPre WPost PostEmpty PostPair Tk XE rd hBP hNCI hNBH hOB hSBNC hBT hCMB hCIg hInfo hU64 hWA hMS hRT0Q (recoverSnapshot.specVseSelTMGHErr_errNe hRS) hSize hSIU hHB hI64 hStr (schema.Validate.specErr_errNe hVal) hErr hZE hClose hSBD

end proofsGH

end EtcdGrove
end Perennial
