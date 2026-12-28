/- Lean-first (no Rocq counterpart).

**σ-free `recoverSnapshot` and `bootstrapBackend(cfg, true)` over an abstract WAL VSE contract** (I-W, I-B, I-S;
2026-12-13; serves both W06's `dataR.bootstrapBackend.spec` via `walR.ValidSnapshotEntries.spec` /
`X04.restart_wal_vse` and `bh`'s `walU.backendHard.spec` via `WalU.walHardU_vse`):

* `wal.ValidSnapshotEntries.specVse`: σ-free abstract `ValidSnapshotEntries` triple parameterized by
  `(WPre, WPost, PostEmpty, PostPair, Tk)` — no `WalA`, `StorContents`, `WalHist`, `walAreaHeld`, or `nt`.
* `recoverSnapshot.specVse` and `recoverSnapshot.wp_proofVse`: proves `recoverSnapshot` over
  `wal.ValidSnapshotEntries.specVse` and `storage.RecoverSnapshotBackend.specPr` at caller `(Pr0, Pr1, Hk1)` with a
  single uniform recovery wand (for any newest pair `p` with `uint.Z γA.m0.1 < uint.Z p.1` and `Tk p.1`), supporting
  both `beExist = true` and `beExist = false`, and both `snaps = []` (`PostEmpty`) and `snaps ≠ []` (`PostPair p`).
* `bootstrapBackend.specVse` and `bootstrapBackend.wp_proofVse`: proves `bootstrapBackend(cfg, true)` over
  `recoverSnapshot.specVse`, keeping both facts of `fileutil.Exist` (`b = false → D = ∅` and `b = true → xb`, as
  `DataBornSync.bornExistHalf`), at caller `(Pr0, HkOk0, bootOpenLawR)` and a single uniform recovery wand at
  `bootOpenLawRF`.

Proof tier: proves `recoverSnapshot.wp_proofVse` and `bootstrapBackend.wp_proofVse` over their callees' specs. -/
module

public import Spec.errors.ErrOf
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.recoverSnapshot
public import Proof.go_etcd_io.etcd.server.v3.storage.RecoverSnapshotBackendPlain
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
public import Spec.go_etcd_io.etcd.server.v3.storage.OpenBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenBackendPlain
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__BatchTx
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafePut
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeRange
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.CreateMetaBucket
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__ID
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__Name
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__IsSafeRangeBucket
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__BackendPath
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Size
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__SizeInUse
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootMetaView
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Close
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.Validate
public import Spec.github_com.dustin.go_humanize.Bytes
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Error
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.syncBackendDir
public import Proof.os.SharedExt
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendLemmas
public import GooseLang.Ext.Fs.NoErrSpecsOpenDir

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section vseSpec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

/-- (I-B, W06) `recSnapNewMPr` preserving idle tracked-bucket ownership (`newPostKMIn`). -/
def recSnapNewMPrIn (γ' : ApplyNames) (γB : BNames) (Pn : BParams) (W Pk : BNames → IProp GF) (b : Loc)
    (D : Data) (tg : Option Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(newPostKMIn γB Pn W Pk (fun γB => iprop(bOpen γB 1 ∗ ownToks γB.wb wbInit)) b D tg Pr Hk ∗
    bootMetaAt γ' γB Pn b (rsbBe b) ∗
    dghostVar γ'.ph.ck (DFrac.own (1 : Qp).half) (claimOfP Pn D))

/-- (I-B, W06) `bootBackendNewM` preserving idle tracked-bucket ownership (`newPostKMIn`). -/
def bootBackendNewInM (cl : Cluster) (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data)
    (tg : Option Fs.Ino) (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(backend.newPostKMIn d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
    (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) (bootLeft N) d.be D tg (fun _ => Pr) (fun _ => Hk) ∗
    dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (claimOfP d.P D))

/-- (I-W, I-S) **σ-free abstract `wal.ValidSnapshotEntries` contract**: takes `WPre beExist`, the caller's pre at the
**actual** `fileutil.Exist` result `beExist` (W06 C1.1, codex-1 #92 7678098866: the caller passes the evidence of
that result, so a producer never answers `false` on a store whose backend exists), plus `bootMetaAt` when
`beExist = true`; returns `WPost` and either an error, empty `snaps` with `PostEmpty`, or non-empty `snaps` with
newest pair `s`, `PostPair s`, and `Tk s.1 ∨ ⌜uint.Z s.1 ≤ uint.Z γA.m0.1⌝`. -/
abbrev wal.ValidSnapshotEntries.specVse (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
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

/-- `wal.ValidSnapshotEntries.specVse` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`): at `errNe` it is that text, and `err = nil` said of the other outcome (p2-su-err). -/
abbrev wal.ValidSnapshotEntries.specVseErr (Er : GoInterface → IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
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

/-- From `errNe`, `specVse` (p2-su-err). -/
theorem wal.ValidSnapshotEntries.specVse_of_err {cfg : go_etcd_io.etcd.server.v3.config.ServerConfig}
    {WPre : Bool → IProp GF} {WPost PostEmpty : IProp GF} {PostPair : w64 × w64 → IProp GF} {Tk : w64 → IProp GF}
    (h : wal.ValidSnapshotEntries.specVseErr errNe (GF := GF) (hG := hG) cfg WPre WPost PostEmpty PostPair Tk) :
    wal.ValidSnapshotEntries.specVse (GF := GF) (hG := hG) cfg WPre WPost PostEmpty PostPair Tk := by
  intro b γA γB P bl be hb
  iintro %Φ Hpre HΦ
  wp_apply (h b γA γB P bl be hb) $$ Hpre as %sl %err ⟨H1, Hr⟩
  iapply HΦ
  iframe H1
  icases Hr with (H | ⟨-, H⟩)
  · ileft; iexact H
  · iright; iexact H

/-- (I-W, I-B, I-S) **σ-free `recoverSnapshot` contract over `wal.ValidSnapshotEntries.specVse`**: single uniform
recovery wand for any newest pair `p` with `uint.Z γA.m0.1 < uint.Z p.1` and `Tk p.1`, at caller `(Pr0, Pr1, Hk1)`
and arbitrary `RecOk`, supporting both `beExist = true` and `beExist = false`; the scan's pre `WPre beExist` at the
`beExist` it is called with (W06 C1.1). -/
abbrev recoverSnapshot.specVse (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WPre : Bool → IProp GF) (WPost PostEmpty : IProp GF) (PostPair : w64 × w64 → IProp GF)
    (Tk : w64 → IProp GF) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] [go.BasicIntoValInj]
    (bo hk cil : Loc) (beExist : Bool)
    (CP : w64 → w64 → w64 → IProp GF) (γA : ApplyNames) (s : ApplyState) (rt : w64)
    (γo : BNames) (Po : BParams)
    (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (cl : Cluster) (Pn : BParams) (Rh : IProp GF) (Lk : TLink GF)
    (c2 : Qp) (s2 : Option Qp)
    (Tie : w64 → Data → Prop)
    (Pr0 : GMap GoString BktData → IProp GF)
    (RecOk : w64 × w64 → Data → ApplyPhys → (BNames → IProp GF) → IProp GF → IProp GF →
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
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      WPre beExist ∗
      isCI cil γA.ci CP ∗ inv applyN (consInv γA TRow.triv Lk) ∗ applyThread γA s ∗ ciOwner cil (rsbBe bo) ∗
      ciRaftTerm γA.ci rt ∗ bootTok γA ∗ □ (Pk0 -∗ ∃ x : w64, ghostVar γA.mt (1 : Qp).half x) ∗
      (⌜γA.m0.1 = W64 0⌝ ∨ □ CP γA.m0.1 γA.m0.2 rt) ∗
      (if beExist then iprop(metaSlot γo Po bo ∗ bootMetaAt γA γo Po bo (rsbBe bo)) else iprop(True)) ∗ Rh ∗
      (∀ (p : w64 × w64) (md : SnapshotMetadataM),
        ⌜md.Index' = p.1 ∧ uint.Z γA.m0.1 < uint.Z p.1⌝ -∗
        Tk p.1 -∗ PostPair p -∗ Rh -∗ £ 1 -∗
        |NC={⊤}=> ∃ (π1 : ApplyPhys) (D1 : Data) (W1 : BNames → IProp GF) (γd1 : VDB)
          (R1 K1 : IProp GF) (c1R : Qp) (s1R : Option Qp) (FR : Fs.Ino → IProp GF)
          (bm1 : Fs.Ino → BModeF HasLC.hasLC GF)
          (Qc1 Qo1 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
          (Qr1 : Fs.Ino → IProp GF)
          (Ir1 : BNames → IProp GF) (Qm1 : BNames → w64 → IProp GF)
          (Pr1 : BNames → GMap GoString BktData → IProp GF) (Hk1 : BNames → Data → IProp GF),
          ⌜π1.m0.1 = p.1 ∧ fracRest c1R s1R ∧ storage.snapOpensOk ∧
            RecOk p D1 π1 W1 R1 K1 bm1 Qc1 Qo1 Qr1 Ir1 Qm1 Pr1 Hk1⌝ ∗
          PostPair p ∗
          ((if beExist then metaSlot γo Po bo else iprop(True)) -∗
            recSnapPreMPr cfg bo hk md γo P0 W0 Pk0 X Y t cl γA π1 Pn D1 W1 γd1 R1 CP rt K1 c1R s1R FR c2 s2
              bm1 Qc1 Qo1 Qr1 Ir1 Qm1 (Tie md.Index') Pr0 Pr1 Hk1)) ∗
      □ (∀ (j : w64) (D0 : Data), ⌜uint.Z γA.m0.1 < uint.Z j⌝ -∗
          bStopView γo P0 W0 Pk0 D0 ∗ applyThread γA s ={⊤}=∗
          bStopView γo P0 W0 Pk0 D0 ∗ applyThread γA s ∗ ⌜Tie j D0⌝) }}
    (App (App (App (App (App (Val (@! recoverSnapshot)) (Val #cfg)) (Val #(rsbBe bo))) (Val #beExist))
      (Val #hk)) (Val #(ciIface cil)))
  {{ (sn : Loc) (be err : GoInterface), RET (PairV (PairV #sn #be) #err);
      bootTok γA ∗ WPost ∗
      ((⌜err ≠ GoInterface.nil ∧ sn = null ∧ be = rsbBe bo⌝ ∗
          applyThread γA s ∗ ciOwner cil (rsbBe bo) ∗ ciRaftTerm γA.ci rt ∗
          (if beExist then metaSlot γo Po bo else iprop(True)) ∗ Rh) ∨
       (⌜err = GoInterface.nil ∧ sn = null ∧ be = rsbBe bo⌝ ∗ PostEmpty ∗
          applyThread γA s ∗ ciOwner cil (rsbBe bo) ∗ ciRaftTerm γA.ci rt ∗
          (if beExist then metaSlot γo Po bo else iprop(True)) ∗ Rh) ∨
       (⌜err = GoInterface.nil⌝ ∗
          ∃ p : w64 × w64, PostPair p ∗
          (∃ co : Option CSC, ownSnapCC sn (DFrac.own 1) ⟨none, some ⟨co, some p.1, some p.2, []⟩, []⟩) ∗
          ((⌜uint.Z p.1 ≤ uint.Z γA.m0.1 ∧ be = rsbBe bo⌝ ∗
              applyThread γA { s with k := γA.m0.1 } ∗ ciOwner cil (rsbBe bo) ∗ ciRaftTerm γA.ci rt ∗
              (if beExist then metaSlot γo Po bo else iprop(True)) ∗ Rh) ∨
           (⌜uint.Z γA.m0.1 < uint.Z p.1⌝ ∗
              ∃ (π1 : ApplyPhys) (D1 : Data) (W1 : BNames → IProp GF) (γd1 : VDB)
                (R1 K1 : IProp GF)
                (bm1 : Fs.Ino → BModeF HasLC.hasLC GF)
                (Qc1 Qo1 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
                (Qr1 : Fs.Ino → IProp GF)
                (Ir1 : BNames → IProp GF) (Qm1 : BNames → w64 → IProp GF)
                (Pr1 : BNames → GMap GoString BktData → IProp GF) (Hk1 : BNames → Data → IProp GF),
                ⌜π1.m0.1 = p.1 ∧ RecOk p D1 π1 W1 R1 K1 bm1 Qc1 Qo1 Qr1 Ir1 Qm1 Pr1 Hk1⌝ ∗ Y ∗ K1 ∗
              (∃ D0 : Data, bStopView γo P0 W0 iprop(True) D0 ∗ bClosedM γo t D0) ∗
              ∃ (is : Fs.Ino) (b : Loc) (γB : BNames) (i0 : Fs.Ino), ⌜be = rsbBe b⌝ ∗
                applyThread (γA.withPh (futPhys π1 γB))
                  ⟨if beExist then π1.m0.1 else W64 0, π1.m0.1, W64 0, false⟩ ∗
                applyRegd (γA.withPh (futPhys π1 γB)) ∗ ciOwner cil (rsbBe b) ∗ ciRaftTerm γA.ci rt ∗
                recSnapNewMPrIn (γA.withPh (futPhys π1 γB)) γB Pn W1
                  (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                    (metaTMR cl (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
                  b D1 ((bm1 is).at i0).tagOf Pr1 Hk1 ∗
                hooksAt b (interface.mkOk (go.GoType.PointerType
                  go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
                openOutM (config.backendPathOf cfg.DataDir') γB Pn W1
                  (fun γB => batchLockInv (γA.withPh (futPhys π1 γB))
                    (metaTMR cl (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
                  cfg.UnsafeNoFsync' Qo1 i0 (bm1 is) Pr1 Hk1 ∗ R1 ∗
                bFile γB (config.backendPathOf cfg.DataDir') ∗
                renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') p.1)
                  (config.backendPathOf cfg.DataDir'))))) }}

/-- (I-W, I-B, I-S) **σ-free `bootstrapBackend(cfg, true)` contract over `recoverSnapshot.specVse`**: keeps both
`fileutil.Exist` facts (`b = false → D = ∅` and `b = true → xb`), takes caller `(Pr0, HkOk0, bootOpenLawR)` for the
first open and a single uniform recovery wand (producing `Dj`, `bootOpenLawRF`, `bkRecPartsQ`, and `Pr1 / HkOk1`),
and returns either an error, empty-snaps (`PostEmpty`), or a snapshot at `p` (`PostPair p`) with the skip or recovery
backend rows. (W06 C1.1, codex-1 #92 7678098866) The `fileutil.Exist` triple also returns the data owner's evidence
`XE b` of its actual result `b` (from `Fx`), and the scan's pre is `WPre ∗ XE b` at that `b`; `XE := fun _ => True`
is the contract without evidence. -/
abbrev bootstrapBackend.specVse (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WPre WPost PostEmpty : IProp GF) (PostPair : w64 × w64 → IProp GF) (Tk : w64 → IProp GF)
    (XE : Bool → IProp GF)
    -- (I-R; D67 lead 13) the boot's meta-read mode, as `specFirstExist rd`
    (rd : Bool := false) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (N : Nat) (cl : Cluster) (D : backend.Data) (m0 : MetaCI) (Rk : IProp GF)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF)
    (Pr0 : ApplyNames → GMap GoString backend.BktData → IProp GF)
    (HkOk0 : (backend.BNames → backend.Data → IProp GF) → Prop)
    (Fx : IProp GF) (md0 : BModeF HasLC.hasLC GF)
    (Qu0 Qc0 QcS Qs : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Kp : IProp GF) (xb : Prop)
    (c2 : Qp) (s2 : Option Qp)
    (bmJ : w64 → Data → Fs.Ino → BModeF HasLC.hasLC GF)
    (QuJ QcJ : w64 → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (QrJ : w64 → Data → Fs.Ino → IProp GF)
    (Pr1 : ApplyNames → GMap GoString backend.BktData → IProp GF)
    (HkOk1 : (backend.BNames → backend.Data → IProp GF) → Prop)
    (RecPost : w64 → Data → IProp GF),
  cfg.DataDir'.length < 2 ^ 60 →
  cfg.DedicatedWALDir' ≠ [] →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  fracRest c2 s2 →
  bootQMono Q →
  ({{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
    {{ (b : Bool), RET #b; Fx ∗ ⌜(b = false → D = ∅) ∧ (b = true → xb)⌝ ∗ XE b }}) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos cl ∗
      ⌜metaIs D m0 ∧ mvcc.svKeyOk D⌝ ∗
      WPre ∗ Fx ∗
      (Fx -∗ £ 1 -∗ ∀ (P : BParams) (W Pk : BNames → IProp GF),
        newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qu0 Qc0
          P W Pk md0) ∗
      bootOpenLawR cl (bootP (storage.openLimit cfg)) md0 D Lk Ir Q Pr0 HkOk0 ∗
      bootSyncLaw md0 Qc0 QcS ∗
      □ (∀ y, Qc0 y -∗ |NC={⊤}=> Qs y) ∗ □ (∀ y, QcS y -∗ |NC={⊤}=> Qs y) ∗ Kp ∗
      (⌜m0.1 = W64 0⌝ ∨ □ srvCIPair cl m0.1 m0.2) ∗ Rk ∗
      (∀ (p : w64 × w64) (i0 : Fs.Ino) (γo : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF)
          (γA0 : ApplyNames) (π0 : ApplyPhys) (Hk0 : BNames → Data → IProp GF),
        ⌜uint.Z m0.1 < uint.Z p.1 ∧ HkOk0 Hk0⌝ -∗ Tk p.1 -∗ PostPair p -∗ Rk -∗ Kp -∗
        openOutM (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 cfg.UnsafeNoFsync' Qs i0 md0
          (fun γB => Pr0 (γA0.withPh (futPhys π0 γB))) Hk0 -∗ £ 1 -∗
        |NC={⊤}=> ∃ (Dj : backend.Data) (c1R : Qp) (s1R : Option Qp) (js : Fs.Ino) (FR : Fs.Ino → IProp GF),
          ⌜fracRest c1R s1R ∧ storage.snapOpensOk⌝ ∗
          PostPair p ∗
          snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') p.1) c1R js FR (RecPost p.1 Dj) ∗
          ⌜metaIs Dj (p.1, metaTermOf Dj) ∧ mvcc.svKeyOk Dj⌝ ∗ (⌜p.1 = W64 0⌝ ∨ □ srvCIPair cl p.1 (metaTermOf Dj)) ∗
          bootOpenLawRF cl (bootP (storage.openLimit cfg)) (bmJ p.1 Dj) Dj Lk Ir Q Pr1 HkOk1 ∗
          (∀ γB : backend.BNames, Ir γB) ∗ (∀ γB : backend.BNames, Q γB p.1) ∗
          (∀ (P : BParams) (W Pk : BNames → IProp GF),
            bkRecPartsQ cfg p.1 Dj γo (md0.at i0).tagOf s1R js FR c2 s2 (bmJ p.1 Dj) (QuJ p.1) (QcJ p.1) (QrJ p.1 Dj)
              P W Pk)) ∗
      Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗ (∀ γB : backend.BNames, Q γB m0.1) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      ⌜err ≠ GoInterface.nil⌝ ∨
      (⌜err = GoInterface.nil⌝ ∗ WPost ∗
        ((PostEmpty ∗ Rk ∗ Kp ∗
          ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (i0 : Fs.Ino)
            (Hk : backend.BNames → backend.Data → IProp GF),
            bkl ↦ bk ∗ ⌜bk.snapshot' = null ∧ (bk.beExist' = false → D = ∅) ∧ (bk.beExist' = true → xb) ∧
              bootBackendDataR γA D ∧ γA.m0 = m0⌝ ∗ ⌜HkOk0 Hk⌝ ∗
            backend.wbTok d.γB ∗
            bootBackendRowsRX cfg bk γA cil d cl
              (openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
                (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync'
                (cond bk.beExist' Qc0 QcS) i0 md0 (fun _ => Pr0 γA) (fun _ => Hk d.γB))
              (Lk := Lk) (rd := rd) ∗
            bootBackendNewInM cl N γA d D (md0.at i0).tagOf (Ir := Ir) (Q := Q) (Pr := Pr0 γA) (Hk := Hk d.γB)) ∨
         (∃ p : w64 × w64, PostPair p ∗
          ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data),
            bkl ↦ bk ∗ ⌜(bk.beExist' = false → D = ∅) ∧ (bk.beExist' = true → xb) ∧ bootBackendDataR γA Dn⌝ ∗
            (∃ co : Option CSC, ownSnapCC bk.snapshot' (DFrac.own 1)
              ⟨none, some ⟨co, some p.1, some p.2, []⟩, []⟩) ∗
            backend.wbTok d.γB ∗
            ((⌜uint.Z p.1 ≤ uint.Z m0.1 ∧ Dn = D ∧ γA.m0 = m0⌝ ∗ Rk ∗ Kp ∗
                ∃ (i0 : Fs.Ino) (Hk : backend.BNames → backend.Data → IProp GF), ⌜HkOk0 Hk⌝ ∗
                bootBackendRowsRX cfg bk γA cil d cl
                  (openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
                    (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync'
                    (cond bk.beExist' Qc0 QcS) i0 md0 (fun _ => Pr0 γA) (fun _ => Hk d.γB))
                  (Lk := Lk) (rd := rd) ∗
                bootBackendNewInM cl N γA d Dn (md0.at i0).tagOf (Ir := Ir) (Q := Q) (Pr := Pr0 γA) (Hk := Hk d.γB)) ∨
             (⌜uint.Z m0.1 < uint.Z p.1 ∧ γA.m0 = (p.1, metaTermOf Dn)⌝ ∗ RecPost p.1 Dn ∗
                renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') p.1)
                  (config.backendPathOf cfg.DataDir') ∗
                ∃ (Hk : backend.BNames → backend.Data → IProp GF) (is i1 : Fs.Ino), ⌜HkOk1 Hk⌝ ∗
                  bootBackendRowsRX cfg bk γA cil d cl
                    (openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
                      (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync'
                      (QcJ p.1) i1 (bmJ p.1 Dn is) (fun _ => Pr1 γA) (fun _ => Hk d.γB))
                    (Lk := Lk) (rd := rd) ∗
                  bootBackendNewInM cl N γA d Dn ((bmJ p.1 Dn is).at i1).tagOf (Ir := Ir) (Q := Q)
                    (Pr := Pr1 γA) (Hk := Hk d.γB)))))) }}

end vseSpec

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

private instance vse_walSnapsAt_persistent (ps : List Loc) (snaps : List (w64 × w64)) :
    Persistent (walSnapsAt (GF := GF) ps snaps) := by unfold walSnapsAt; infer_instance

private theorem openOutM_stop {path : GoString} {γ : BNames} {P : BParams} {W Pk : BNames → IProp GF} {nf : Bool}
    {Qc Qs : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr : BNames → GMap GoString BktData → IProp GF} {Hk : BNames → Data → IProp GF} :
    ⊢ □ (∀ y, Qc y -∗ |NC={⊤}=> Qs y) -∗ storage.openOutM path γ P W Pk nf Qc i0 md Pr Hk -∗
      |NC={⊤}=> storage.openOutM path γ P W Pk nf Qs i0 md Pr Hk := by
  cases md with
  | plain =>
    simp only [storage.openOutM]
    iintro - H Hnc
    imodintro
    iframe
  | crash KB IC Out gic gout γt gq h1 h2 =>
    simp only [storage.openOutM]
    iintro #Hs ⟨Hi, ⟨%oc, HQ⟩, Hf⟩ Hnc
    imod Hs $$ %(oc, i0) HQ Hnc with ⟨Hnc, HQ⟩
    imodintro
    iframe Hnc Hi Hf
    iexists oc
    iexact HQ

private theorem openOutM_congrR {path : GoString} {γ γ' : BNames} {P P' : BParams} {W W' Pk Pk' : BNames → IProp GF}
    {nf : Bool} {Qo Qo' : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr Pr' : BNames → GMap GoString BktData → IProp GF} {Hk Hk' : BNames → Data → IProp GF}
    (hγ : γ = γ') (hP : P = P') (hW : W γ = W' γ') (hPk : Pk γ = Pk' γ')
    (hQo : Qo = Qo') (hPr : Pr γ = Pr' γ') (hHk : Hk γ = Hk' γ') :
    ⊢ storage.openOutM path γ P W Pk nf Qo i0 md Pr Hk -∗ storage.openOutM path γ' P' W' Pk' nf Qo' i0 md Pr' Hk' := by
  subst hγ hP hQo
  cases md with
  | plain =>
    simp only [storage.openOutM]
    iintro H
    iexact H
  | crash KB IC Out gic gout γt gq h1 h2 =>
    simp only [storage.openOutM]
    rw [hW, hPk, hPr, hHk]
    iintro H
    iexact H

private theorem openOutM_pin {path : GoString} {γ : BNames} {P : BParams} {W Pk : BNames → IProp GF} {nf : Bool}
    {Q : IProp GF} {i i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr : BNames → GMap GoString BktData → IProp GF} {Hk : BNames → Data → IProp GF} :
    ⊢ storage.openOutM path γ P W Pk nf (fun x => iprop(⌜x.2 = i0⌝ ∗ Q)) i md Pr Hk -∗
      ⌜(md.at i).tagOf = (md.at i0).tagOf⌝ ∗ storage.openOutM path γ P W Pk nf (fun _ => Q) i0 md Pr Hk := by
  cases md with
  | plain =>
    simp only [storage.openOutM, BModeF.at, BMode.tagOf]
    iintro H
    iframe H
  | crash KB IC Out gic gout γt gq h1 h2 =>
    simp only [storage.openOutM]
    iintro ⟨Hi, ⟨%oc, %h, HQ⟩, Hf⟩
    subst h
    isplitr
    · ipureintro; rfl
    iframe Hi Hf
    iexists oc
    iexact HQ

open Fs in
private theorem wp_syncBackendDir_out (hSBD : syncBackendDir.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : cfg.DataDir'.length < 2 ^ 60)
    {γ : BNames} {P : BParams} {W Pk : BNames → IProp GF} {nf : Bool}
    {Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr : BNames → GMap GoString BktData → IProp GF} {Hk : BNames → Data → IProp GF} :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        storage.openOutM (config.backendPathOf cfg.DataDir') γ P W Pk nf Qo i0 md Pr Hk }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.syncBackendDir)) (Val #cfg))
    {{ RET #GoInterface.nil; storage.openOutM (config.backendPathOf cfg.DataDir') γ P W Pk nf Qo i0 md Pr Hk }} := by
  iintro %Φ ⟨#Hpkg, Hout⟩ HΦ
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · cases md with
    | plain =>
      isimp only [storage.openOutM, backend.bPath, onFs_none hfs] at Hout
      icases Hout with ⟨Hf, -⟩
      iexfalso; iexact Hf
    | crash KB IC Out gic gout γt gq hc1 hc2 =>
      isimp only [storage.openOutM, onFs_none hfs] at Hout
      icases Hout with ⟨-, -, Hf, -⟩
      iexfalso; iexact Hf
  obtain ⟨Sio, hino, hpS, hs1, hs2⟩ := nex.ok
  have hne : Fs.FsNoErrOn (· = config.snapDirOf cfg.DataDir') := ⟨Sio, hino, hs1, hs2, fun p _ => hpS p⟩
  imod osLogLb_0 with #Hlb
  cases md with
  | plain =>
    isimp only [storage.openOutM, backend.bPath, onFs_some hfs, backend.nameAtF] at Hout
    icases Hout with ⟨⟨%i, Hbi, %R, %d, %b, %dq, %j, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hcp, Hn⟩, Hopt⟩
    obtain ⟨hpath, hb, hi, hfit⟩ := hp
    have hd := snap.backendPath_dir hb hpath
    subst hd
    have hfd : Fs.PathFits (config.snapDirOf cfg.DataDir') :=
      Fs.pathFits_of_child (by rw [← hpath]; exact hfit)
    wp_apply (hSBD cfg R j dq qc 0 hdd hne hfd) $$ [$Hpkg $Hinv $Hsh $Hp $Hcp $Hlb] as ⟨Hp, Hcp, -⟩
    iapply HΦ
    isimp only [storage.openOutM, backend.bPath, onFs_some hfs, backend.nameAtF]
    iframe Hopt
    iexists i
    iframe Hbi
    iexists R, config.snapDirOf cfg.DataDir', b, dq, j, qc, h
    iframe Hinv Hsh Hp Hcp Hn
    ipureintro; exact ⟨hpath, hb, hi, hfit⟩
  | crash KB IC Out gic gout γt gq hc1 hc2 =>
    isimp only [storage.openOutM, onFs_some hfs, backend.nameDirF] at Hout
    icases Hout with ⟨Hck, Hqo, ⟨%j, %b, %R, %d, %dq, %qc, %hp, #Hinv, #Hsh, Hp, Hcp⟩, Hino⟩
    obtain ⟨hpath, hb, hfit⟩ := hp
    have hd := snap.backendPath_dir hb hpath
    subst hd
    have hfd : Fs.PathFits (config.snapDirOf cfg.DataDir') :=
      Fs.pathFits_of_child (by rw [← hpath]; exact hfit)
    wp_apply (hSBD cfg R j dq qc 0 hdd hne hfd) $$ [$Hpkg $Hinv $Hsh $Hp $Hcp $Hlb] as ⟨Hp, Hcp, -⟩
    iapply HΦ
    isimp only [storage.openOutM, onFs_some hfs, backend.nameDirF]
    iframe Hck Hqo Hino
    iexists j, b, R, config.snapDirOf cfg.DataDir', dq, qc
    iframe Hinv Hsh Hp Hcp
    ipureintro; exact ⟨hpath, hb, hfit⟩

open Fs in
private theorem wp_syncBackendDir_outL (hSBD : syncBackendDir.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : cfg.DataDir'.length < 2 ^ 60)
    {γ : BNames} {P : BParams} {W Pk : BNames → IProp GF} {nf : Bool}
    {Qo Qs : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr : BNames → GMap GoString BktData → IProp GF} {Hk : BNames → Data → IProp GF} :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        storage.openOutM (config.backendPathOf cfg.DataDir') γ P W Pk nf Qo i0 md Pr Hk ∗ bootSyncLaw md Qo Qs }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.syncBackendDir)) (Val #cfg))
    {{ RET #GoInterface.nil; storage.openOutM (config.backendPathOf cfg.DataDir') γ P W Pk nf Qs i0 md Pr Hk }} := by
  cases md with
  | plain =>
    iintro %Φ ⟨#Hpkg, Hout, -⟩ HΦ
    wp_apply (wp_syncBackendDir_out hSBD cfg hdd (Qo := Qo)) $$ [$Hpkg $Hout] as Hout
    iapply HΦ
    simp only [storage.openOutM]
    iexact Hout
  | crash KB IC Out gic gout γt gq hc1 hc2 =>
    iintro %Φ ⟨#Hpkg, Hout, Hlaw⟩ HΦ
    rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
    · isimp only [storage.openOutM, onFs_none hfs] at Hout
      icases Hout with ⟨-, -, Hf, -⟩
      iexfalso; iexact Hf
    obtain ⟨Sio, hino, hpS, hs1, hs2⟩ := nex.ok
    have hne : Fs.FsNoErrOn (· = config.snapDirOf cfg.DataDir') := ⟨Sio, hino, hs1, hs2, fun p _ => hpS p⟩
    isimp only [bootSyncLaw, hfs] at Hlaw
    isimp only [storage.openOutM, onFs_some hfs, backend.nameDirF] at Hout
    icases Hout with ⟨Hck, ⟨%oc, Hqo⟩, ⟨%j, %b, %R, %d, %dq, %qc, %hp, #Hinv, #Hsh, Hp, Hcp⟩, Hino⟩
    imod Hlaw $$ Hqo with ⟨%n, #Hlb, Hw⟩
    obtain ⟨hpath, hb, hfit⟩ := hp
    have hd := snap.backendPath_dir hb hpath
    subst hd
    have hfd : Fs.PathFits (config.snapDirOf cfg.DataDir') :=
      Fs.pathFits_of_child (by rw [← hpath]; exact hfit)
    wp_apply (hSBD cfg R j dq qc n hdd hne hfd) $$ [$Hpkg $Hinv $Hsh $Hp $Hcp $Hlb] as ⟨Hp, Hcp, #Hcm⟩
    iapply HΦ
    isimp only [storage.openOutM, onFs_some hfs, backend.nameDirF]
    iframe Hck Hino
    isplitl [Hw]
    · iexists oc
      iapply Hw $$ Hcm
    iexists j, b, R, config.snapDirOf cfg.DataDir', dq, qc
    iframe Hinv Hsh Hp Hcp
    ipureintro; exact ⟨hpath, hb, hfit⟩

end proofs

end EtcdGrove
end Perennial
