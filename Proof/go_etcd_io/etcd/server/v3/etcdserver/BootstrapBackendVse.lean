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

theorem bootBackendNewInM_to_M (cl : Cluster) (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data)
    (tg : Option Fs.Ino) (Ir : backend.BNames → IProp GF := fun _ => iprop(True))
    (Q : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (Hk : backend.Data → IProp GF := fun _ => iprop(True)) :
    bootBackendNewInM (GF := GF) cl N γA d D tg Ir Q Pr Hk ⊢ bootBackendNewM cl N γA d D tg Ir Q Pr Hk := by
  unfold bootBackendNewInM bootBackendNewM
  iintro ⟨Hn, Hck⟩
  iframe Hck
  iapply (backend.newPostKMIn_to_KM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
    (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB) (Q γB))) (bootLeft N) d.be D tg
    (fun _ => Pr) (fun _ => Hk)) $$ Hn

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

/-- At `errNe`: from `specVse` (p2-su-err). -/
theorem wal.ValidSnapshotEntries.specVseErr_errNe {cfg : go_etcd_io.etcd.server.v3.config.ServerConfig}
    {WPre : Bool → IProp GF} {WPost PostEmpty : IProp GF} {PostPair : w64 × w64 → IProp GF} {Tk : w64 → IProp GF}
    (h : wal.ValidSnapshotEntries.specVse (GF := GF) (hG := hG) cfg WPre WPost PostEmpty PostPair Tk) :
    wal.ValidSnapshotEntries.specVseErr errNe (GF := GF) (hG := hG) cfg WPre WPost PostEmpty PostPair Tk := by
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

private theorem vse_walSnapsAt_lookup (ps : List Loc) (snaps : List (w64 × w64)) (k : Nat) (p : Loc)
    (hp : ps[k]? = some p) :
    walSnapsAt (GF := GF) ps snaps ⊢ walSnapIdTerm p (snaps.getD k (W64 0, W64 0)) := by
  unfold walSnapsAt
  iintro #H
  ihave %hl := BigSepL2.bigSepL2_length $$ H
  have hk : k < snaps.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.1 hp).1
  ihave Hk := BigSepL2.bigSepL2_lookup hp (List.getElem?_eq_getElem hk) $$ H
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  iexact Hk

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

private theorem vse_wp_ci_reset (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (γ : ApplyNames) (ci : Loc) (CP : w64 → w64 → w64 → IProp GF) (s : ApplyState) (b be : GoInterface)
    (rt : w64) (hs : bootWinSt γ s) (Lk : TLink GF := TLink.triv) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI ci γ.ci CP ∗ inv applyN (consInv γ TRow.triv Lk) ∗ applyThread γ s ∗ ciOwner ci b ∗
        ciRaftTerm γ.ci rt ∗ bootTok γ) -∗
      (applyThread γ { s with k := W64 0 } ∗ ciOwner ci be ∗ ciRaftTerm γ.ci rt ∗ bootTok γ -∗ Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty @!! go!"SetBackend"))
        (Val #be)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Hst, Hown, Hrt, Hbt⟩ HΦ
  iapply (hSB ci γ.ci CP b be rt) $$ [Hown Hrt] [HΦ Hst Hbt]
  · iframe Hpkg Hci Hown Hrt
  iapply ci_reset_au γ s hs (iprop(ciOwner ci be -∗ ciRaftTerm γ.ci rt -∗ Φ #())) Lk $$ Hinv Hst Hbt
  iintro Hst Hbt Hown Hrt
  iapply HΦ
  iframe

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 100000 in
/-- (I-W, I-B, I-S) Proof of `recoverSnapshot.specVse`. -/
theorem recoverSnapshot.wp_proofVse (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WPre : Bool → IProp GF) (WPost PostEmpty : IProp GF) (PostPair : w64 × w64 → IProp GF)
    (Tk : w64 → IProp GF)
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hVSE : wal.ValidSnapshotEntries.specVse (GF := GF) (hG := hG) cfg WPre WPost PostEmpty PostPair Tk)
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
    (hRSB : storage.RecoverSnapshotBackend.specPrIn (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG)) :
    recoverSnapshot.specVse (GF := GF) (hG := hG) cfg WPre WPost PostEmpty PostPair Tk := by
  intro _ _ _inj bo hk cil beExist CP γA s rt γo Po P0 W0 Pk0 X Y t cl Pn Rh Lk c2 s2 Tie Pr0 RecOk
    hdd hdne hws hbe hc2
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
    ipureintro
    exact ⟨nofun, rfl, rfl⟩
  | nil =>
  icases Hr with (%hne | ⟨%ps, %snaps, #Hsl, #Hsn, (⟨%hemp, Hpe⟩ | ⟨%p, %hp, Hpp, HT⟩)⟩)
  · exact absurd rfl hne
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
    · rw [hpair]; iapply vse_walSnapsAt_lookup ps snaps f y hy $$ Hsn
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
    ihave ⟨HRpre, HstF⟩ : iprop((if beExist then
          iprop(isMetaBackend (rsbBe bo) (⊤ \ ↑applyN) (pureMeta γA.m0)
              iprop(metaSlot γo Po bo ∗ applyThread γA s)
              iprop(metaBL γA γo Po bo Loc.null (default : backend.DBNames) ((∅ : backend.Data), (⟨∅, W64 0⟩ : backend.RBuf)) ∗ applyThread γA s) ∗
            iprop(metaSlot γo Po bo ∗ applyThread γA s) ∗
            □ (|={⊤, ⊤ \ ↑applyN}=> ∃ m : MetaCI, pureMeta γA.m0 m ∗ ⌜m.1 = γA.m0.1⌝ ∗
              (pureMeta γA.m0 m ={⊤ \ ↑applyN, ⊤}=∗ True)))
         else iprop(⌜γA.m0.1 = W64 0⌝)) ∗
        (if beExist then iprop(True) else applyThread γA s)) $$ [Hslot Hst]
    · cases beExist
      · simp only [Bool.false_eq_true, ↓reduceIte]
        iframe Hst
        ipureintro; exact hbe rfl
      · simp only [↓reduceIte]
        ihave #Hg := bootMetaAt_gate γA γo Po bo (rsbBe bo) s hws (Lk := Lk) $$ Hinv HbM
        iframe Hg Hslot Hst Hview
    ihave Hrd : iprop(|NC={⊤}=> ∃ (π1 : ApplyPhys) (D1 : Data) (W1 : BNames → IProp GF)
        (γd1 : VDB) (R1 K1 Rh1 : IProp GF) (Ir1 : BNames → IProp GF) (Qm1 : BNames → w64 → IProp GF)
        (bm1 : Fs.Ino → BModeF HasLC.hasLC GF)
        (Qc1 Qo1 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qr1 : Fs.Ino → IProp GF)
        (c1' : Qp) (s1' : Option Qp) (F1 : Fs.Ino → IProp GF)
        (Pr1 : BNames → GMap GoString BktData → IProp GF) (Hk1 : BNames → Data → IProp GF),
        ⌜fracRest c1' s1' ∧
          (uint.Z γA.m0.1 < uint.Z p.1 →
            π1.m0.1 = p.1 ∧ storage.snapOpensOk ∧ RecOk p D1 π1 W1 R1 K1 bm1 Qc1 Qo1 Qr1 Ir1 Qm1 Pr1 Hk1) ∧
          (uint.Z p.1 ≤ uint.Z γA.m0.1 → Rh1 = Rh)⌝ ∗
        PostPair p ∗ Rh1 ∗
        (⌜uint.Z γA.m0.1 < uint.Z p.1⌝ -∗ (if beExist then metaSlot γo Po bo else iprop(True)) -∗ Rh1 -∗
          recSnapPreMPr cfg bo hk (SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)) γo P0 W0 Pk0 X Y t
            cl γA π1 Pn D1 W1 γd1 R1 CP rt K1 c1' s1' F1 c2 s2 bm1 Qc1 Qo1 Qr1 Ir1 Qm1
            (Tie (SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)).Index') Pr0 Pr1 Hk1))
        $$ [Hpp HT HRh Hrec Hlc1]
    · by_cases hltp : uint.Z γA.m0.1 < uint.Z p.1
      · icases HT with (HT | %hle)
        rotate_left
        · exfalso; omega
        have hmdI : (SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)).Index' = p.1 := rfl
        iintro Hnc
        imod Hrec $$ %p %(SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC))
            %(⟨hmdI, hltp⟩ : _ ∧ _) HT Hpp HRh Hlc1 Hnc
          with ⟨Hnc, %π1, %D1, %W1, %γd1, %R1, %K1, %c1R, %s1R, %FR, %bm1, %Qc1, %Qo1, %Qr1, %Ir1, %Qm1, %Pr1, %Hk1,
            %hπ1, Hpp, HW⟩
        imodintro
        iframe Hnc Hpp
        iexists π1, D1, W1, γd1, R1, K1, iprop(True), Ir1, Qm1, bm1, Qc1, Qo1, Qr1, c1R, s1R, FR, Pr1, Hk1
        isplitr
        · ipureintro
          exact ⟨hπ1.2.1, fun _ => ⟨hπ1.1, hπ1.2.2.1, hπ1.2.2.2⟩, fun h => absurd h (by omega)⟩
        isplitr
        · itrivial
        iintro %_ Hsl -
        iapply HW $$ Hsl
      · iintro Hnc
        imodintro
        iframe Hnc Hpp
        iexists γA.ph, ∅, (fun _ => iprop(True)), γo.db, iprop(True), iprop(True), Rh,
          (fun _ => iprop(True)), (fun _ _ => iprop(True)), (fun _ => .plain),
          (fun _ => iprop(True)), (fun _ => iprop(True)), (fun _ => iprop(True)),
          c2, s2, (fun _ => iprop(True)),
          (fun _ _ => iprop(True)), (fun _ _ => iprop(True))
        isplitr
        · ipureintro; exact ⟨hc2, fun h => absurd h hltp, fun _ => rfl⟩
        iframe HRh
        iintro %h
        exfalso; exact hltp h
    iapply (wp_ncfupd _ _ rfl)
    iintro Hnc
    imod Hrd $$ Hnc with ⟨Hnc, %π1, %D1, %W1, %γd1, %R1, %K1, %Rh1, %Ir1, %Qm1, %bm1, %Qc1, %Qo1, %Qr1, %c1', %s1',
      %F1, %Pr1, %Hk1, %hrd, Hpp, HRh1, Hwand1⟩
    imodintro
    iframe Hnc
    wp_apply (hRSB cfg bo sn pm' hk (DFrac.own 1) (DFrac.own 1)
        (SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC))
        (some (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)) beExist γA.m0.1 (⊤ \ ↑applyN) (pureMeta γA.m0)
        iprop(metaSlot γo Po bo ∗ applyThread γA s)
        iprop(metaBL γA γo Po bo Loc.null (default : backend.DBNames) ((∅ : backend.Data), (⟨∅, W64 0⟩ : backend.RBuf)) ∗ applyThread γA s)
        γo P0 W0 Pk0 X Y t Pn D1 W1
        (fun γB => batchLockInv (γA.withPh (futPhys π1 γB)) (metaTMR cl (futPhys π1 γB) γB Pn (Ir1 γB) (Qm1 γB)))
        (snapOpenKR cl γA π1 Pn D1 Ir1 Qm1 Pr1) γd1 R1
        iprop((ghostVar π1.mt (1 : Qp).half π1.m0.1 ∗ dghostVar π1.wr (DFrac.own 1) false ∗ lsOwn π1 ∗
            □ (bootIdx γA.reg γA.dn π1.m0.1 -∗ ⌜π1.m0.1 = W64 0⌝ ∨ □ CP π1.m0.1 π1.m0.2 rt) ∗ K1) ∗
          applyThread γA s)
        iprop(Rh1 ∗ (if beExist then iprop(True) else applyThread γA s))
        c1' s1' F1 c2 s2 bm1 Qc1 Qo1 Qr1
        (Tie (SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)).Index')
        Pr0 Pr1 Hk1 hdd rfl hrd.1 hc2)
      $$ [sMeta Hsm HRpre HRh1 HstF Hwand1] as %be' %err' ⟨sMeta, Hsm, Hr⟩
    · iframe sMeta Hsm HRpre HRh1 HstF; iframe #
      isplitl [Hwand1]
      · iintro %hlt HRT ⟨HRh, HstF⟩
        ihave ⟨HsB, HstB⟩ : iprop((if beExist then metaSlot γo Po bo else iprop(True)) ∗ applyThread γA s)
          $$ [HRT HstF]
        · cases beExist
          · simp only [Bool.false_eq_true, ↓reduceIte]
            isplitr
            · itrivial
            · iexact HstF
          · simp only [↓reduceIte]; iexact HRT
        ihave Hp := Hwand1 $$ %hlt HsB HRh
        iunfold recSnapPreMPr at Hp
        icases Hp with ⟨Hrec, Hmt, Hwr, Hls, #Hsp, HKr⟩
        iframe Hrec Hmt Hwr Hls HKr HstB Hsp
      iintro !> %D0 %hlt ⟨Hsv, HK, HstK⟩
      imod Htie $$ %(SnapMetaC.model (⟨co, some p.1, some p.2, []⟩ : SnapMetaC)).Index' %D0 %hlt [Hsv HstK]
        with ⟨Hsv, HstK, %ht⟩
      · iframe Hsv HstK
      imodintro
      iframe Hsv HK HstK
      ipureintro; exact ht
    try dsimp only at *
    icases Hr with (⟨%hsk, HRT, HRh1, HstF⟩ | ⟨%hlt, HY, ⟨⟨Hmt, Hwr, Hls, #Hsp, HK1⟩, Hst⟩, ⟨%D0, Hsv, Hcl⟩, Hres⟩)
    · obtain ⟨hle, rfl, rfl⟩ := hsk
      have hlep : uint.Z p.1 ≤ uint.Z γA.m0.1 := by simpa [SnapMetaC.model] using hle
      obtain rfl := hrd.2.2 hlep
      ihave ⟨Hslot, Hst⟩ : iprop((if beExist then metaSlot γo Po bo else iprop(True)) ∗ applyThread γA s)
        $$ [HRT HstF]
      · cases beExist
        · simp only [Bool.false_eq_true, ↓reduceIte]; iframe HstF
        · simp only [↓reduceIte]; iexact HRT
      try wp_auto
      wp_apply (vse_wp_ci_reset hSB γA cil CP s (rsbBe bo) (rsbBe bo) rt hws Lk) $$ [Hst Hown Hrt Htok]
        as ⟨Hst, Hown, Hrt, Htok⟩
      · iframe Hst Hown Hrt Htok; iframe #
      cases beExist
      · have h0 : γA.m0.1 = W64 0 := hbe rfl
        ihave Hsnap : iprop(∃ co' : Option CSC, ownSnapCC sn (DFrac.own 1)
            ⟨none, some ⟨co', some p.1, some p.2, []⟩, []⟩) $$ [sData sMeta Hsm]
        · iexists co
          iunfold ownSnapCC
          iexists ds', pm'
          isplitr
          · ipureintro; exact Hsnn
          iframe sData sMeta Hsm Hpbs
          simp only [bytesCC]
          ipureintro; exact Hds'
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
        wp_apply (wp_ci_getAt hCIg CP γA cil γo Po bo (rsbBe bo) rt { s with k := W64 0 } hws.1 Lk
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
          isplitr
          · ipureintro; exact Hsnn
          iframe sData sMeta Hsm Hpbs
          simp only [bytesCC]
          ipureintro; exact Hds'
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
    · have hltp : uint.Z γA.m0.1 < uint.Z p.1 := by simpa [SnapMetaC.model] using hlt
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
      iunfold newPostKMIn at Hnew
      icases Hnew with ⟨#HnBS, #HnSC, HnK, HnV, HnH, HnRB, HnRd, HnDl, HnFk, HnSr, HnTok, HnOk⟩
      iunfold snapOpenKR at HnK
      icases HnK with ⟨HnCls, HnCk, HmetaN, %jf, %γcf, Htcf, #Hidxf⟩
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
      wp_apply (wp_ci_swapBoot hSB γA cil s ⟨W64 0, π1.m0.1, W64 0, false⟩ (futPhys π1 γB) jf γcf
          (rsbBe bo) (rsbBe b) rt x rfl rfl hok hle' (by first | rfl | simp [futPhys]) Lk)
        $$ [Hst Hown Hrt Hmt Hwr Hls Htcf Htok Hx] as ⟨Hst, #Hreg', Hfs', Htok, Hown, Hrt⟩
      · iframe Hst Hown Hrt Hmt Hwr Hls Htcf Htok Hx; iframe #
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
      ihave #HnBi := backend.isBackendS_isBackend _ _ _ _ _ _ _ (Pr1 γB) $$ HnBS
      ihave HmB := HmetaN $$ HnBi Hsl
      cases beExist
      · try wp_auto
        ihave Hsnap : iprop(∃ co' : Option CSC, ownSnapCC sn (DFrac.own 1)
            ⟨none, some ⟨co', some p.1, some p.2, []⟩, []⟩) $$ [sData sMeta Hsm]
        · iexists co
          iunfold ownSnapCC
          iexists ds', pm'
          isplitr
          · ipureintro; exact Hsnn
          iframe sData sMeta Hsm Hpbs
          simp only [bytesCC]
          ipureintro; exact Hds'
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
        iexists π1, D1, W1, γd1, R1, K1, bm1, Qc1, Qo1, Qr1, Ir1, Qm1, Pr1, Hk1
        isplitr; · ipureintro; exact ⟨hπ1, hrecOk⟩
        iframe HY HK1
        isplitl [Hsv Hcl]
        · iexists D0; iframe Hsv Hcl
        iexists is, b, γB, i0
        isplitr; · ipureintro; rfl
        iframe Hst Hreg' Hown Hrt HhkAt Hpath HR' Hbfile Hren
        iunfold recSnapNewMPrIn
        isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk Hnop1 Hnwb]
        · iunfold newPostKMIn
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
        iunfold applyThread at Hst
        icases Hst with ⟨Hst, Hcu⟩
        rw [show bootTok (GF := GF) γA = bootTok (γA.withPh (futPhys π1 γB)) from rfl]
        imod boot_mint (Rw := TRow.triv) (γA.withPh (futPhys π1 γB)) Lk $$ Hinv' Htok Hcu
          with ⟨Htok, Hcu, #Hbi⟩
        ihave Hst : applyThread (GF := GF) (γA.withPh (futPhys π1 γB)) ⟨W64 0, π1.m0.1, W64 0, false⟩
          $$ [Hst Hcu]
        · iunfold applyThread; iframe Hst Hcu
        ihave #Hsp' : iprop(⌜π1.m0.1 = W64 0⌝ ∨ □ CP π1.m0.1 π1.m0.2 rt) $$ []
        · iapply Hsp; iexact Hbi
        wp_apply (wp_ci_getAt hCIg CP (γA.withPh (futPhys π1 γB)) cil γB Pn b (rsbBe b) rt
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
          simp only [bytesCC]
          ipureintro; exact Hds'
        iright
        isplitr; · ipureintro; exact hltp
        iexists π1, D1, W1, γd1, R1, K1, bm1, Qc1, Qo1, Qr1, Ir1, Qm1, Pr1, Hk1
        isplitr; · ipureintro; exact ⟨hπ1, hrecOk⟩
        iframe HY HK1
        isplitl [Hsv Hcl]
        · iexists D0; iframe Hsv Hcl
        iexists is, b, γB, i0
        isplitr; · ipureintro; rfl
        iframe Hst Hreg' Hown Hrt HhkAt Hpath HR' Hbfile Hren
        iunfold recSnapNewMPrIn
        isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk Hnop1 Hnwb]
        · iunfold newPostKMIn
          dsimp only
          iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk Hnop1 Hnwb
        isplitr [HnCk]
        · iunfold bootMetaAt
          isplitr; · ipureintro; exact Hbq
          iexact Hmeta
        iexact HnCk

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
/-- (I-W, I-B, I-S) Proof of `bootstrapBackend.specVse`. -/
theorem bootstrapBackend.wp_proofVse (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WPre WPost PostEmpty : IProp GF) (PostPair : w64 × w64 → IProp GF) (Tk : w64 → IProp GF)
    (XE : Bool → IProp GF) (rd : Bool)
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.spec (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.specIn (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF))
    (hMS : bootstrapBackend.metaSnap.lawAt (GF := GF) rd)
    (hRT0 : bootstrapBackend.metaRT0.law (GF := GF))
    (hRS : recoverSnapshot.specVse (GF := GF) (hG := hG) cfg (fun b => iprop(WPre ∗ XE b)) WPost PostEmpty
      PostPair Tk)
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG))
    (hSBD : syncBackendDir.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specVse (GF := GF) (hG := hG) cfg WPre WPost PostEmpty PostPair Tk XE rd := by
  intro _ _ N cl D m0 Rk Lk Ir Q Pr0 HkOk0 Fx md0 Qu0 Qc0 QcS Qs Kp xb c2 s2 bmJ QuJ QcJ QrJ Pr1 HkOk1 RecPost
    hdd hdne hcfg hN hdbo hfr hQm hExH
  wp_start as ⟨#Hzlg, #Hfg, #Hvoff, #Htp, %hm0P, HWpre, Hfile, HnewF, #HolL0, Hlaw, #Hstop, #HstopS, HKp, #Hpr0, HRk, Htw, HLB, HIr, HQ⟩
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
  wp_apply (hNCI GoInterface.nil (srvCIP cl greg gdn)) $$ [$Hcipkg] as %cil %γci ⟨#HisCI, Hidx, Happ, Hown, Hrt⟩
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  wp_apply (hNBH cfg.Logger' ⟨go.GoType.PointerType cindex.consistentIndex.ty, #cil⟩) $$ [$Hspkg]
    as %bh #Hbh
  (try wp_auto)
  imod (ghostVar_alloc (GF := GF) (W64 0)) with ⟨%γmt0, Hmt0⟩
  imod (ghostVar_alloc (GF := GF) m0.1) with ⟨%γmtB, HmtB⟩
  icases ghostVar_halves γmtB _ $$ HmtB with ⟨HmtBa, HmtBb⟩
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γwr0, Hwr0⟩
  imod (token_alloc (GF := GF)) with ⟨%γpd0, Hpd0⟩
  imod (dghostVar_alloc (GF := GF) (claimOfP (bootP (storage.openLimit cfg)) D)) with ⟨%γck0, HckB⟩
  imod (lsOwn_alloc (GF := GF) (uint.nat m0.1)) with ⟨%γls0, Hls0, Hls0P⟩
  imod (srvLockQ_alloc (GF := GF) m0.1) with ⟨%γq0, Hq0, -⟩
  imod consInv_alloc (GF := GF) γci greg gdn (W64 0, W64 0) γmt0 γmt0 γmt0 ⊤ (Lk := Lk) (rd := rd) $$ Hidx Hreg0 Hdn0 HLB
    with ⟨%γ0, %Hγ0, #Hinv, Hst, HmtP, -, -, Hbtok⟩
  obtain ⟨hγci, hγm0, -, hγreg, hγdn, hγrd⟩ := Hγ0
  let π0 : ApplyPhys := ⟨γmtB, γwr0, γpd0, m0, γmtB, γmtB, γmtB, metaRaftTermOf D, γck0, γls0, γq0, γmtB, default, (bootBT, 4, storage.openLimit cfg), γci.rs⟩
  imod hWA with ⟨%gx, HwReg, HlateW⟩
  have hlim0 := hcfg.2.1
  have hlim1 := hcfg.2.2.1
  obtain ⟨hbr, hciK, hhP, hWf, -, hlpP, halP, hauP, hauuP, haurP, hmbP, hmrP, hclP⟩ :=
    bootKB_P (Classical.ofNonempty) null gx (storage.openLimit cfg) hlim0 hlim1
  ihave #HmS0 : iprop(□ ∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
      ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
      backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
      backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
      ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
        backend.isBackend γB P W (batchLockInv (γ0.withPh π) (metaTMR cl π γB P Ir' Q')) b
          (Pr0 (γ0.withPh (futPhys π0 γB))) -∗
        metaSlot γB P b -∗
        applyMetaAt (γ0.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) $$ []
  · iintro !> %π %γB %P %D %hc Hhk Hbf
    ihave #HesPkgV1 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
    · iPkgInit
    ihave #HmSP := bootstrapBackend.metaSnap.rowsAt hMS cl γ0 hγrd Lk (Pr0 (γ0.withPh (futPhys π0 γB))) $$ [$Hinv $HesPkgV1]
    iapply HmSP $$ %π %γB %P %D %hc Hhk Hbf
  have hr0 : metaRaftTermOf D = π0.rk0 := rfl
  ihave Hcreate := snap_createR (Rw := TRow.triv) (hrs := by first | rfl | (rw [hγci]) | (show _ = γ0.ci.rs; rw [hγci])) cl γ0 π0 (bootP (storage.openLimit cfg)) D
    (mvcc.api.mvccW gx) hm0 hr0 hciK (Lk := Lk) (Ir := Ir) (Q := Q)
    (Pr := fun γB => Pr0 (γ0.withPh (futPhys π0 γB))) $$ HmS0 Hpr0 Hinv Hpd0 HmtBa HckB HlateW HIr HQ
  ihave #HisCI0 : isCI cil γ0.ci (srvCIP cl γ0.reg γ0.dn) $$ []
  · rw [hγci, hγreg, hγdn]; iexact HisCI
  ihave Hrt0 : ciRaftTerm (GF := GF) γ0.ci (W64 0) $$ [Hrt]
  · rw [hγci]; iexact Hrt
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hhooks := hooksOk_server_fut (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe cl γ0 π0 cil
    (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx) bh cfg.Logger' hciK hhP (Lk := Lk) (Ir := Ir) (Q := Q)
    (hQ := hQm)
    $$ [$Hspkg $Hbpkg $Hschpkg $Hcipkg $Hbh $HisCI0 $Htp $Hinv]
  iunfold bootOpenLawR at HolL0
  imod HolL0 $$ %γ0 %π0 %gx %bh %cil %cfg.Logger' [] Hspkg Hbpkg Hschpkg Hcipkg Hbh HisCI0 Htp Hinv Hhooks
    with ⟨%Hk0, %hHk0, #HhkR0, #Hcert0, #Hseed0⟩
  · ipureintro; exact hm0
  -- `storage.OpenBackend(cfg, beHooks)` at `Pr0` and `Hk0`
  wp_apply (hOB cfg (storage.hooksIface bh) (bootP (storage.openLimit cfg)) D
      (fun _ => mvcc.api.mvccW gx)
      (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
        (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      (snapOpenKR cl γ0 π0 (bootP (storage.openLimit cfg)) D Ir Q (fun γB => Pr0 (γ0.withPh (futPhys π0 γB))))
      md0 Qu0 Qc0
      (fun γB => Pr0 (γ0.withPh (futPhys π0 γB))) Hk0)
      $$ [Hfile HnewF Hlc1 Hcreate Hq0 Hls0P]
    as %b %γB %io ⟨Hnew, #HhkAt, #Hbfile, Hpath⟩
  · isplitl [Hfile HnewF Hlc1]
    · iapply HnewF $$ Hfile Hlc1
    iunfold storage.openPreR
    iframe Hfg HhkR0 Hvoff Hzlg
    isplitr
    · ipureintro; exact ⟨hdbo, hcfg.1, bootP_WfAt hWf hm0 hsv0, rfl, hdd⟩
    iintro %i0 %γ ⟨Hhk, Hhc, Hbf⟩
    imod Hcert0 $$ %i0 %γ Hq0 with ⟨Hq0, Hic0⟩
    imod Hcreate $$ Hq0 %γ [Hhk Hhc Hbf] with ⟨HW, HPk, HK, Hlaw⟩
    · iframe Hhk Hhc Hbf
    ihave HPr0 := Hseed0 $$ %γ [Hls0P]
    · iExactEq Hls0P; rfl
    imodintro
    iframe HW HPk HK Hic0 HPr0 Hlaw
  (try wp_auto)
  iunfold backend.newPostKMIn at Hnew
  icases Hnew with ⟨#HnBS, #HnSC, HnK, HnV, HnH, HnRB, HnRd, HnDl, HnFk, HnSr, HnTok, HnOk⟩
  ihave #HnB := backend.isBackendS_isBackend _ _ _ _ _ _ b (Pr0 (γ0.withPh (futPhys π0 γB))) $$ HnBS
  iunfold snapOpenKR at HnK
  icases HnK with ⟨HnCls, HnCk, HmetaN, %jf, %γcf, Htcf, #Hidxf⟩
  generalize hnb : (!beE) = nb
  wp_join iprop("Hpath" ∷ storage.openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
      (fun _ => mvcc.api.mvccW gx)
      (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
        (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      cfg.UnsafeNoFsync' (if beE then Qc0 else QcS) io md0
      (fun γB => Pr0 (γ0.withPh (futPhys π0 γB))) Hk0 ∗
      "err" ∷ err_ptr ↦ GoInterface.nil)
    with [Hpath Hlaw err] as ⟨Hpath, err⟩
  · have hbeT : beE = true := by cases beE <;> simp only [Bool.not_true, Bool.not_false] at hnb ⊢ <;> cases hnb
    subst hbeT
    iframe err
    simp only [↓reduceIte]
    iexact Hpath
  · have hbeF : beE = false := by cases beE <;> simp only [Bool.not_true, Bool.not_false] at hnb ⊢ <;> cases hnb
    subst hbeF
    wp_apply (wp_syncBackendDir_outL hSBD cfg hdd) $$ [$Hpkg $Hpath $Hlaw] as Hpath
    (try wp_auto)
    wp_join_done
  ihave #HstopB : □ (∀ y, (if beE then Qc0 else QcS) y -∗ |NC={⊤}=> Qs y) $$ []
  · cases beE
    · simp only [Bool.false_eq_true, ↓reduceIte]; iexact HstopS
    · simp only [↓reduceIte]; iexact Hstop
  let π' := futPhys π0 γB
  have hok : stOk (γ0.withPh π') ⟨W64 0, m0.1, W64 0, false⟩ := by
    refine ⟨?_, ?_⟩ <;> simp only [ciEff, ↓reduceIte] <;> word
  have hle : uint.Z (ciEff γ0 (W64 0)) ≤ uint.Z π'.m0.1 := by
    simp only [ciEff, ↓reduceIte, hγm0]; word
  ihave Hls' : lsOwn (GF := GF) π' $$ [Hls0]
  · iunfold lsOwn; iexact Hls0
  wp_apply (wp_ci_swapBoot hSB γ0 cil ⟨W64 0, W64 0, W64 0, false⟩ ⟨W64 0, m0.1, W64 0, false⟩ π' jf γcf
      GoInterface.nil (interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b) (W64 0) (W64 0, W64 0).1 rfl rfl hok hle
      (by first | rfl | simp [π']) (Lk := Lk))
    $$ [Hst Hown Hrt0 HmtBb Hwr0 Hls' Htcf Hbtok HmtP] as ⟨Hst, #Hreg', Hfs, Hbtok, Hown, Hrt0⟩
  · iframe HisCI0 Hinv Hst Hown Hrt0 Hwr0 Hls' Htcf Hidxf Hbtok HmtP
    iexact HmtBb
  (try wp_auto)
  let γA := γ0.withPh π'
  ihave #HinvA : inv applyN (consInv (GF := GF) γA TRow.triv Lk) $$ []
  · rw [show consInv (GF := GF) γA TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
  ihave #HisCIA : isCI cil γA.ci (srvCIP cl γA.reg γA.dn) $$ []
  · iexact HisCI0
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  rw [show bootTok (GF := GF) γ0 = bootTok γA from rfl]
  imod boot_mint (Rw := TRow.triv) γA (Lk := Lk) $$ HinvA Hbtok Hcu with ⟨Hbtok, Hcu, #Hbi⟩
  ihave Hst : applyThread (GF := GF) γA ⟨W64 0, m0.1, W64 0, false⟩ $$ [Hst Hcu]
  · iunfold applyThread; iframe Hst Hcu
  ihave #Hsup : iprop(⌜γA.m0.1 = W64 0⌝ ∨ □ srvCIP (GF := GF) cl γ0.reg γ0.dn γA.m0.1 γA.m0.2 (W64 0)) $$ []
  · icases Hpr0 with (%h | #h)
    · ileft; ipureintro; exact h
    · iright; imodintro
      iunfold srvCIP
      iframe h
      iright; iexact Hbi
  iunfold futStash at Hfs
  icases Hfs with ⟨Hnwb, Hnop⟩
  ihave Hnop1 : backend.bOpen (GF := GF) γB 1 $$ [Hnop HnCls]
  · iunfold backend.bOpen; iframe Hnop HnCls
  icases bOpen_halves γB 1 $$ Hnop1 with ⟨HoA, HoB⟩
  have hwb : N + 7 + 1 + 1 ≤ backend.wbInit := by unfold bootWB at hN; omega
  icases toks_take γB.wb backend.wbInit (N + 7) (by omega) $$ Hnwb with ⟨Hnwb, HwbL⟩
  icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨Hnwb, Hwb1⟩
  icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨-, Hwb2⟩
  wp_apply (hBT γB (bootP (storage.openLimit cfg)) _ _ (Pr0 (γ0.withPh (futPhys π0 γB))) b) $$ [$Hbpkg $HnB] as %t #Ht
  wp_apply (hCMB γB (bootP (storage.openLimit cfg)) _ _ (Pr0 (γ0.withPh (futPhys π0 γB))) b t (1 : Qp).half hciK.1 hciK.2.2.2.2.2.2.1)
    $$ [$Hschpkg $HnB $Ht $HoA Hwb1] as HoA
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
  ihave HmB := HmetaN $$ HnB Hsl
  wp_apply (wp_ci_getAt (Rw := TRow.triv) hCIg (srvCIP cl γ0.reg γ0.dn) γA cil γB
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
  ihave #HmSA := bootstrapBackend.metaSnap.rowsAt hMS cl γA hγrd Lk $$ [$HinvA $HesPkgV2]
  -- (W68 lead 3) the RT0 observation of the opened backend, at the open (`bootstrapBackend.metaRT0.law`)
  ihave #HrtA := hRT0 γA TRow.triv Lk $$ [$HinvA $HesPkgV2]
  have hHrtAP : ciKeys (bootP (storage.openLimit cfg)) ∧ γA.ph.hkc = γB.hkc ∧ γA.ph.rs = γA.ci.rs :=
    ⟨hciK, rfl, (by first | rfl | (rw [hγci]) | (show _ = γ0.ci.rs; rw [hγci]))⟩
  ihave #HrtA := HrtA $$ %γB %(bootP (storage.openLimit cfg)) %hHrtAP HnB
  ihave #HrtAx := HrtA
  iunfold bootMetaAtRT0 at HrtAx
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
      (W1 : BNames → IProp GF) (R1 K1 : IProp GF)
      (bm1 : Fs.Ino → BModeF HasLC.hasLC GF)
      (Qc1 Qo1 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
      (Qr1 : Fs.Ino → IProp GF)
      (Ir1 : BNames → IProp GF) (Qm1 : BNames → w64 → IProp GF)
      (Pr1' : BNames → GMap GoString BktData → IProp GF) (Hk1 : BNames → Data → IProp GF) =>
    metaIs D1 (p.1, metaTermOf D1) ∧ π1.m0 = (p.1, metaTermOf D1) ∧ π1.rk0 = metaRaftTermOf D1 ∧
    π1.bP = bootP (storage.openLimit cfg) ∧ π1.rs = γA.ci.rs ∧
    (∃ gxJ, W1 = (fun _ => mvcc.api.mvccW gxJ) ∧
      K1 = iprop(mvcc.api.mvccWReg gxJ ∗ (⌜p.1 = W64 0⌝ ∨ □ srvCIPair cl p.1 (metaTermOf D1)))) ∧
    R1 = RecPost p.1 D1 ∧
    bm1 = bmJ p.1 D1 ∧ Qc1 = QuJ p.1 ∧ Qo1 = QcJ p.1 ∧ Qr1 = QrJ p.1 D1 ∧
    Ir = Ir1 ∧ Q = Qm1 ∧
    Pr1' = (fun γB' => Pr1 (γA.withPh (futPhys π1 γB'))) ∧ HkOk1 Hk1
  ihave HWpre : iprop(WPre ∗ XE beE) $$ [HWpre HXE]
  · iframe HWpre HXE
  wp_apply (hRS b bh cil beE (srvCIP cl γ0.reg γ0.dn) γA ⟨m0.1, m0.1, W64 0, false⟩ (W64 0) γB
      (bootP (storage.openLimit cfg)) (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
      (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      iprop(True) iprop(True) (md0.at io).tagOf cl (bootP (storage.openLimit cfg))
      iprop(backend.bOpen γB (1 : Qp).half ∗ backend.rdOpenRest γB ∗
        (openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          cfg.UnsafeNoFsync' (if beE then Qc0 else QcS) io md0
          (fun γB => Pr0 (γ0.withPh (futPhys π0 γB))) Hk0 ∗ Kp) ∗
        (if beE then iprop(True) else metaSlot γB (bootP (storage.openLimit cfg)) b) ∗ Rk)
      Lk c2 s2
      (fun j D0 => ∃ m : MetaCI, metaIs D0 m ∧ uint.Z m.1 < uint.Z j)
      (Pr0 (γ0.withPh (futPhys π0 γB))) RecOkV
      hdd hdne ⟨rfl, Or.inr rfl⟩ hbe0 hfr)
    $$ [HWpre Hst Hown Hrt Hbtok HslE Hoh HoR Hpath HKp HslN HRk Htw]
    as %sn %be' %err' ⟨Hbtok, HWpost, Hr⟩
  · iframe HWpre Hst Hown Hrt Hbtok HslE Hoh HoR Hpath HKp HslN HRk
    iframe #
    isplitr
    · iintro !> Hpk
      iunfold batchLockInv at Hpk
      icases Hpk with ⟨%m, Hmt, -⟩
      iexists m.1; iexact Hmt
    isplitl
    rotate_left
    · -- Tie proof
      iintro !> %j %D0 %hj ⟨Hsv, Hst⟩
      iunfold backend.bStopView at Hsv
      icases Hsv with ⟨HW, HPk, HX, Hhk, Hrb, Hfk, HR⟩
      iunfold batchLockInv at HPk
      icases HPk with ⟨%mm, Hmt, HTM, Hbl⟩
      iunfold metaTMR at HTM
      icases HTM with ⟨⟨%S, Hhk', %hmS, Hrk⟩, HIrQ⟩
      iunfold backend.hkOwn at Hhk Hhk'
      icombine Hhk Hhk' gives %hhk
      have hmD0 : metaIs D0 mm := metaIs_of_hkData hciK hhk.2.symm hmS
      imod inv_acc (N := applyN) (E := ⊤) (by simp) $$ HinvA with ⟨>Hci, Hclose⟩
      iunfold applyThread at Hst
      icases Hst with ⟨Hs, Hcur⟩
      icases consInv_open (Rw := TRow.triv) γA Lk $$ [$Hci $Hcur] with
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
      isplitl [HW Hmt HIrQ Hhk Hhk' Hrk Hbl HX Hrb Hfk HR]
      · iunfold backend.bStopView
        iframe HW HX Hrb Hfk HR
        isplitr [Hhk]
        · iunfold batchLockInv
          iexists mm
          iframe Hmt Hbl
          iunfold metaTMR
          iframe HIrQ
          iexists S
          iunfold backend.hkOwn
          iframe Hhk' Hrk
          ipureintro; exact hmS
        · iunfold backend.hkOwn; iexact Hhk
      isplitl [Hs Hcur]
      · iunfold applyThread; iframe Hs Hcur
      ipureintro; exact ht
    · -- Uniform recovery wand
      iintro %p %md %hmd Htk Hpp ⟨Hoh, HoR, ⟨Hpath, HKp⟩, HslN, HRk⟩ Hlc Hnc
      obtain ⟨hmdI, hltm⟩ := hmd
      have hltm' : uint.Z m0.1 < uint.Z p.1 ∧ HkOk0 Hk0 := ⟨hltm, hHk0⟩
      ihave Hpath := openOutM_stop $$ HstopB Hpath Hnc
      imod Hpath with ⟨Hnc, Hpath⟩
      ihave Htake := Htw $$ %p %io %γB %(bootP (storage.openLimit cfg)) %(fun _ => mvcc.api.mvccW gx)
        %(fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        %γ0 %π0 %Hk0 %hltm' Htk Hpp HRk HKp Hpath Hlc Hnc
      imod Htake with ⟨Hnc, %Dj, %c1R, %s1R, %js, %FR, %hfrR, Hpp, Hheld, %hmJP, #HprJ, #HolLJ, HIrJ, HQJ, Hbw⟩
      obtain ⟨hmJ, hsvJ⟩ := hmJP
      imod (ghostVar_alloc (GF := GF) p.1) with ⟨%γmtJ, HmtJ⟩
      icases ghostVar_halves γmtJ _ $$ HmtJ with ⟨HmtJa, HmtJb⟩
      imod (dghostVar_alloc (GF := GF) false) with ⟨%γwrJ, HwrJ⟩
      imod (lsOwn_alloc (GF := GF) (uint.nat p.1)) with ⟨%γlsJ, HlsJ0, HlsJP⟩
      imod (srvLockQ_alloc (GF := GF) p.1) with ⟨%γqJ, HqJ, -⟩
      imod (token_alloc (GF := GF)) with ⟨%γpdJ, HpdJ⟩
      imod (dghostVar_alloc (GF := GF) (claimOfP (bootP (storage.openLimit cfg)) Dj)) with ⟨%γckJ, HckJ⟩
      imod hWA with ⟨%gxJ, HwRegJ, HlateWJ⟩
      let πJ : ApplyPhys := ⟨γmtJ, γwrJ, γpdJ, (p.1, metaTermOf Dj), γmtJ, γmtJ, γmtJ, metaRaftTermOf Dj, γckJ, γlsJ, γqJ, γmtJ, default, (bootBT, 4, storage.openLimit cfg), γci.rs⟩
      ihave HlsJ : lsOwn (GF := GF) πJ $$ [HlsJ0]
      · iunfold lsOwn; iexact HlsJ0
      ihave #HmSJ : iprop(□ ∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
          ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
          backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
          backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
          ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
            backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b
              (Pr1 (γA.withPh (futPhys πJ γB))) -∗
            metaSlot γB P b -∗
            applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
              go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) $$ []
      · iintro !> %π %γB' %P %D %hc Hhk Hbf
        ihave #HesPkgV3 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
        · iPkgInit
        ihave #HmSP := bootstrapBackend.metaSnap.rowsAt hMS cl γA hγrd Lk (Pr1 (γA.withPh (futPhys πJ γB'))) $$ [$HinvA $HesPkgV3]
        iapply HmSP $$ %π %γB' %P %D %hc Hhk Hbf
      ihave #HhooksJ := hooksOk_server_fut (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe cl γA πJ cil
        (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gxJ) bh cfg.Logger' hciK hhP (Lk := Lk)
        (Ir := Ir) (Q := Q) (hQ := hQm)
        $$ [$Hspkg $Hbpkg $Hschpkg $Hcipkg $Hbh $HisCIA $Htp $HinvA]
      iunfold bootOpenLawRF at HolLJ
      imod HolLJ $$ %γA %πJ %gxJ %bh %cil %cfg.Logger' %hmJ Hspkg Hbpkg Hschpkg Hcipkg Hbh HisCIA Htp HinvA HhooksJ
        with ⟨%HkJ, %hHkJ, #HhkRJ, #HcertJ, #HseedJ⟩
      ihave HcreateJ := snap_createR (Rw := TRow.triv) (hrs := by first | rfl | (rw [hγci]) | (show _ = γ0.ci.rs; rw [hγci])) cl γA πJ (bootP (storage.openLimit cfg)) Dj
        (mvcc.api.mvccW gxJ) hmJ rfl hciK (Lk := Lk) (Ir := Ir) (Q := Q)
        (Pr := fun γB' => Pr1 (γA.withPh (futPhys πJ γB'))) $$ HmSJ HprJ HinvA HpdJ HmtJa HckJ HlateWJ HIrJ HQJ
      ihave Hbun := Hbw $$ %(bootP (storage.openLimit cfg)) %(fun _ => mvcc.api.mvccW gxJ)
        %(fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
            (metaTMR cl (futPhys πJ γB') γB' (bootP (storage.openLimit cfg)) (Ir γB') (Q γB')))
      iunfold bkRecPartsQ at Hbun
      icases Hbun with ⟨%J, HpQ, HrenS, Hcont⟩
      ihave #HspJ : iprop(□ (bootIdx (GF := GF) γA.reg γA.dn πJ.m0.1 -∗
          ⌜πJ.m0.1 = W64 0⌝ ∨ □ srvCIP cl γ0.reg γ0.dn πJ.m0.1 πJ.m0.2 (W64 0))) $$ []
      · iintro !> #Hb
        icases HprJ with (%h | #h)
        · ileft; ipureintro; exact h
        · iright; imodintro
          iunfold srvCIP
          iframe h
          iright; iexact Hb
      ihave #HcrJ := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg))
        (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) iprop(True) b
        (Pr := Pr0 (γ0.withPh (futPhys π0 γB))) (Hk := Hk0 γB)
      imodintro
      iframe Hnc Hpp
      iexists πJ, Dj, (fun _ => mvcc.api.mvccW gxJ), γB.db, (RecPost p.1 Dj),
        iprop(mvcc.api.mvccWReg gxJ ∗ (⌜p.1 = W64 0⌝ ∨ □ srvCIPair cl p.1 (metaTermOf Dj))),
        c1R, s1R, FR, bmJ p.1 Dj, QuJ p.1, QcJ p.1, QrJ p.1 Dj, Ir, Q,
        (fun γB' => Pr1 (γA.withPh (futPhys πJ γB'))), HkJ
      isplitr
      · ipureintro
        exact ⟨rfl, hfrR.1, hfrR.2, hmJ, rfl, rfl, rfl, (by first | rfl | (rw [hγci]) | (show _ = γ0.ci.rs; rw [hγci])), ⟨gxJ, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hHkJ⟩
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
      ihave HoPJ : iprop(∀ is : Fs.Ino, storage.openPreR (GF := GF) cfg (storage.hooksIface bh)
          (bootP (storage.openLimit cfg)) Dj
          (fun _ => mvcc.api.mvccW gxJ)
          (fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
            (metaTMR cl (futPhys πJ γB') γB' (bootP (storage.openLimit cfg)) (Ir γB') (Q γB')))
          (snapOpenKR cl γA πJ (bootP (storage.openLimit cfg)) Dj Ir Q
            (fun γB' => Pr1 (γA.withPh (futPhys πJ γB'))))
          (bmJ p.1 Dj is) (fun γB' => Pr1 (γA.withPh (futPhys πJ γB'))) HkJ) $$ [HcreateJ HqJ HlsJP]
      · iintro %is
        iunfold storage.openPreR
        iframe Hfg HhkRJ Hvoff Hzlg
        isplitr; · ipureintro; exact ⟨hdbo, hcfg.1, bootP_WfAt hWf hmJ hsvJ, rfl, hdd⟩
        iintro %i0 %γ' ⟨Hhk, Hhc, Hbf⟩
        imod HcertJ $$ %is %i0 %γ' HqJ with ⟨HqJ, HicJ⟩
        imod HcreateJ $$ HqJ %γ' [Hhk Hhc Hbf] with ⟨HW, HPk, HK, Hlaw⟩
        · iframe Hhk Hhc Hbf
        ihave HPrJ' := HseedJ $$ %γ' HlsJP
        imodintro
        iframe HW HPk HK HicJ HPrJ' Hlaw
      iunfold recSnapPreMPr
      iunfold rsbRecPreMQPr
      rw [hmdI]
      iframe HmtJb HwrJ HlsJ HspJ HwRegJ HprJ
      iexists (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))), iprop(True), (Hk0 γB)
      iframe HnBS HnSC Hop1 HcrJ HoPJ
      iexists js
      iframe Hheld
      iexists J
      iframe HpQ Hcont
      iintro %D0 #Hra %ht
      iapply HrenS $$ %D0 Hra %ht
  try dsimp only at *
  (try wp_auto)
  icases Hr with (⟨⟨%Herr, %Hsn, %Hbe'⟩, Hst, Hown, Hrt, HslE, HRh⟩ |
    ⟨⟨%Herr, %Hsn, %Hbe'⟩, Hpe, Hst, Hown, Hrt, HslE, HRh⟩ |
    ⟨%Herr, %p, Hpp, Hsn, Hr⟩)
  · -- recoverSnapshot returned an error: close backend and return error
    subst Hbe'
    cases err' with
    | nil => exact absurd rfl Herr
    | ok ei =>
    (try wp_auto)
    icases HRh with ⟨Hoh, HoR, -, HslN, -⟩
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
    ihave #Hcr := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg))
      (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) iprop(True) b
      (Pr := Pr0 (γ0.withPh (futPhys π0 γB))) (Hk := Hk0 γB)
    wp_apply (hClose γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
        (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) iprop(True)
        (Pr0 (γ0.withPh (futPhys π0 γB))) (Hk0 γB) b iprop(True) iprop(True) (md0.at io).tagOf)
      $$ [Hop1] as %ec -
    · iframe HnBS HnSC Hop1 Hcr
    (try wp_auto)
    iapply HΦ
    ileft
    ipureintro
    intro h; cases h
  · -- Empty snaps arm (`sn = null`, `be' = rsbBe b`)
    subst Herr Hsn Hbe'
    (try wp_auto)
    imod boot_end (Rw := TRow.triv) γA (Lk := Lk) $$ HinvA Hbtok with #HbtEnd
    icases HRh with ⟨Hoh, HoR, ⟨Hpath, HKp⟩, HslN, HRk⟩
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
      iexists _, γA, cil, bootKB γB b gx (storage.openLimit cfg), io, Hk0
      iframe «$r0»
      isplitr; · ipureintro; exact ⟨rfl, hbeE.1, hbeE.2, ⟨hm0, rfl⟩, rfl⟩
      isplitr; · ipureintro; exact hHk0
      isplitl [Hwb2]; · iunfold backend.wbTok; iexact Hwb2
      ihave Hpath := openOutM_congrR rfl rfl rfl rfl (Qo' := QcS) (by funext _; simp_all) rfl rfl (γ := γB) (P := bootP (storage.openLimit cfg))
        (W := fun _ => mvcc.api.mvccW gx)
        (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
        (P' := (bootKB γB b gx (storage.openLimit cfg)).P)
        (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
        (Pk' := fun γB' => batchLockInv γA (metaTMR cl γA.ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
        (Pr' := fun _ => Pr0 γA) (Hk' := fun _ => Hk0 γB) $$ Hpath
      isplitl [Hst Happ Hown Hrt HwReg Hpath]
      · iunfold bootBackendRowsRX
        iframe Happ Hown Hrt HwReg HisCI0 HbtEnd HhkAt Hbfile HinvA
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
        · iunfold bootMetaAtRT0
          isplitr
          · ipureintro; first | exact Hbq | rfl
          first | iexact HrtAx | (imodintro; first | iexact HrtAx | (iExactEq HrtAx; rfl))
        isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
        isplitr; · iexact HmSA
        isplitr
        · ipureintro
          exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩
        iExactEq Hpath; rfl
      · iunfold bootBackendNewInM
        isplitr [HnCk]
        rotate_left
        · rw [bootKB_P_eq]; iExactEq HnCk; rfl
        iunfold backend.newPostKMIn
        rw [bootKB_P_eq]
        iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk
        iunfold bootLeft; iframe HwbL HoAB
    · ihave #HmSz := backend.metricsInv_of_isBackend γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
        (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) b
        (Pr0 (γ0.withPh (futPhys π0 γB))) $$ HnB
      wp_apply (hSize b) $$ [$Hbpkg $HmSz] as %s1 -
      wp_apply (hSIU γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
        (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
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
      ihave #HmV := bootMetaAt_gate γA γB (bootP (storage.openLimit cfg)) b _
        ⟨γA.m0.1, m0.1, W64 0, false⟩ ⟨rfl, Or.inr rfl⟩ (Lk := Lk) $$ HinvA []
      · iunfold bootMetaAt
        isplitr; · ipureintro; rfl
        iexact Hmeta
      iunfold isMetaBackend at HmV
      icases HmV with ⟨%bi, %Hbi, #HRTx⟩
      cases Hbi
      wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
      wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta γA.m0)
          iprop(metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b ∗ applyThread γA ⟨γA.m0.1, m0.1, W64 0, false⟩))
        $$ [$Hschpkg $Hzlg $Hrtx $Hslot $Hst] as %ev ⟨Hslot, Hst⟩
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
        ihave #Hcr2 := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg))
          (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) iprop(True) b
          (Pr := Pr0 (γ0.withPh (futPhys π0 γB))) (Hk := Hk0 γB)
        wp_apply (hClose γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
          (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) iprop(True)
          (Pr0 (γ0.withPh (futPhys π0 γB))) (Hk0 γB) b iprop(True) iprop(True) (md0.at io).tagOf) $$ [Hop1] as %ec2 -
        · iframe HnBS HnSC Hop1 Hcr2
        (try wp_auto)
        iapply HΦ
        ileft
        ipureintro; intro h; cases h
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
        iexists _, γA, cil, bootKB γB b gx (storage.openLimit cfg), io, Hk0
        iframe «$r0»
        isplitr; · ipureintro; exact ⟨rfl, hbeE.1, hbeE.2, ⟨hm0, rfl⟩, rfl⟩
        isplitr; · ipureintro; exact hHk0
        isplitl [Hwb2]; · iunfold backend.wbTok; iexact Hwb2
        ihave Hpath := openOutM_congrR rfl rfl rfl rfl (Qo' := Qc0) (by funext _; simp_all) rfl rfl (γ := γB) (P := bootP (storage.openLimit cfg))
          (W := fun _ => mvcc.api.mvccW gx)
          (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
          (P' := (bootKB γB b gx (storage.openLimit cfg)).P)
          (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
          (Pk' := fun γB' => batchLockInv γA (metaTMR cl γA.ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
          (Pr' := fun _ => Pr0 γA) (Hk' := fun _ => Hk0 γB) $$ Hpath
        isplitl [Hst Happ Hown Hrt HwReg Hpath]
        · iunfold bootBackendRowsRX
          iframe Happ Hown Hrt HwReg HisCI0 HbtEnd HhkAt Hbfile HinvA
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
          · iunfold bootMetaAtRT0
            isplitr
            · ipureintro; first | exact Hbq | rfl
            first | iexact HrtAx | (imodintro; first | iexact HrtAx | (iExactEq HrtAx; rfl))
          isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
          isplitr; · iexact HmSA
          isplitr
          · ipureintro
            exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩
          iExactEq Hpath; rfl
        · iunfold bootBackendNewInM
          isplitr [HnCk]
          rotate_left
          · rw [bootKB_P_eq]; iExactEq HnCk; rfl
          iunfold backend.newPostKMIn
          rw [bootKB_P_eq]
          iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk
          iunfold bootLeft; iframe HwbL HoAB
  · -- Non-empty snaps arm (`p`, `Hpp`, `Hsn`)
    subst Herr
    (try wp_auto)
    icases Hr with (⟨⟨%hle, %Hbe'⟩, Hst, Hown, Hrt, HslE, HRh⟩ | Hr)
    · -- Skip recovery
      subst Hbe'
      imod boot_end (Rw := TRow.triv) γA (Lk := Lk) $$ HinvA Hbtok with #HbtEnd
      icases HRh with ⟨Hoh, HoR, ⟨Hpath, HKp⟩, HslN, HRk⟩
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
        iexists _, γA, cil, bootKB γB b gx (storage.openLimit cfg), D
        iframe «$r0» Hsn
        isplitr; · ipureintro; exact ⟨hbeE.1, hbeE.2, hm0, rfl⟩
        isplitl [Hwb2]; · iunfold backend.wbTok; iexact Hwb2
        ileft
        iframe HRk HKp
        isplitr; · ipureintro; exact ⟨hle, rfl, rfl⟩
        iexists io, Hk0
        isplitr; · ipureintro; exact hHk0
        ihave Hpath := openOutM_congrR rfl rfl rfl rfl (Qo' := QcS) (by funext _; simp_all) rfl rfl (γ := γB) (P := bootP (storage.openLimit cfg))
          (W := fun _ => mvcc.api.mvccW gx)
          (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
          (P' := (bootKB γB b gx (storage.openLimit cfg)).P)
          (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
          (Pk' := fun γB' => batchLockInv γA (metaTMR cl γA.ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
          (Pr' := fun _ => Pr0 γA) (Hk' := fun _ => Hk0 γB) $$ Hpath
        isplitl [Hst Happ Hown Hrt HwReg Hpath]
        · iunfold bootBackendRowsRX
          iframe Happ Hown Hrt HwReg HisCI0 HbtEnd HhkAt Hbfile HinvA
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
          · iunfold bootMetaAtRT0
            isplitr
            · ipureintro; first | exact Hbq | rfl
            first | iexact HrtAx | (imodintro; first | iexact HrtAx | (iExactEq HrtAx; rfl))
          isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
          isplitr; · iexact HmSA
          isplitr
          · ipureintro
            exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩
          iExactEq Hpath; rfl
        · iunfold bootBackendNewInM
          isplitr [HnCk]
          rotate_left
          · rw [bootKB_P_eq]; iExactEq HnCk; rfl
          iunfold backend.newPostKMIn
          rw [bootKB_P_eq]
          iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk
          iunfold bootLeft; iframe HwbL HoAB
      · ihave #HmSz := backend.metricsInv_of_isBackend γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
          (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) b
          (Pr0 (γ0.withPh (futPhys π0 γB))) $$ HnB
        wp_apply (hSize b) $$ [$Hbpkg $HmSz] as %s1 -
        wp_apply (hSIU γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
          (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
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
        ihave #HmV := bootMetaAt_gate γA γB (bootP (storage.openLimit cfg)) b _
          ⟨γA.m0.1, m0.1, W64 0, false⟩ ⟨rfl, Or.inr rfl⟩ (Lk := Lk) $$ HinvA []
        · iunfold bootMetaAt
          isplitr; · ipureintro; rfl
          iexact Hmeta
        iunfold isMetaBackend at HmV
        icases HmV with ⟨%bi, %Hbi, #HRTx⟩
        cases Hbi
        wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
        wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta γA.m0)
            iprop(metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b ∗ applyThread γA ⟨γA.m0.1, m0.1, W64 0, false⟩))
          $$ [$Hschpkg $Hzlg $Hrtx $Hslot $Hst] as %ev ⟨Hslot, Hst⟩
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
          ihave #Hcr2 := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg))
            (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
            (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) iprop(True) b
            (Pr := Pr0 (γ0.withPh (futPhys π0 γB))) (Hk := Hk0 γB)
          wp_apply (hClose γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
            (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
            (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) iprop(True)
            (Pr0 (γ0.withPh (futPhys π0 γB))) (Hk0 γB) b iprop(True) iprop(True) (md0.at io).tagOf) $$ [Hop1] as %ec2 -
          · iframe HnBS HnSC Hop1 Hcr2
          (try wp_auto)
          iapply HΦ
          ileft
          ipureintro; intro h; cases h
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
          iexists _, γA, cil, bootKB γB b gx (storage.openLimit cfg), D
          iframe «$r0» Hsn
          isplitr; · ipureintro; exact ⟨hbeE.1, hbeE.2, hm0, rfl⟩
          isplitl [Hwb2]; · iunfold backend.wbTok; iexact Hwb2
          ileft
          iframe HRk HKp
          isplitr; · ipureintro; exact ⟨hle, rfl, rfl⟩
          iexists io, Hk0
          isplitr; · ipureintro; exact hHk0
          ihave Hpath := openOutM_congrR rfl rfl rfl rfl (Qo' := Qc0) (by funext _; simp_all) rfl rfl (γ := γB) (P := bootP (storage.openLimit cfg))
            (W := fun _ => mvcc.api.mvccW gx)
            (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
              (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
            (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
            (P' := (bootKB γB b gx (storage.openLimit cfg)).P)
            (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
            (Pk' := fun γB' => batchLockInv γA (metaTMR cl γA.ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
            (Pr' := fun _ => Pr0 γA) (Hk' := fun _ => Hk0 γB) $$ Hpath
          isplitl [Hst Happ Hown Hrt HwReg Hpath]
          · iunfold bootBackendRowsRX
            iframe Happ Hown Hrt HwReg HisCI0 HbtEnd HhkAt Hbfile HinvA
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
            · iunfold bootMetaAtRT0
              isplitr
              · ipureintro; first | exact Hbq | rfl
              first | iexact HrtAx | (imodintro; first | iexact HrtAx | (iExactEq HrtAx; rfl))
            isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
            isplitr; · iexact HmSA
            isplitr
            · ipureintro
              exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩
            iExactEq Hpath; rfl
          · iunfold bootBackendNewInM
            isplitr [HnCk]
            rotate_left
            · rw [bootKB_P_eq]; iExactEq HnCk; rfl
            iunfold backend.newPostKMIn
            rw [bootKB_P_eq]
            iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk
            iunfold bootLeft; iframe HwbL HoAB
    · -- Recovery branch (`uint.Z m0.1 < uint.Z p.1`)
      icases Hr with ⟨%hlt, %πJ, %Dj, %WJ, %γdJ, %RJ, %KJ, %bm1, %Qc1, %Qo1, %Qr1, %Ir1, %Qm1, %PrJ, %HkJ,
        %hrec, -, HKJ, -, %is, %b2, %γB2, %i1, %Hbe', Hst, #Hregd, Hown, Hrt, HrN, #HhkN, HpathN, HRJ, #HbfN, Hren⟩
      obtain ⟨hπJ1, hmJ, hπJm, hπJrk, hπJbP, hπJrs, ⟨gxJ, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, hIr1, hQm1, rfl, hHkJ⟩ := hrec
      subst hIr1 hQm1 Hbe'
      icases HKJ with ⟨HwReg2, #HprN⟩
      let γA2 := γA.withPh (futPhys πJ γB2)
      ihave #HinvA2 : inv applyN (consInv (GF := GF) γA2 TRow.triv Lk) $$ []
      · rw [show consInv (GF := GF) γA2 TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
      ihave #HesPkgV4 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
      · iPkgInit
      ihave #HmSA2 := bootstrapBackend.metaSnap.rowsAt hMS cl γA2 hγrd Lk $$ [$HinvA2 $HesPkgV4]
      iunfold applyThread at Hst
      icases Hst with ⟨Hst, Hcu⟩
      rw [show bootTok (GF := GF) γA = bootTok γA2 from rfl]
      imod boot_mint (Rw := TRow.triv) γA2 (Lk := Lk) $$ HinvA2 Hbtok Hcu with ⟨Hbtok, Hcu, #Hbi2⟩
      imod boot_end (Rw := TRow.triv) γA2 (Lk := Lk) $$ HinvA2 Hbtok with #HbtEnd2
      have hγA2m : γA2.m0 = (p.1, metaTermOf Dj) := hπJm
      have hγA2m1 : γA2.m0.1 = p.1 := hπJ1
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
      ihave Hst : applyThread (GF := GF) γA2 ⟨if beE then πJ.m0.1 else W64 0, γA2.m0.1, W64 0, false⟩ $$ [Hst Hcu]
      · iunfold applyThread; iframe Hst Hcu
      iunfold recSnapNewMPrIn at HrN
      icases HrN with ⟨HrN, #HbmN, HnCk2⟩
      iunfold backend.newPostKMIn at HrN
      icases HrN with ⟨#HnBS2, #HnSC2, ⟨Ho2, Hwb2a⟩, HnV2, HnH2, HnRB2, HnRd2, HnDl2, HnFk2, HnSr2, HnTok2, HnOk2⟩
      ihave #HnB2 := backend.isBackendS_isBackend _ _ _ _ _ _ _ (Pr1 γA2) $$ HnBS2
      ihave #HrtA2 := hRT0 γA2 TRow.triv Lk $$ [$HinvA2 $HesPkgV4]
      have hHrtA2P : ciKeys (bootP (storage.openLimit cfg)) ∧ γA2.ph.hkc = γB2.hkc ∧ γA2.ph.rs = γA2.ci.rs :=
        ⟨hciK, rfl, hπJrs⟩
      ihave #HrtA2 := HrtA2 $$ %γB2 %(bootP (storage.openLimit cfg)) %hHrtA2P HnB2
      ihave #HrtA2x := HrtA2
      iunfold bootMetaAtRT0 at HrtA2x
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
        iexists _, γA2, cil, bootKB γB2 b2 gxJ (storage.openLimit cfg), Dj
        iframe «$r0» Hsn
        isplitr; · ipureintro; exact ⟨hbeE.1, hbeE.2, by rw [hγA2m]; exact hmJ, hπJrk.symm⟩
        isplitl [Hwb1N]; · iunfold backend.wbTok; iexact Hwb1N
        iright
        iframe HRJ Hren
        isplitr; · ipureintro; exact ⟨hlt, hγA2m⟩
        iexists HkJ, is, i1
        isplitr; · ipureintro; exact hHkJ
        ihave HpathN := openOutM_congrR rfl rfl rfl rfl rfl rfl rfl (γ := γB2) (P := bootP (storage.openLimit cfg))
          (W := fun _ => mvcc.api.mvccW gxJ)
          (Pk := fun γB => batchLockInv (γA.withPh (futPhys πJ γB))
            (metaTMR cl (futPhys πJ γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          (γ' := (bootKB γB2 b2 gxJ (storage.openLimit cfg)).γB)
          (P' := (bootKB γB2 b2 gxJ (storage.openLimit cfg)).P)
          (W' := fun _ => mvcc.api.mvccW (bootKB γB2 b2 gxJ (storage.openLimit cfg)).gx)
          (Pk' := fun γB' => batchLockInv γA2 (metaTMR cl γA2.ph γB' (bootKB γB2 b2 gxJ (storage.openLimit cfg)).P (Ir γB') (Q γB')))
          (Pr' := fun _ => Pr1 γA2) (Hk' := fun _ => HkJ γB2) $$ HpathN
        isplitl [Hst Happ Hown Hrt HwReg2 HpathN]
        · iunfold bootBackendRowsRX
          iframe Happ Hown Hrt HpathN HbtEnd2 HinvA2
          isplitr; · ipureintro; rfl
          isplitr; · iexact HisCI0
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
          · iunfold bootMetaAtRT0
            isplitr
            · ipureintro; first | exact HbqN | rfl
            first | iexact HrtA2x | (imodintro; first | iexact HrtA2x | (iExactEq HrtA2x; rfl))
          isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hπJbP, hγrd⟩
          isplitr; · iexact HmSA2
          isplitr
          · ipureintro
            exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩
          iframe HhkN HwReg2 HbfN
        · iunfold bootBackendNewInM
          isplitr [HnCk2]
          rotate_left
          · rw [bootKB_P_eq]; iExactEq HnCk2; rfl
          iunfold backend.newPostKMIn
          rw [bootKB_P_eq]
          iframe HnBS2 HnSC2 HnV2 HnH2 HnRB2 HnRd2 HnDl2 HnFk2 HnSr2 HnTok2 HnOk2
          iunfold bootLeft; iframe HwbL2 HoAB
      · ihave #HmSz := backend.metricsInv_of_isBackend γB2 (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gxJ)
          (batchLockInv γA2 (metaTMR cl (futPhys πJ γB2) γB2 (bootP (storage.openLimit cfg)) (Ir γB2) (Q γB2))) b2
          (Pr1 γA2) $$ HnB2
        wp_apply (hSize b2) $$ [$Hbpkg $HmSz] as %s1 -
        wp_apply (hSIU γB2 (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gxJ)
          (batchLockInv γA2 (metaTMR cl (futPhys πJ γB2) γB2 (bootP (storage.openLimit cfg)) (Ir γB2) (Q γB2)))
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
        ihave #HmV := bootMetaAt_gate γA2 γB2 (bootP (storage.openLimit cfg)) b2 _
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
            iprop(metaSlot (GF := GF) γB2 (bootP (storage.openLimit cfg)) b2 ∗ applyThread γA2 ⟨πJ.m0.1, γA2.m0.1, W64 0, false⟩))
          $$ [$Hschpkg $Hzlg $Hrtx $Hslot2 $Hst] as %ev ⟨Hslot2, Hst⟩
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
          ihave #Hcr2 := backend.commitReq_true (GF := GF) γB2 (bootP (storage.openLimit cfg))
            (batchLockInv γA2 (metaTMR cl (futPhys πJ γB2) γB2 (bootP (storage.openLimit cfg)) (Ir γB2) (Q γB2)))
            (batchLockInv γA2 (metaTMR cl (futPhys πJ γB2) γB2 (bootP (storage.openLimit cfg)) (Ir γB2) (Q γB2)))
            iprop(True) b2 (Pr := Pr1 γA2) (Hk := HkJ γB2)
          wp_apply (hClose γB2 (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gxJ)
            (batchLockInv γA2 (metaTMR cl (futPhys πJ γB2) γB2 (bootP (storage.openLimit cfg)) (Ir γB2) (Q γB2)))
            (batchLockInv γA2 (metaTMR cl (futPhys πJ γB2) γB2 (bootP (storage.openLimit cfg)) (Ir γB2) (Q γB2)))
            iprop(True) (Pr1 γA2) (HkJ γB2) b2 iprop(True) iprop(True) ((bmJ p.1 Dj is).at i1).tagOf) $$ [Hop1] as %ec2 -
          · iframe HnBS2 HnSC2 Hop1 Hcr2
          (try wp_auto)
          iapply HΦ
          ileft
          ipureintro; intro h; cases h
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
          iexists _, γA2, cil, bootKB γB2 b2 gxJ (storage.openLimit cfg), Dj
          iframe «$r0» Hsn
          isplitr; · ipureintro; exact ⟨hbeE.1, hbeE.2, by rw [hγA2m]; exact hmJ, hπJrk.symm⟩
          isplitl [Hwb1N]; · iunfold backend.wbTok; iexact Hwb1N
          iright
          iframe HRJ Hren
          isplitr; · ipureintro; exact ⟨hlt, hγA2m⟩
          iexists HkJ, is, i1
          isplitr; · ipureintro; exact hHkJ
          ihave HpathN := openOutM_congrR rfl rfl rfl rfl rfl rfl rfl (γ := γB2) (P := bootP (storage.openLimit cfg))
            (W := fun _ => mvcc.api.mvccW gxJ)
            (Pk := fun γB => batchLockInv (γA.withPh (futPhys πJ γB))
              (metaTMR cl (futPhys πJ γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
            (γ' := (bootKB γB2 b2 gxJ (storage.openLimit cfg)).γB)
            (P' := (bootKB γB2 b2 gxJ (storage.openLimit cfg)).P)
            (W' := fun _ => mvcc.api.mvccW (bootKB γB2 b2 gxJ (storage.openLimit cfg)).gx)
            (Pk' := fun γB' => batchLockInv γA2 (metaTMR cl γA2.ph γB' (bootKB γB2 b2 gxJ (storage.openLimit cfg)).P (Ir γB') (Q γB')))
            (Pr' := fun _ => Pr1 γA2) (Hk' := fun _ => HkJ γB2) $$ HpathN
          isplitl [Hst Happ Hown Hrt HwReg2 HpathN]
          · iunfold bootBackendRowsRX
            iframe Happ Hown Hrt HpathN HbtEnd2 HinvA2
            isplitr; · ipureintro; rfl
            isplitr; · iexact HisCI0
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
            · iunfold bootMetaAtRT0
              isplitr
              · ipureintro; first | exact HbqN | rfl
              first | iexact HrtA2x | (imodintro; first | iexact HrtA2x | (iExactEq HrtA2x; rfl))
            isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hπJbP, hγrd⟩
            isplitr; · iexact HmSA2
            isplitr
            · ipureintro
              exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩
            iframe HhkN HwReg2 HbfN
          · iunfold bootBackendNewInM
            isplitr [HnCk2]
            rotate_left
            · rw [bootKB_P_eq]; iExactEq HnCk2; rfl
            iunfold backend.newPostKMIn
            rw [bootKB_P_eq]
            iframe HnBS2 HnSC2 HnV2 HnH2 HnRB2 HnRd2 HnDl2 HnFk2 HnSr2 HnTok2 HnOk2
            iunfold bootLeft; iframe HwbL2 HoAB

end proofs

end EtcdGrove
end Perennial
