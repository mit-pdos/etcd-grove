/- Lean-first (no Rocq counterpart).

**W06 C2/3 data side: `dataR.bootstrapBackend.spec` at the born store (`X04.restart_backend`)**
(I-B, I-S, I-W, I-F; 2026-12-13; codex-1 #92 7679359049).

Linking tier:
* `storage.wp_OpenBackendIn` and `storage.wp_RecoverSnapshotBackendPrIn`: link the `rbOwnIn`-preserving
  backend/storage open chain (`newBackend.wp_proofIn` → `New.wp_proofIn` → `storage.newBackend.wp_proofIn` →
  `OpenBackend.wp_proofIn` → `OpenSnapshotBackend.wp_proofIn` → `RecoverSnapshotBackend.wp_proofPrIn`).
* `wp_bootstrapBackendVse`: links `bootstrapBackend.wp_proofVse` + `recoverSnapshot.wp_proofVse` +
  `metaSnap_rdTrue` + `wp_OpenBackendIn` + `wp_RecoverSnapshotBackendPrIn` at `rd = true`.
* `dataR.bootstrapBackend_holdsB`: proves `dataR.bootstrapBackend.spec` over `bootstrapBackend.specVse`,
  `existHalfIff.law`, `bornRestartBootOpenLaw`, `bornRestartMetaRT0Law`, and `BornRestartRecData`:
  - Entry (`bornRestartEntry`): opens `dataStoreB` at `BornPh.rest none none`, uses `bootClosed` (`3 ≤ n`)
    to get `d.db = some D0`, calls `restCB_facts` BEFORE `restCB_lend` for `dbCertS`, reads `optLb WLb d.prov`,
    proves `D0 ≠ ∅` (works even at index 0) and all image facts via `dbCertS_restartImgFacts`.
  - `fileutil.Exist`: `bornExistHalf_true` produces `XE b = ⌜b = true⌝`, spent at `X04.w06_vse`.
  - First open (`OpenBackend`): reuses `bornOpenGlue_holds` at `isRestart = true` with `dataOpen0KC`.
  - Empty-snaps arm: eliminated by `PostEmpty := False` (`X04.w06_vse`).
  - Kept arm (`p.1 ≤ m0.1`): completely discharged (`bornROpen_runName_closed`, `bootBackendNewIn_of_newPostKMIn`,
    `SDK` via `monoNatLbOwn γf`, `dbCertS_restartImgFacts`, `ownSnapCC` → `snapOptCC` + `recoveredSnapShape`,
    `D0 ≠ ∅` → `bk.beExist' = true`).
  - Recovery arm (`m0.1 < p.1`): takes `p.1` via `bornRestartTake` (`bornROpen_runName_closed` + `bornRun_tkSaved`
    + `bornTakeAtCeiling`), gets `Dj`, `snapHeldQ`, `□ img L p.1 Dj`, `metaIs`, `srvCIPair`, delegates rename +
    reopen + provenance to `BornRestartRecData`, and derives all image facts for `Dj` via `dbCertS_restartImgFacts`.
* `X04.restart_backend`: instantiates `dataR.bootstrapBackend_holdsB` at the member (`member c d bl i (pinInputs a)`,
  `seamWI`, `seamDM`) over `X04.w06_vse` (`hS : restartScanRec.law`, `hF : restartFloorBound.law`), `hBootOpen`,
  `hMetaRT0`, and `hRec`, producing the exact `hBackend` hypothesis of `X04.restart_after_snapshot`.
* `X04.restart_after_backend`: plugs `X04.restart_backend` directly into `X04.restart_after_snapshot` to yield
  `imgRestart.law`. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornRestartBackend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.W06VseLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartSnapshotLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealWalkLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootstrapBackendVse
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.newBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.New
public import Proof.go_etcd_io.etcd.server.v3.storage.newBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.RecoverSnapshotBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-! ### Part 1: Linked `rbOwnIn`-preserving backend/storage/VSE stack -/

section linkedStack
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [HasExt reflectExt] [HasExt idIssueExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

theorem backend.wp_newBackendIn :
    backend.newBackend.specIn (GF := GF) (hG := hG) :=
  backend.newBackend.wp_proofIn backend.wp_newBoltLoggerZap backend.BackendConfig.wp_mmapSize
    zap.wp_NewNop zap.wp_String zap.wp_Error zap.Logger.wp_Panic backend.wp_newBatchTxBuffered
    backend.backend.wp_run bbolt.wp_Open

theorem backend.wp_NewIn :
    backend.New.specIn (GF := GF) (hG := hG) :=
  backend.New.wp_proofIn backend.wp_newBackendIn

theorem storage.wp_newBackendIn :
    storage.newBackend.specIn (GF := GF) (hG := hG) :=
  storage.newBackend.wp_proofIn backend.wp_DefaultBackendConfig config.ServerConfig.wp_BackendPath
    zap.Logger.wp_Info zap.wp_Int' zap.wp_Duration backend.wp_NewIn

theorem storage.wp_OpenBackendIn :
    storage.OpenBackend.specIn (GF := GF) (hG := hG) :=
  storage.OpenBackend.wp_proofIn config.ServerConfig.wp_BackendPath _root_.Perennial.time.wp_Now
    _root_.Perennial.time.wp_Since _root_.Perennial.time.wp_After zap.wp_String zap.wp_Duration
    zap.Logger.wp_Info storage.wp_newBackendIn

theorem storage.wp_OpenSnapshotBackendIn :
    storage.OpenSnapshotBackend.specIn (GF := GF) (hG := hG) :=
  storage.OpenSnapshotBackend.wp_proofIn raftpb.SnapshotMetadata.wp_GetIndexCC
    snap.Snapshotter.wp_DBFilePath fmt.wp_Errorf os.wp_Rename config.ServerConfig.wp_BackendPath
    filepath.wp_Dir storage.wp_syncDir storage.wp_OpenBackendIn

theorem storage.wp_RecoverSnapshotBackendPrIn :
    storage.RecoverSnapshotBackend.specPrIn (GF := GF) (hG := hG) :=
  storage.RecoverSnapshotBackend.wp_proofPrIn schema.wp_ReadConsistentIndex
    raftpb.SnapshotMetadata.wp_GetIndexCC zap.wp_Uint64 zap.Logger.wp_Info backend.backend.wp_Close
    config.ServerConfig.wp_SnapDir snap.wp_New storage.wp_OpenSnapshotBackendIn

/-- Linked `bootstrapBackend.specVse` at `rd = true` over any abstract `wal.ValidSnapshotEntries.specVse`. -/
theorem wp_bootstrapBackendVse (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WPre WPost PostEmpty : IProp GF) (PostPair : w64 × w64 → IProp GF) (Tk : w64 → IProp GF)
    (XE : Bool → IProp GF)
    (hVSE : wal.ValidSnapshotEntries.specVse (GF := GF) (hG := hG) cfg (fun b => iprop(WPre ∗ XE b))
      WPost PostEmpty PostPair Tk) :
    bootstrapBackend.specVse (GF := GF) (hG := hG) cfg WPre WPost PostEmpty PostPair Tk XE true := by
  intro _ _
  have hMS : bootstrapBackend.metaSnap.lawAt (GF := GF) true :=
    bootstrapBackend.metaSnap_rdTrue backend.backend.wp_ReadTx backend.readTx.wp_RLock
      backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
      (backend.readTx.UnsafeRange.wp_proofBL backend.baseReadTx.wp_UnsafeRange) schema.bucket.wp_ID
      schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
  have hRS : recoverSnapshot.specVse (GF := GF) (hG := hG) cfg (fun b => iprop(WPre ∗ XE b))
      WPost PostEmpty PostPair Tk :=
    recoverSnapshot.wp_proofVse cfg (fun b => iprop(WPre ∗ XE b)) WPost PostEmpty PostPair Tk
      config.ServerConfig.wp_WALDir hVSE wp_newestSnapshotEntry
      (fun [_] => go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.wp_proof)
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.wp_proof
      proto.CloneWalCs.wp_proof_linked raftpb.SnapshotMetadata.wp_GetIndexCC
      proto.SizeSnapshot.wp_proof_linked raftpb.ConfState.wp_String zap.wp_Uint64 zap.wp_Int'
      zap.wp_String zap.Logger.wp_Info storage.wp_RecoverSnapshotBackendPrIn
      consistentIndex.wp_SetBackend consistentIndex.wp_ConsistentIndex
  exact bootstrapBackend.wp_proofVse cfg WPre WPost PostEmpty PostPair Tk XE true
    config.ServerConfig.wp_BackendPath wp_NewConsistentIndex storage.wp_NewBackendHooks
    storage.wp_OpenBackendIn consistentIndex.wp_SetBackend backend.backend.wp_BatchTx
    schema.wp_CreateMetaBucket consistentIndex.wp_ConsistentIndex zap.Logger.wp_Info zap.wp_Uint64
    storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_UnsafeSave
    backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID
    schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket mvcc.api.mvccApi_mvccW_alloc_law_holds
    hMS hRS backend.backend.wp_Size backend.backend.wp_SizeInUse go_humanize.wp_Bytes zap.wp_Int64
    zap.wp_String schema.wp_Validate zap.Logger.wp_Error zap.wp_Error backend.backend.wp_Close
    wp_syncBackendDir

end linkedStack

/-! ### Part 2: Generic `dataR.bootstrapBackend_holdsB` over `bootstrapBackend.specVse` -/

namespace etcd_dist
namespace Skel

open Perennial.EtcdGrove.Robust (atCtxD dataBkPath SDK)

section holdsB
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-S, I-W, I-F. `dataR.bootstrapBackend.spec` at the born data store (`restartDMB`),
proved over `bootstrapBackend.specVse`, `existHalfIff.law`, `bornRestartBootOpenLaw`,
`bornRestartMetaRT0Law`, and `BornRestartRecData`. -/
theorem dataR.bootstrapBackend_holdsB
    (R : ImgR GF) (W : RestartWI GF) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop)
    (WLb : GooseLocalGS GF → GName → Nat → IProp GF)
    [∀ L γf j, Timeless (WLb L γf j)]
    (γ0 γ : SrvRaft) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (rd : Bool)
    (hdd : c.dd = cfg.DataDir') (hwne : cfg.DedicatedWALDir' ≠ [])
    (hγ : c.γ.cl = γ.cl ∧ c.γ.boot = γ.boot ∧ c.γ.mt = γ.mt)
    (hSD : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γd γf j, R.SD (atCtxD L) γd γf j = SDK (bkImage.srvSnapSd c.γsd γf) j)
    (hWLb : ∀ γf j, R.WLb (atCtxD L) γf j = WLb L γf j)
    (hImgOn : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ∀ j D, img L j D ⊢ srvImageOn c.γ j D)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C)
    (hso : storage.snapOpensOk)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ThreadBoundLe GF (2 ^ 29))
    (hR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ReceiptBoundLe GF (2 ^ 60))
    (hSpecVse : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γw γd γf,
        EtcdGrove.bootstrapBackend.specVse (GF := GF) cfg
          iprop(W.sdAt γw γd γf ∗ R.CodeW (atCtxD L) γw γf)
          (R.CodeW (atCtxD L) γw γf)
          iprop(False)
          (fun s => iprop(□ (W.newestR γw s ∨ W.tornR γw)))
          (fun j => iprop(SDK (bkImage.srvSnapSd c.γsd γf) (uint.nat j) ∨ snapSaved c.γsd j))
          (fun b => iprop(⌜b = true⌝)) rd)
    (hEx : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      EtcdGrove.bootstrapBackend.existHalfIff.law (GF := GF))
    (hBootOpen : bornRestartBootOpenLaw c L cfg)
    (hMetaRT0 : bornRestartMetaRT0Law L cfg γ.cl rd)
    (hRec : ∀ γd γf, BornRestartRecData c img eqD L cfg γd γf (WLb L γf)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
      dataStoreB c img eqD L g γd γf (WLb L γf) ∗ □ bootClosed g.γb ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
      (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ snapHB c L g ss)
    dataR.bootstrapBackend.spec R W (restartDMB c img eqD WLb γ0 L) cfg γ S rd := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  haveI := hT
  haveI := hR
  dsimp only
  intro ρo N γw γd γf Lk Ir hwb
  iintro %Φ ⟨#Hpkg, #Hz, %hcfg, Hfg, #Hvoff, #Htp, %hPin, #Hsrl, #Hkv, Hlc, HS, Hcw, HsdAt, HLB, #HIr⟩ HΦ
  icases HS with ⟨%g, %ss, #Hs, #HclB, Hv, ⟨%pv, Hpc⟩, Hsnap⟩
  obtain ⟨r, odb⟩ := pv
  iunfold snapHB at Hsnap
  icases Hsnap with ⟨%R0, %q, #HpR, Hq, -⟩
  ihave #Hs' := Hs
  iunfold dataStoreB at Hs'
  icases Hs' with ⟨-, ⟨%hg, %hfs, %hfit⟩, #Hh⟩
  iunfold dataHandB at Hh
  icases Hh with ⟨#Hrest, -⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, #Hab, -, %R', %M0, #HpR', -, #Hsi, -⟩
  ihave %eR := dataPin_agreeB g.γR R' R0 $$ HpR' HpR
  subst R'
  obtain ⟨cf, hcf⟩ := hfs
  haveI hneF : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne
    rw [hS] at h1
    exact h1
  have hlen : cfg.DataDir'.length < 2 ^ 60 := by rw [← hdd]; have := hfit.1; omega
  have hnf : cfg.UnsafeNoFsync' = false := hcfg.2.2.2.2.2.2.1
  -- Split the 6 credits: 3 for first open (`bornOpenGlue_holds`), 3 for kept/recovery arm
  icases (lc_split (n := 3) (m := 3)).1 $$ Hlc with ⟨HlcO, HlcR⟩
  icases (lc_split (n := 1) (m := 2)).1 $$ HlcR with ⟨Hlc1, HlcR2⟩
  icases (lc_split (n := 1) (m := 1)).1 $$ HlcR2 with ⟨Hlc2, Hlc3⟩
  -- Entry: open `dataStoreB` at `rest none none` with `bootClosed`, get `D0`, `dbCertS`, `optLb`
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod bornRestartEntry c img eqD L g γd γf (WLb L γf) R0 q r odb
    $$ Hnc Hs HclB Hv Hpc HpR Hq with ⟨Hnc, %js, %hs, %D0, ⟨%hfile, %hname, %hodb⟩, Hpc, #Hcert0, #HprovLb, #HpS, Hdbc, Hcp, Hv⟩
  subst hodb
  imod dbCertS_restartImgFacts c.γ γ ρo hγ.1 hγ.2.1 hγ.2.2 hPin r D0 $$ Hsrl Hkv Hcert0
    with ⟨#Hdb0, %A0, %u0, %hImg0, #HLb0, #Hmv0, #Hpair0, #Hconf0⟩
  obtain ⟨hD0ne, hm0, hLen0, hRest0, hSt0, hClm0, hAtP0, hAtV0, hCvl0, hCio0, hPurl0⟩ := hImg0
  imod token_alloc (GF := GF) with ⟨%γo, Ho⟩
  imod mono_nat_own_alloc (GF := GF) (uint.nat (metaIdx D0)) with ⟨%γc, Hcap, -⟩
  let Out : Data → IProp GF := fun D => monoNatLbOwn γc (uint.nat (metaIdx D))
  imod saved_pred_alloc (GF := GF) (fun x : Data × Data => kbStageIC c g.γb x.1 x.2)
    DFrac.discard DFrac.valid_discard with ⟨%gic, #Hgic⟩
  imod saved_pred_alloc (GF := GF) Out DFrac.discard DFrac.valid_discard with ⟨%gout, #Hgout⟩
  imodintro
  iframe Hnc
  let md0 := openSeedMd c γc g.γb r (kbStageIC c g.γb) Out gic gout γo
  let A := iprop(ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0)) ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0))
  let Qc0 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun y =>
    iprop(A ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 js))
  let QcS : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun y =>
    iprop(A ∗ onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 js))
  let Qs : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun y =>
    iprop(A ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 js))
  have hnd : ∀ J, hs.cur !! go!"db" ≠ some (.dir J) := by
    intro J hJ
    rcases hfile with h | ⟨i, h⟩ <;> rw [h] at hJ <;> cases hJ
  isimp only [hdd] at HpS Hcp
  ihave HFx := existHalfPre_ofU cfg R0 js q hs (by rw [← hdd]; exact hfit) hnd $$ [Hcp Hdbc]
  · iframe Hos Hsi HpS Hcp Hdbc
  let Qtriv : DA → Unit → IProp GF := fun _ _ => iprop(False)
  have hQu : ∀ _ : Option (Nat × Nat × Ino) × Ino,
      ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0)) ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) ∗ ((∃ d, Qtriv d ()) ∨ ⌜true = true ∧ (some D0 : Option Data) ≠ none⌝) ⊢ A := by
    intro _
    iintro ⟨Hv, Hp, -⟩
    dsimp only [A]; iframe Hv Hp
  -- First open (`newFileM` over `bornOpenGlue_holds` at `isRestart = true` + `dataOpen0KC`)
  ihave HnewF : iprop(bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs -∗
      £ 1 -∗ ∀ (P : BParams) (W Pk : BNames → IProp GF),
      newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D0 (fun _ => A) Qc0 P W Pk md0) $$ [Hv Hpc Ho HlcO Hcap]
  · iintro Hpre HlcO1
    ihave Hupd := bornOpenGlue_holds cfg c img eqD L g γd γf (WLb L γf) js hs r (some D0) D0 γo γc Out
      gic gout true Qtriv (Or.inl rfl) (fun _ => A) hQu $$ [Hv Hpc Ho HlcO HlcO1 Hcap]
    · iframe Hs Hv Hpc Ho Hcap
      isplitl [HlcO HlcO1]
      · iapply (lc_split (n := 3) (m := 1)).2; iframe HlcO HlcO1
      isplitr
      · iintro !> %hn; cases hn
      iright; isplitr; · ipureintro; exact ⟨rfl, by simp⟩
      iintro !>; iexact HclB
    ihave Hn0 := existHalfPre_openU cfg js hs (fun _ => iprop(True)) hfile $$ [Hpre]
    · isplitl [Hpre]; · iexact Hpre
      imodintro; itrivial
    ihave #Hst := kbStageB_stepI (GF := GF) c γc g.γb r
    ihave #Hsy := kbStageB_syncCap (GF := GF) c γc g.γb r
    dsimp only [md0, openSeedMd]
    iapply dataOpen0KC cfg js hs D0 (kbStageB c γc g.γb r) (fun _ _ => inferInstance)
      (kbStageIC c g.γb) Out gic gout γo (config.snapDirOf cfg.DataDir') hnf rfl (fun _ => A)
      (fun _ => A) Qc0 (fun _ => .rfl) (fun _ => .rfl) (fun _ => iprop(True))
    iframe Hn0 Hst Hsy Hgic Hgout Hupd
  ihave #Hlaw0 := hBootOpen γc g.γb r gic gout γo D0 Lk Ir
  ihave #Hsync := bornRestart_syncFrames cfg c γc g.γb r gic gout γo js A ⟨cf, hcf⟩
  let recD := hRec γd γf
  let Rk : IProp GF := iprop(£ 1 ∗ £ 1 ∗ £ 1)
  have hS := hSpecVse γw γd γf N γ.cl D0 (metaIdx D0, metaTermOf D0) Rk Lk Ir
    (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) (fun Hk => Hk = fun _ _ => iprop(True))
    (bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs)
    md0 (fun _ => A) Qc0 QcS Qs iprop(True) ((some D0 : Option Data) ≠ none)
    srvRowShare (some (1 : Qp).half)
    recD.bmJ recD.QuJ recD.QcJ recD.QrJ (fun _ _ => iprop(True)) (fun Hk => Hk = fun _ _ => iprop(True)) (fun _ _ => iprop(True))
    hlen hwne hcfg hwb trivial (by unfold fracRest srvRowShare; exact Qp.half_add_half 1) bootQMono_true
    (bornExistHalf_trueR hEx cfg js hs D0 hname)
  iapply wp_ncfupd_post _ _ rfl
  wp_apply hS $$ [Hfg HFx HnewF Hcw HsdAt HLB Hlc1 Hlc2 Hlc3] as %bkl %err Hr
  · iframe Hfg HFx HnewF Hcw HsdAt HLB Hz Hvoff Htp Hsync
    isplitr; · ipureintro; exact hm0
    isplitr; · rw [← hγ.1]; iexact Hlaw0
    isplitr
    · iintro !> %y Hy Hnc; imodintro; iframe Hnc Hy
    isplitr
    · iintro !> %y ⟨HA, Hn⟩ Hnc
      dsimp only [Qs]
      imodintro; iframe Hnc HA
      isimp only [onFs_some hcf] at Hn
      isimp only [onFs_some hcf]
      iunfold nameAtFQJD at Hn
      icases Hn with ⟨%R1, %d1, %b1, %dq1, %qc1, %h1, %hp1, #Hi1, #Hs1, Hp1, Hcp1, Hn1, -⟩
      iunfold nameAtFQJ
      iexists R1, d1, b1, dq1, qc1, h1
      iframe Hi1 Hs1 Hp1 Hcp1 Hn1
      ipureintro; exact hp1
    isplitr
    · icases Hpair0 with (%h0 | #Hc)
      · ileft; ipureintro; exact h0
      · iright; iintro !>; iexact Hc
    isplitl [Hlc1 Hlc2 Hlc3]; · dsimp only [Rk]; iframe Hlc1 Hlc2 Hlc3
    isplitr
    · -- Uniform recovery wand (`uint.Z (metaIdx D0) < uint.Z p.1`)
      iintro %p %i0 %γoB %P0 %W0 %Pk0 %γA0 %π0 %Hk0 ⟨%hlt, %hHk0⟩ Htk #Hpp ⟨Hlc1, Hlc2, Hlc3⟩ - #Htag Hout _ Hnc
      isimp only [storage.openOutM, md0, openSeedMd] at Hout
      icases Hout with ⟨#Hci, ⟨%oc, ⟨Hv, Hpc⟩, Hname⟩, -⟩
      ihave #Hrun : runHBAt c L γf g.γb (γo, i0, r, γc) γoB $$ []
      · iunfold runHBAt
        iexists P0, W0 γoB, Pk0 γoB, gic, gout, Hk0 γoB, (fun _ => iprop(True))
        iExactEq Hci; rfl
      have hltN : uint.nat (metaIdx D0) < uint.nat p.1 := by
        dsimp only at hlt; have := uint_nat_eq (metaIdx D0); have := uint_nat_eq p.1; omega
      imod bornRestartTake c img eqD L g γd γf (WLb L γf) js i0 γo γc r D0 γoB
          (config.snapDirOf cfg.DataDir') htrans p.1 hltN
        $$ Hs HclB Hv Hpc Hrun [Hname] Htk Hlc1 Hlc2 Hlc3 Hnc
        with ⟨Hnc, Hname, -, -, -, %Dj, %js', %isrc, Hv, #Hip, #Hlit, #HimgJ, #HsvJ, Hheld⟩
      · iExactEq Hname; rfl
      isimp only [md0, openSeedMd, BModeF.at, BMode.tagOf] at Htag
      ihave Hbp := dataBPathQU γoB.db (config.backendPathOf cfg.DataDir') i0 js $$ [Hname]
      · iframe Htag; iExactEq Hname; rfl
      ihave #HonJ := hImgOn p.1 Dj $$ HimgJ
      icases srvImageOn_meta_ci c.γ p.1 Dj $$ HonJ with ⟨%hmJ, #HciJ⟩
      imod recD.hRec g js i0 js' isrc γo γc r D0 Dj p.1 γoB Lk Ir hltN
        $$ Hs HclB Hv Hrun Hbp Hip Hlit HimgJ HsvJ Hnc with ⟨Hnc, #HlawJ, HbkRec⟩
      isimp only [hdd] at Hheld
      imodintro
      iframe Hnc Hpp
      iexists Dj, (1 : Qp).half, some (1 : Qp).half, js', (fun i' => iprop(⌜i' = isrc⌝))
      dsimp only [md0, openSeedMd, BModeF.at, BMode.tagOf]
      iframe Hheld HbkRec
      isplitr
      · ipureintro; exact ⟨by unfold fracRest; exact Qp.half_add_half 1, hso⟩
      isplitr; · ipureintro; exact hmJ
      isplitr; · rw [← hγ.1]; iexact HciJ
      isplitr; · rw [← hγ.1]; iexact HlawJ
      isplitr; · iexact HIr
      iintro %_; itrivial
    isplitr; · iexact HIr
    iintro %_; itrivial
  -- Postcondition
  icases Hr with (%herr | ⟨%herr, Hcw, (⟨Hfalse, -⟩ | ⟨%p, #Hpp, %bk, %γA, %cil, %d, %Dn, Hbk, %hpp, ⟨%co, Hsn⟩, Hwb, Hbranch⟩)⟩)
  · iintro Hnc; imodintro; iframe Hnc; iapply HΦ; ileft; ipureintro; exact herr
  · iintro Hnc; iexfalso; iexact Hfalse
  obtain ⟨hbeF, hbeT, hbd⟩ := hpp
  have hbeTrue : bk.beExist' = true := by
    cases h : bk.beExist' with
    | false => exact absurd (hbeF h) hD0ne
    | true => rfl
  let so : Option SnapC := some ⟨none, some ⟨co, some p.1, some p.2, []⟩, []⟩
  have hpair_so : snapPairOf (so.map SnapC.model) = p := by
    simp [so, snapPairOf, SnapC.model, SnapMetaC.model]
  have hshape_so : recoveredSnapShape so := ⟨co, by simp [so, snapPairOf, SnapC.model, SnapMetaC.model]⟩
  ihave HsnapOpt : snapOptCC bk.snapshot' (DFrac.own 1) so $$ [Hsn]
  · iunfold snapOptCC; iexact Hsn
  icases Hbranch with (⟨⟨%hle, %hDn, %hγm0⟩, ⟨Hlc1, -, -⟩, -, %i0, %Hk0, %hHk0, Hrows, Hnew⟩ |
                       ⟨⟨%hlt, %hγm0⟩, -, -, %Hk1, %is, %i1, %hHk1, Hrows, Hnew⟩)
  · -- Kept arm (`uint.Z p.1 ≤ uint.Z (metaIdx D0)`, `Dn = D0`)
    subst Dn
    subst Hk0
    iintro Hnc
    ihave ⟨Hrows, #Hrt0⟩ := hMetaRT0 bk γA cil d Lk _ $$ Hrows
    iunfold bootBackendRowsRX at Hrows
    icases Hrows with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, Hpath, H18⟩
    isimp only [hbeTrue, cond, storage.openOutM, md0, openSeedMd] at Hpath
    icases Hpath with ⟨#Hci, ⟨%oc, ⟨Hv, Hpc⟩, Hname⟩, -⟩
    ihave #Hrun : runHBAt c L γf g.γb (γo, i0, r, γc) d.γB $$ []
    · iunfold runHBAt
      iexists d.P, mvcc.api.mvccW d.gx, batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB)),
        gic, gout, (fun _ => iprop(True)), (fun _ => iprop(True))
      iExactEq Hci; rfl
    imod bornROpen_runName_closed c img eqD L g γd γf (WLb L γf) js i0 γo γc r (some D0) D0 d.γB
        (config.snapDirOf cfg.DataDir') htrans
      $$ Hs HclB Hv Hpc Hrun Hlc1 [Hname] Hnc with ⟨Hnc, Hname, #Hfl, #Hdir, -, Hv⟩
    · iright; isplitr; · ipureintro; simp
      iExactEq Hname; rfl
    isimp only [md0, openSeedMd, BModeF.at, BMode.tagOf] at Hnew
    iunfold bootBackendNewInM at Hnew
    icases Hnew with ⟨Hnk, Hck⟩
    iunfold backend.newPostKMIn at Hnk
    icases Hnk with ⟨Hnk1, #Hsc, Hnk3⟩
    ihave #Htag : tagIno d.γB.db (some i0) $$ []
    · iapply isStopChansM_tagInoR d.γB d.P _ _ d.be (some i0) (fun _ => iprop(True)) $$ Hsc
    ihave Hbp := dataBPathQU d.γB.db (config.backendPathOf cfg.DataDir') i0 js $$ [Hname]
    · iframe Htag; iExactEq Hname; rfl
    ihave HnewIn := bootBackendNewIn_of_newPostKMIn γ.cl N γA d D0 (some i0) Ir $$ [Hnk1 Hnk3 Hck]
    · iframe Hck; iunfold backend.newPostKMIn; iframe Hnk1 Hsc Hnk3
    imodintro
    iframe Hnc
    iapply HΦ
    iright
    isplitr; · ipureintro; exact herr
    iframe Hcw
    iexists bk, γA, cil, d, D0, i0, r, so, A0, u0
    iframe Hbk HsnapOpt Hwb HnewIn Hdb0 Hrt0 HLb0 Hmv0 Hpair0 Hconf0
    isplitr
    · ipureintro; exact ⟨hbeTrue, hbd, by rw [hγm0]⟩
    isplitr; · ipureintro; exact hshape_so
    isplitr; · rw [hpair_so]; iexact Hpp
    isplitr
    · ipureintro; rw [hpair_so]; have := uint_nat_eq p.1; have := uint_nat_eq (metaIdx D0); omega
    isplitl [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 Hbp H18]
    · iunfold bootBackendRowsRX
      iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H18
      iexists js; iexact Hbp
    isplitr
    · iintro !> %j %hrj
      isimp only [hrj] at HprovLb
      rw [hWLb]
      iapply optLb_some (WLb L γf) j $$ HprovLb
    isplitr
    · rw [hSD]
      iintro !>
      iunfold Robust.SDK
      iright; iexists metaIdx D0
      isplitr; · ipureintro; rfl
      iintro !>; iunfold bkImage.srvSnapSd; iright; iexact Hfl
    isplitr
    · ipureintro; exact ⟨hLen0, hRest0, hSt0, hClm0, hAtP0, hAtV0, hCvl0, hCio0, hPurl0⟩
    simp only [restartDMB]
    iframe Hfl Hdir
    iunfold bornRunCode
    iexists g, uint.nat (metaIdx D0), (γo, i0, r, γc)
    iframe Hs Hv Hrun
    ipureintro; exact ⟨hg, rfl, Nat.le_refl _⟩
  · -- Recovery arm (`uint.Z (metaIdx D0) < uint.Z p.1`, `Dn = Dj`)
    subst Hk1
    iintro Hnc
    ihave ⟨Hrows, #Hrt0⟩ := hMetaRT0 bk γA cil d Lk _ $$ Hrows
    iunfold bootBackendRowsRX at Hrows
    icases Hrows with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, Hpath, H18⟩
    imod recD.hPost p.1 Dn is i1 d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) (fun _ _ => iprop(True))
      $$ Hpath Hnc
      with ⟨Hnc, %htag1, Hbp, #Hcert1, #Hwl1, Hrc1, #Hfl1, #Hdir1⟩
    imod dbCertS_restartImgFacts c.γ γ ρo hγ.1 hγ.2.1 hγ.2.2 hPin (some (uint.nat p.1)) Dn
      $$ Hsrl Hkv Hcert1 with ⟨#Hdb1, %A1, %u1, %hImg1, #HLb1, #Hmv1, #Hpair1, #Hconf1⟩
    obtain ⟨-, hm1, hLen1, hRest1, hSt1, hClm1, hAtP1, hAtV1, hCvl1, hCio1, hPurl1⟩ := hImg1
    have hidx1 : metaIdx Dn = p.1 := metaIdx_of_metaIs (by rw [← hγm0]; exact hbd.1)
    isimp only [htag1] at Hnew
    iunfold bootBackendNewInM at Hnew
    icases Hnew with ⟨Hnk, Hck⟩
    ihave HnewIn := bootBackendNewIn_of_newPostKMIn γ.cl N γA d Dn (some i1) Ir $$ [Hnk Hck]
    · iframe Hnk Hck
    imodintro
    iframe Hnc
    iapply HΦ
    iright
    isplitr; · ipureintro; exact herr
    iframe Hcw
    iexists bk, γA, cil, d, Dn, i1, some (uint.nat p.1), so, A1, u1
    iframe Hbk HsnapOpt Hwb HnewIn Hdb1 Hrt0 HLb1 Hmv1 Hpair1 Hconf1
    isplitr
    · ipureintro; exact ⟨hbeTrue, hbd, by rw [hγm0, hidx1]⟩
    isplitr; · ipureintro; exact hshape_so
    isplitr; · rw [hpair_so]; iexact Hpp
    isplitr
    · ipureintro; rw [hpair_so, hidx1]; exact Nat.le_refl _
    isplitl [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 Hbp H18]
    · iunfold bootBackendRowsRX
      iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 Hbp H18
    isplitr
    · iintro !> %j %hrj
      cases hrj
      rw [hWLb]; iexact Hwl1
    isplitr
    · rw [hSD]
      iintro !>
      iunfold Robust.SDK
      iright; iexists metaIdx Dn
      isplitr; · ipureintro; rfl
      iintro !>; iunfold bkImage.srvSnapSd; iright; iexact Hfl1
    isplitr
    · ipureintro; exact ⟨hLen1, hRest1, hSt1, hClm1, hAtP1, hAtV1, hCvl1, hCio1, hPurl1⟩
    simp only [restartDMB]
    iframe Hrc1 Hfl1 Hdir1

end holdsB

/-! ### Part 3: Member-level linking (`X04.restart_backend`) -/

section member
open Iris.ProgramLogic Robustness Net etcdstart github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- I-B, I-S, I-W, I-F. **W06 C2/3 data side at the member**: proves the exact `hBackend` hypothesis
of `X04.restart_after_snapshot` (`RestartSnapshotLinked.lean:166-180`) at `rd = true`, over:
- `hS`, `hF`: the WAL restart scan premises (`restartScanRec.law`, `restartFloorBound.law`, via `X04.w06_vse`),
- `hBootOpen`: the commit-certificate law at `Pr = True, Hk = True` (`bornRestartBootOpenLaw`),
- `hMetaRT0`: the W68 pre-`SetRaftTerm` `bootMetaAtRT0` observation (`bornRestartMetaRT0Law`),
- `hRec`: the recovery rename + reopen + provenance step (`BornRestartRecData`). -/
theorem restart_backend (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (r : GName)
    (QF : GName → w64 → IProp etcdDistGF)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hc : (member c d bl i (pinInputs a)).cfgOk cfg)
    (hso : storage.snapOpensOk)
    (hS : restartScanRec.law c d bl i L QF)
    (hF : restartFloorBound.law c d bl i L QF)
    (hBootOpen : bornRestartBootOpenLaw (memberDataNU c d bl i) L cfg)
    (hMetaRT0 : bornRestartMetaRT0Law L cfg c.γ.cl true)
    (hRec : ∀ γd γf, BornRestartRecData (memberDataNU c d bl i) (image c d bl) sameImage L cfg γd γf
      ((pinInputs a).lb L γf)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let R := member c d bl i (pinInputs a)
    let C := memberDataNU c d bl i
    let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
      dataStoreB C (image c d bl) sameImage L g γd γf ((pinInputs a).lb L γf) ∗ □ bootClosed g.γb ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
      (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ snapHB C L g ss)
    dataR.bootstrapBackend.spec R (seamWI c d bl i L cfg) (seamDM c d bl i L) cfg { c.γ with reg := r } S true := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have hT : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by rw [ht]; unfold etcdThreads; omega⟩
  have hR : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at hb; omega⟩
  have hdd : (memberDataNU c d bl i).dd = cfg.DataDir' := hc.1.symm
  have hwne : cfg.DedicatedWALDir' ≠ [] := by rw [hc.2]; unfold srvWalDirOf; simp
  haveI : ∀ L' γf j, Timeless ((pinInputs a).lb L' γf j) := fun L' γf => restartLb_timeless a L' γf
  have hSpecVse : ∀ γw γd γf,
      EtcdGrove.bootstrapBackend.specVse (GF := etcdDistGF) cfg
        iprop((seamWI c d bl i L cfg).sdAt γw γd γf ∗ (member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf)
        ((member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf)
        iprop(False)
        (fun s => iprop(□ ((seamWI c d bl i L cfg).newestR γw s ∨ (seamWI c d bl i L cfg).tornR γw)))
        (fun j => iprop(SDK (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) (uint.nat j) ∨
          snapSaved (memberDataNU c d bl i).γsd j))
        (fun b => iprop(⌜b = true⌝)) true := fun γw γd γf =>
    wp_bootstrapBackendVse cfg
      iprop((seamWI c d bl i L cfg).sdAt γw γd γf ∗ (member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf)
      ((member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf)
      iprop(False)
      (fun s => iprop(□ ((seamWI c d bl i L cfg).newestR γw s ∨ (seamWI c d bl i L cfg).tornR γw)))
      (w06Tk c d bl i L γf)
      (fun b => iprop(⌜b = true⌝))
      (w06_vse c d bl i (pinInputs a) L cfg QF hc hS hF γw γd γf)
  exact dataR.bootstrapBackend_holdsB (member c d bl i (pinInputs a)) (seamWI c d bl i L cfg)
    (memberDataNU c d bl i) (image c d bl) sameImage (pinInputs a).lb c.γ { c.γ with reg := r } L cfg true
    hdd hwne ⟨rfl, rfl, rfl⟩ (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => .rfl)
    (fun _ _ _ h1 h2 => h1.trans h2) hso hT hR hSpecVse (fresh_exist_half L) hBootOpen hMetaRT0 hRec

variable [π : NetProtoGS]

/-- I-B, I-S, I-W, I-F. Plugs `X04.restart_backend` directly into `X04.restart_after_snapshot`,
mechanically verifying exact type-equality of `hBackend` and discharging `imgRestart.law` down to
the WAL scan premises (`hS`, `hF`), `hBootOpen`, `hMetaRT0`, `hRec`, `hWE`, and `hInstall`. -/
theorem restart_after_backend (a : Inputs) (Hd : d.WellFormed) (hs : Robust.MemberDiskI.StartOk c d bl)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (hso : storage.snapOpensOk)
    (hWE : ∀ (L0 : GooseLocalGS etcdDistGF),
      ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.File.Write.specEmptyNE (GF := etcdDistGF) (hG := ⟨G, atCtx L0⟩))
    (QF : GooseLocalGS etcdDistGF → GName → w64 → IProp etcdDistGF)
    (hS : ∀ L, restartScanRec.law c d bl i L (QF L))
    (hF : ∀ L, restartFloorBound.law c d bl i L (QF L))
    (hBootOpen : ∀ (L : GooseLocalGS etcdDistGF) cfg, bornRestartBootOpenLaw (memberDataNU c d bl i) L cfg)
    (hMetaRT0 : ∀ (L : GooseLocalGS etcdDistGF) cfg, bornRestartMetaRT0Law L cfg c.γ.cl true)
    (hRec : ∀ (L : GooseLocalGS etcdDistGF) cfg γd γf, BornRestartRecData (memberDataNU c d bl i) (image c d bl) sameImage L cfg γd γf
      ((pinInputs a).lb L γf))
    (hInstall : bornInstall c d bl i) :
    imgRestart.law (member c d bl i (pinInputs a)) (seams G π bl c d i) c d i :=
  restart_after_snapshot c d bl i a Hd hs hb hWE
    (fun L cfg r ht hb' hc =>
      restart_backend c d bl i a L cfg r (QF L) ht hb' hc hso (hS L) (hF L)
        (hBootOpen L cfg) (hMetaRT0 L cfg) (hRec L cfg))
    hInstall

end X04
end member

end Skel
end etcd_dist
end EtcdGrove
end Perennial
