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
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-S, I-W, I-F. `dataR.bootstrapBackend.spec` at the born data store (`restartDMB`),
proved over `bootstrapBackend.specVse`, `existHalfIff.law`, `bornRestartBootOpenLaw`,
`bornRestartMetaRT0Law`, and `bornRestartRec_bundle` (with `hRec` completely discharged). -/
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
    (hWLb : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γf j, WLb L γf j ⊢ R.WLb (atCtxD L) γf j ∨ ImgR.NRB R (atCtxD L) γf)
    (hWlbMono : ∀ γf a b, a ≤ b → (WLb L γf b ⊢ WLb L γf a))
    (hImgEq : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; img L = srvImageM c.γ)
    (hMem : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γw γd, memberReceipt R (atCtxD L) γw γd ⊢ bornMember c L γd)
    (hWlbPost : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γw γf, R.CodeW (atCtxD L) γw γf ⊢ R.CodeW (atCtxD L) γw γf ∗
        □ (∀ p : w64 × w64, (W.newestR γw p ∨ W.tornR γw) -∗ WLb L γf (uint.nat p.1)))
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
    (hMetaRT0 : bornRestartMetaRT0Law L cfg γ.cl rd) :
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
  iintro %Φ ⟨#Hpkg, #Hz, %hcfg, Hfg, #Hvoff, #Htp, %hPin, #Hsrl, #Hkv, Hlc, HS, Hcw, HsdAt, Hrcpt, HLB, #HIr⟩ HΦ
  ihave #Hmem : bornMember c L γd $$ [Hrcpt]
  · iapply hMem γw γd $$ Hrcpt
  icases hWlbPost γw γf $$ Hcw with ⟨Hcw, #HwlPost⟩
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
  -- Split the 7 credits: 3 for first open (`bornOpenGlue_holds`), 3 for `bornRestartTake`, 1 (+1 from specVse) for `bornOpen_runPin`
  icases (lc_split (n := 3) (m := 4)).1 $$ Hlc with ⟨HlcO, HlcR⟩
  icases (lc_split (n := 1) (m := 3)).1 $$ HlcR with ⟨Hlc1, HlcR2⟩
  icases (lc_split (n := 1) (m := 2)).1 $$ HlcR2 with ⟨Hlc2, HlcR3⟩
  icases (lc_split (n := 1) (m := 1)).1 $$ HlcR3 with ⟨Hlc3, Hlc4⟩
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
  -- Pre-allocate replacement backend ghost names for the recovery arm
  imod token_alloc (GF := GF) with ⟨%γo', Ho'⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γc', Hcap', -⟩
  let Out' : Data → IProp GF := fun D => monoNatLbOwn γc' (uint.nat (metaIdx D))
  imod saved_pred_alloc (GF := GF) (fun x : Data × Data => kbStageIC c g.γb x.1 x.2)
    DFrac.discard DFrac.valid_discard with ⟨%gic', #Hgic'⟩
  imod saved_pred_alloc (GF := GF) Out' DFrac.discard DFrac.valid_discard with ⟨%gout', #Hgout'⟩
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
  let bmJ : w64 → Data → Fs.Ino → BModeF HasLC.hasLC GF := fun j _ _ =>
    openSeedMd c γc' g.γb (some (uint.nat j)) (kbStageIC c g.γb) Out' gic' gout' γo'
  let QuJ : w64 → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun j y =>
    iprop(⌜y.1 = none⌝ ∗
      ghostVar g.γv (1 : Qp).half (BornPh.run (uint.nat j) (γo', y.2, some (uint.nat j), γc')) ∗
      monoNatLbOwn γf (uint.nat j) ∗
      onFs (iprop(∃ h : NamesH, ⌜h.cur !! go!"db" = some (.file y.2)⌝ ∗
        osNames (L := atCtxD L) js (.only [go!"db"]) (.own Qp.quarter) h)))
  let QcJ : w64 → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun j y =>
    iprop(ghostVar g.γv (1 : Qp).half (BornPh.run (uint.nat j) (γo', y.2, some (uint.nat j), γc')) ∗
      monoNatLbOwn γf (uint.nat j) ∗
      snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (WLb L γf)) ∗
      □ WLb L γf (uint.nat j) ∗
      (∃ J' : Fs.Ino, onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare y.2 J')))
  let QrJ : w64 → Data → Fs.Ino → IProp GF := fun j _ _ =>
    iprop(∃ (i0 : Ino) (γoB : BNames) (D0' : Data),
      ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none (uint.nat (metaIdx D0)) (γo, i0, r, γc) true) ∗
      bornInstallReceipt c L γd j ∗
      runHBAt c L γf g.γb (γo, i0, r, γc) γoB ∗
      recClosedAt γoB D0')
  let Rk : IProp GF := iprop(£ 1 ∗ £ 1 ∗ £ 1)
  let Kp : IProp GF := iprop(token γo' ∗ monoNatAuthOwn γc' 1 0 ∗ £ 1)
  have hS := hSpecVse γw γd γf N γ.cl D0 (metaIdx D0, metaTermOf D0) Rk Lk Ir
    (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) (fun Hk => Hk = fun _ _ => iprop(True))
    (bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs)
    md0 (fun _ => A) Qc0 QcS Qs Kp ((some D0 : Option Data) ≠ none)
    srvRowShare (some (1 : Qp).half)
    bmJ QuJ QcJ QrJ (fun _ _ => iprop(True)) (fun Hk => Hk = fun _ _ => iprop(True))
    (fun j D => dbCertS c.γ (some (uint.nat j)) D)
    hlen hwne hcfg hwb trivial (by unfold fracRest srvRowShare; exact Qp.half_add_half 1) bootQMono_true
    (bornExistHalf_trueR hEx cfg js hs D0 hname)
  iapply wp_ncfupd_post _ _ rfl
  wp_apply hS $$ [Hfg HFx HnewF Hcw HsdAt HLB Hlc1 Hlc2 Hlc3 Ho' Hcap' Hlc4] as %bkl %err Hr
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
    isplitl [Ho' Hcap' Hlc4]; · dsimp only [Kp]; iframe Ho' Hcap' Hlc4
    isplitr
    · icases Hpair0 with (%h0 | #Hc)
      · ileft; ipureintro; exact h0
      · iright; iintro !>; iexact Hc
    isplitl [Hlc1 Hlc2 Hlc3]; · dsimp only [Rk]; iframe Hlc1 Hlc2 Hlc3
    isplitr
    · -- Uniform recovery wand (`uint.Z (metaIdx D0) < uint.Z p.1`)
      iintro %p %i0 %γoB %P0 %W0 %Pk0 %γA0 %π0 %Hk0 ⟨%hlt, %hHk0⟩ Htk #Hpp ⟨Hlc1, Hlc2, Hlc3⟩ ⟨Ho', Hcap', Hlc4⟩ #Htag Hout Hlc5 Hnc
      isimp only [storage.openOutM, md0, openSeedMd] at Hout
      icases Hout with ⟨#Hci, ⟨%oc, ⟨Hv, Hpc⟩, Hname⟩, -⟩
      ihave #Hrun : runHBAt c L γf g.γb (γo, i0, r, γc) γoB $$ []
      · iunfold runHBAt
        iexists P0, W0 γoB, Pk0 γoB, gic, gout, Hk0 γoB, (fun _ => iprop(True))
        iExactEq Hci; rfl
      have hltN : uint.nat (metaIdx D0) < uint.nat p.1 := by
        dsimp only at hlt; have := uint_nat_eq (metaIdx D0); have := uint_nat_eq p.1; omega
      have hp_ne : p.1 ≠ W64 0 := by intro h0; rw [h0] at hltN; simp at hltN
      imod bornRestartTake c img eqD L g γd γf (WLb L γf) js i0 γo γc r D0 γoB
          (config.snapDirOf cfg.DataDir') htrans p.1 hltN
        $$ Hs HclB Hv Hpc Hrun [Hname] Htk Hlc1 Hlc2 Hlc3 Hnc
        with ⟨Hnc, Hname, -, #HdirJ, -, %Dj, %js', %isrc, Hv, #Hip, #Hlit, #HimgJ, #HsvJ, Hheld⟩
      · iExactEq Hname; rfl
      isimp only [md0, openSeedMd, BModeF.at, BMode.tagOf] at Htag
      ihave Hbp := dataBPathQU γoB.db (config.backendPathOf cfg.DataDir') i0 js $$ [Hname]
      · iframe Htag; iExactEq Hname; rfl
      ihave #HsrvJ : srvImageM c.γ p.1 Dj $$ []
      · rw [← hImgEq]; iexact HimgJ
      ihave #HonJ : srvImageOn c.γ p.1 Dj $$ []
      · iunfold srvImageM at HsrvJ; iexact HsrvJ
      icases srvImageOn_meta_ci c.γ p.1 Dj $$ HonJ with ⟨%hmJ, #HciJ⟩
      ihave %hliveJ := srvImageOn_dbLive c.γ p.1 Dj hp_ne $$ HonJ
      ihave #HonJγ : srvImageOn γ p.1 Dj $$ []
      · iapply srvImageOn_congr c.γ γ hγ.1 hγ.2.1 hγ.2.2 p.1 Dj $$ HonJ
      imod srvImageOn_confRowW γ p.1 Dj $$ [$Hsrl $HonJγ] with #HconfJγ
      ihave #HconfJ : iprop(∃ m : Membership, confAt c.γ.cl (uint.nat p.1) m ∗ confRowW c.γ.cl p.1 Dj m) $$ []
      · rw [hγ.1]; iexact HconfJγ
      have hidxJ : uint.nat p.1 = uint.nat (metaIdx Dj) := by
        have := metaIdx_of_metaIs hmJ; rw [this]
      ihave #HcertJ := bornInstall_certificate c p.1 Dj hidxJ $$ [$HsrvJ $HconfJ]
      ihave #HwlJ : □ WLb L γf (uint.nat p.1) $$ []
      · iintro !>; iapply HwlPost $$ %p Hpp
      imod mono_nat_own_update (GF := GF) (γ := γc') (uint.nat (metaIdx Dj)) (Nat.zero_le _) $$ Hcap'
        with ⟨Hcap', #HcapLb'⟩
      imod bornRestartRec_bundle c img eqD L cfg g γd γf (WLb L γf) (hWlbMono γf) hdd hnf hImgEq
          γo γc r i0 js js' isrc (uint.nat (metaIdx D0)) γoB γo' γc' gic' gout' p.1 Dj
          hliveJ hltN hg
        $$ Hs HclB Hv Hmem Hrun Hbp Hip Hlit HimgJ HsvJ HcertJ HdirJ HwlJ
          Ho' Hcap' HcapLb' Hgic' Hgout' Hlc4 Hlc5 with HbkRec
      ihave #HlawJ : bootOpenLawRF c.cl (bootP (storage.openLimit cfg)) (bmJ p.1 Dj) Dj Lk Ir
          (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) (fun Hk => Hk = fun _ _ => iprop(True)) $$ []
      · ihave #H1 := hBootOpen γc' g.γb (some (uint.nat p.1)) gic' gout' γo' Dj Lk Ir
        iunfold bootOpenLawR at H1
        iunfold bootOpenLawRF
        iintro !> %γA %π0 %gx %bh %ci %lgh %hm #Hp1 #Hp2 #Hp3 #Hp4 #Hbh #Hci1 #Htp1 #Hinv1 #Hhk1
        imod H1 $$ %γA %π0 %gx %bh %ci %lgh %hm Hp1 Hp2 Hp3 Hp4 Hbh Hci1 Htp1 Hinv1 Hhk1
          with ⟨%Hk, %hHk, #Hhk2, #Hkb, #Hpr⟩
        imodintro
        iexists Hk
        iframe Hhk2 Hpr
        isplitr; · ipureintro; exact hHk
        iintro !> %_ %i0' %γB
        dsimp only [bmJ, Out']
        iapply Hkb $$ %i0' %γB
      isimp only [hdd] at Hheld
      ihave Hheld' := storage.snapHeldQ_frame (snap.snapDBPath (config.snapDirOf cfg.DataDir') p.1)
          (1 : Qp).half js' (fun i' => iprop(⌜i' = isrc⌝)) (dbCertS c.γ (some (uint.nat p.1)) Dj)
        $$ [$Hheld $HcertJ]
      imodintro
      iframe Hnc Hpp
      iexists Dj, (1 : Qp).half, some (1 : Qp).half, js', (fun i' => iprop(⌜i' = isrc⌝))
      iframe Hheld'
      dsimp only [md0, bmJ, QuJ, QcJ, QrJ, Out', openSeedMd, BModeF.at, BMode.tagOf]
      iframe HbkRec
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
                       ⟨⟨%hlt, %hγm0⟩, #Hcert1, -, %Hk1, %is, %i1, %hHk1, Hrows, Hnew⟩)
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
      iapply hWLb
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
    isimp only [BornPh.run] at Hv
    isimp only [runWriterB]
    iframe Hs Hv Hrun
    ipureintro; exact ⟨hg, trivial, Nat.le_refl _⟩
  · -- Recovery arm (`uint.Z (metaIdx D0) < uint.Z p.1`, `Dn = Dj`)
    subst Hk1
    iintro Hnc
    ihave ⟨Hrows, #Hrt0⟩ := hMetaRT0 bk γA cil d Lk _ $$ Hrows
    iunfold bootBackendRowsRX at Hrows
    icases Hrows with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, Hpath, H18⟩
    isimp only [storage.openOutM, bmJ, openSeedMd] at Hpath
    icases Hpath with ⟨#Hci1, ⟨%oc1, Hv1, #Hfl1, #Hdir1, #Hwl1, ⟨%J1, Hname1⟩⟩, -⟩
    ihave #Hrun1 : runHBAt c L γf g.γb (γo', i1, some (uint.nat p.1), γc') d.γB $$ []
    · iunfold runHBAt
      iexists d.P, mvcc.api.mvccW d.gx, batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB)),
        gic', gout', (fun _ => iprop(True)), (fun _ => iprop(True))
      iExactEq Hci1; rfl
    imod dbCertS_restartImgFacts c.γ γ ρo hγ.1 hγ.2.1 hγ.2.2 hPin (some (uint.nat p.1)) Dn
      $$ Hsrl Hkv Hcert1 with ⟨#Hdb1, %A1, %u1, %hImg1, #HLb1, #Hmv1, #Hpair1, #Hconf1⟩
    obtain ⟨-, hm1, hLen1, hRest1, hSt1, hClm1, hAtP1, hAtV1, hCvl1, hCio1, hPurl1⟩ := hImg1
    have hidx1 : metaIdx Dn = p.1 := metaIdx_of_metaIs (by rw [← hγm0]; exact hbd.1)
    isimp only [bmJ, openSeedMd, BModeF.at, BMode.tagOf] at Hnew
    iunfold bootBackendNewInM at Hnew
    icases Hnew with ⟨Hnk, Hck⟩
    iunfold backend.newPostKMIn at Hnk
    icases Hnk with ⟨Hnk1, #Hsc1, Hnk3⟩
    ihave #Htag1 : tagIno d.γB.db (some i1) $$ []
    · iapply isStopChansM_tagInoR d.γB d.P _ _ d.be (some i1) (fun _ => iprop(True)) $$ Hsc1
    ihave Hbp := dataBPathQU d.γB.db (config.backendPathOf cfg.DataDir') i1 J1 $$ [Hname1]
    · iframe Htag1; iExactEq Hname1; rfl
    ihave HnewIn := bootBackendNewIn_of_newPostKMIn γ.cl N γA d Dn (some i1) Ir $$ [Hnk1 Hnk3 Hck]
    · iframe Hck; iunfold backend.newPostKMIn; iframe Hnk1 Hsc1 Hnk3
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
      iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H18
      iexists J1; iexact Hbp
    isplitr
    · iintro !> %j %hrj
      cases hrj
      iapply hWLb; iexact Hwl1
    isplitr
    · rw [hSD]
      iintro !>
      iunfold Robust.SDK
      iright; iexists metaIdx Dn
      isplitr; · ipureintro; rfl
      iintro !>; iunfold bkImage.srvSnapSd; iright; rw [hidx1]; iexact Hfl1
    isplitr
    · ipureintro; exact ⟨hLen1, hRest1, hSt1, hClm1, hAtP1, hAtV1, hCvl1, hCio1, hPurl1⟩
    simp only [restartDMB]
    rw [hidx1]
    iframe Hfl1 Hdir1
    iunfold bornRunCode
    iexists g, uint.nat p.1, (γo', i1, some (uint.nat p.1), γc')
    isimp only [BornPh.run] at Hv1
    isimp only [runWriterB]
    iframe Hs Hv1 Hrun1
    ipureintro; exact ⟨hg, trivial, Nat.le_refl _⟩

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
of `X04.restart_after_snapshot` (`RestartSnapshotLinked.lean:166-180`) at `rd = true`, with `hRec`
completely discharged (`bornRestartRec_bundle` + `bornRestartRec_open` + `codeW_newest_walLbF`),
leaving only `hTornWlb` for the torn-WAL bound until Phase B (`rmLawW NR` + `W*`). -/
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
    (hTornWlb : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ γw γf (p : w64 × w64), WalKeepR.tornRR γw ⊢ (pinInputs a).lb L γf (uint.nat p.1)) :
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
  have hMem : ∀ γw γd, memberReceipt (member c d bl i (pinInputs a)) (atCtx L) γw γd ⊢
      bornMember (memberDataNU c d bl i) L γd := by
    intro γw γd
    iintro Hm
    iunfold memberReceipt at Hm
    icases Hm with ⟨%γr, %γc, %γt, %γa, #Hmi, #Hav⟩
    let R := member c d bl i (pinInputs a)
    iunfold bornMember
    iexists (R.RH (atCtx L) γw γr), (R.WH (atCtx L) γw), iprop(emp), iprop(emp), R.id, γw, γc, γt, γa
    isplitr
    · iExactEq Hmi; rfl
    iExactEq Hav; rfl
  have hWlbPost : ∀ γw γf, (member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf ⊢
      (member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf ∗
        □ (∀ p : w64 × w64, ((seamWI c d bl i L cfg).newestR γw p ∨ (seamWI c d bl i L cfg).tornR γw) -∗
          (pinInputs a).lb L γf (uint.nat p.1)) := by
    intro γw γf
    iintro Hcw
    ihave Hcw' : codeW c d bl i L γw γf $$ [Hcw]
    · iExactEq Hcw; rfl
    icases codeW_newest_walLbF c d bl i L γw γf $$ Hcw' with ⟨Hcw', #Hnw⟩
    isplitl [Hcw']
    · iExactEq Hcw'; rfl
    iintro !> %p (Hn | Ht)
    · isimp only [seamWI] at Hn
      simp only [pinInputs]
      iapply Hnw $$ %p Hn
    · isimp only [seamWI] at Ht
      iapply hTornWlb γw γf p $$ Ht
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
    hdd hwne ⟨rfl, rfl, rfl⟩ (fun _ _ _ => rfl) (fun _ _ => by iintro H; ileft; iExactEq H; rfl) (fun γf a b hab => walLbF_mono walOf γf a b hab)
    rfl hMem hWlbPost
    (fun _ _ _ h1 h2 => h1.trans h2) hso hT hR hSpecVse (fresh_exist_half L) hBootOpen hMetaRT0

/-- I-B, I-S, I-W, I-F. **W06 C2/3 data side at `W* := WLb ∨ NRw` (NO `hTornWlb`)**: instantiates
`dataR.bootstrapBackend_holdsB` at `W* L' γf j := (pinInputs a).lb L' γf j ∨ NRw L' γf` (for any timeless `NRw`
entailing `ImgR.NRB R`, e.g. `ImgR.NRB R` itself once `X04.seams`/`FDB` switch to `W*`), replacing the false
`hTornWlb : tornRR ⊢ WLb` with `hTornNR : tornRR γw ⊢ NRw L γf` (the clean `newestRR` arm goes on `ileft` via
`codeW_newest_walLbF`, and the torn `tornRR` arm goes on `iright` via `hTornNR`). -/
theorem restart_backend_Wstar (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (r : GName)
    (QF : GName → w64 → IProp etcdDistGF)
    (NRw : GooseLocalGS etcdDistGF → GName → IProp etcdDistGF)
    [∀ L' γf, Timeless (NRw L' γf)]
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hc : (member c d bl i (pinInputs a)).cfgOk cfg)
    (hso : storage.snapOpensOk)
    (hS : restartScanRec.law c d bl i L QF)
    (hF : restartFloorBound.law c d bl i L QF)
    (hBootOpen : bornRestartBootOpenLaw (memberDataNU c d bl i) L cfg)
    (hMetaRT0 : bornRestartMetaRT0Law L cfg c.γ.cl true)
    (hNRw : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ γf, NRw L γf ⊢ ImgR.NRB (member c d bl i (pinInputs a)) (atCtx L) γf)
    (hTornNR : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ γw γf, WalKeepR.tornRR γw ⊢ NRw L γf) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let R := member c d bl i (pinInputs a)
    let C := memberDataNU c d bl i
    let Wstar : GooseLocalGS etcdDistGF → GName → Nat → IProp etcdDistGF :=
      fun L' γf j => iprop((pinInputs a).lb L' γf j ∨ NRw L' γf)
    let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
      dataStoreB C (image c d bl) sameImage L g γd γf (Wstar L γf) ∗ □ bootClosed g.γb ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
      (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ snapHB C L g ss)
    dataR.bootstrapBackend.spec R (seamWI c d bl i L cfg)
      (restartDMB C (image c d bl) sameImage Wstar c.γ L) cfg { c.γ with reg := r } S true := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have hT : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by rw [ht]; unfold etcdThreads; omega⟩
  have hR : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at hb; omega⟩
  have hdd : (memberDataNU c d bl i).dd = cfg.DataDir' := hc.1.symm
  have hwne : cfg.DedicatedWALDir' ≠ [] := by rw [hc.2]; unfold srvWalDirOf; simp
  let Wstar : GooseLocalGS etcdDistGF → GName → Nat → IProp etcdDistGF :=
    fun L' γf j => iprop((pinInputs a).lb L' γf j ∨ NRw L' γf)
  haveI : ∀ L' γf j, Timeless (Wstar L' γf j) := fun L' γf j => by
    haveI := restartLb_timeless a L' γf j
    dsimp only [Wstar]; infer_instance
  have hMem : ∀ γw γd, memberReceipt (member c d bl i (pinInputs a)) (atCtx L) γw γd ⊢
      bornMember (memberDataNU c d bl i) L γd := by
    intro γw γd
    iintro Hm
    iunfold memberReceipt at Hm
    icases Hm with ⟨%γr, %γc, %γt, %γa, #Hmi, #Hav⟩
    let R := member c d bl i (pinInputs a)
    iunfold bornMember
    iexists (R.RH (atCtx L) γw γr), (R.WH (atCtx L) γw), iprop(emp), iprop(emp), R.id, γw, γc, γt, γa
    isplitr
    · iExactEq Hmi; rfl
    iExactEq Hav; rfl
  have hWlbPost : ∀ γw γf, (member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf ⊢
      (member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf ∗
        □ (∀ p : w64 × w64, ((seamWI c d bl i L cfg).newestR γw p ∨ (seamWI c d bl i L cfg).tornR γw) -∗
          Wstar L γf (uint.nat p.1)) := by
    intro γw γf
    iintro Hcw
    ihave Hcw' : codeW c d bl i L γw γf $$ [Hcw]
    · iExactEq Hcw; rfl
    icases codeW_newest_walLbF c d bl i L γw γf $$ Hcw' with ⟨Hcw', #Hnw⟩
    isplitl [Hcw']
    · iExactEq Hcw'; rfl
    iintro !> %p (Hn | Ht)
    · isimp only [seamWI] at Hn
      dsimp only [Wstar, pinInputs]
      ileft
      iapply Hnw $$ %p Hn
    · isimp only [seamWI] at Ht
      dsimp only [Wstar]
      iright
      iapply hTornNR γw γf $$ Ht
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
    (memberDataNU c d bl i) (image c d bl) sameImage Wstar c.γ { c.γ with reg := r } L cfg true
    hdd hwne ⟨rfl, rfl, rfl⟩ (fun _ _ _ => rfl)
    (fun γf j => by
      dsimp only [Wstar]
      iintro (H | H)
      · ileft; iExactEq H; rfl
      · iright; iapply hNRw γf $$ H)
    (fun γf a0 b hab => by
      dsimp only [Wstar, pinInputs]
      iintro (H | H)
      · ileft; iapply walLbF_mono walOf γf a0 b hab $$ H
      · iright; iexact H)
    rfl hMem hWlbPost
    (fun _ _ _ h1 h2 => h1.trans h2) hso hT hR hSpecVse (fresh_exist_half L) hBootOpen hMetaRT0

variable [π : NetProtoGS]

/-- I-B, I-S, I-W, I-F. Plugs `X04.restart_backend` directly into `X04.restart_after_snapshot`,
mechanically verifying exact type-equality of `hBackend` and discharging `imgRestart.law` down to
the WAL scan premises (`hS`, `hF`), `hBootOpen`, `hMetaRT0`, `hTornWlb`, `hWE`, and `hInstall`. -/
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
    (hTornWlb : ∀ (L : GooseLocalGS etcdDistGF) γw γf (p : w64 × w64),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      WalKeepR.tornRR γw ⊢ (pinInputs a).lb L γf (uint.nat p.1))
    (hInstall : bornInstall c d bl i) :
    imgRestart.law (member c d bl i (pinInputs a)) (seams G π bl c d i) c d i :=
  restart_after_snapshot c d bl i a Hd hs hb hWE
    (fun L cfg r ht hb' hc =>
      restart_backend c d bl i a L cfg r (QF L) ht hb' hc hso (hS L) (hF L)
        (hBootOpen L cfg) (hMetaRT0 L cfg) (hTornWlb L))
    hInstall

end X04
end member

end Skel
end etcd_dist
end EtcdGrove
end Perennial
