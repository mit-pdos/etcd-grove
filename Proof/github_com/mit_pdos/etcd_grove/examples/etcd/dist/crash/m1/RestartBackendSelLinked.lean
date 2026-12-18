/- Lean-first (no Rocq counterpart).

**Selected-owner restart `bootstrapBackend` + `bootstrapWALFromSnapshot` linked end-to-end**
(I-B, I-L, I-S, I-W, I-F, I-CU; W06 selected-owner port on WAL lead 91's `5605faadfc8`;
codex-1 #92 7685082831, #92 7685303160).

Linking tier:
* `wp_bootstrapBackendVseSel`: links `bootstrapBackend.wp_proofVseSel` + `recoverSnapshot.wp_proofVseSel`
  using `consistentIndex.SetBackend.wp_proofNC`, `bootstrapBackend.metaRT0Q_real`, `storage.wp_OpenBackendIn`,
  `storage.wp_RecoverSnapshotBackendPrIn`, and `Link.lean` at `E_swap = ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN`.
* `dataR.bootstrapBackend_holdsB_Sel`: proves `dataR.bootstrapBackend.specPrQ ... (1/4)` at `restartDMBSel`,
  `Pr := srvPr (readNamesAt γ ρo) k0 γA.ph.ls`, and `Lk := writerLink L0 (readNamesAt γ ρo) k0 γl`:
  - Uses `pendingMd` (`SrvLentPending`) for both `md0` and `bmJ`.
  - Discharges `hooksOk` via `hooksOk_server_futR` + `bootLinkCert_writer`, and discharges `applyRetired`
    via `writer_pending_commit` + `kbIcMR`'s `∃ path, γB.db.ns = dbNs path` guard (`openCertBRSel_bootOpenLawRP`/`RFP`).
  - First swap (`SwapAu0`): `bornROpen_swap0` trades `dghostVar π0.wr 1 false` for `ghostVar γ0.cur (1/4) π'`.
  - Recovery reopen (`bmJ`): `bornRestartRec_bundle_sel` retires `ρ0` (`srvLive_retire`) and reclaims
    `ghostVar γA.cur (1/4) γA.ph` from `md0`'s `cmtInvLastR` (abortable `writer_pending_sync` mechanism).
  - Second (mutating) swap (`SwapAu1`): `bornRun_swap1` recovers full `applyThread` via `applyThread_of_Q18`
    and trades `dghostVar πJ.wr 1 false` for `ghostVar γA.cur (1/4) πJ'`.
  - Preserves plain `applyThread`, `bootView`, `BModeF`, `recInv`, `storage.OpenBackend`, and `cmtLastLawR`.
* `X04.restart_backend_Sel`: member instantiation on WAL lead 91's `member`, leaving only `hso` and
  live-only `hOpenCertSel : ⊢ openCertBRSel`.
* `X04.restart_walk_Sel`: composes `X04.restart_backend_Sel` directly into `walFromSnapR_wpQ` (exercising
  `bootMetaAtRT0Q`, `realBRAtQ`, `realMRAtQ`, `mrReadTx_realAtQ`, `bcsBuild_realAtQ`, `borrowBR_realAtQ`,
  and `SetRaftTerm` through to `bootBackendRowsRAtXQ ... (1/4)`). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartSeamsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornSel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenCertRestart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartBackendPrLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartSnapshotLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartHypsLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPrFinalize
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartRowsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartWalLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartToCLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartCalleesLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartCatchCalleesLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartLawsLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootstrapBackendVseSel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetBackendNC

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

/-! ### Part 1: Linked selected-owner `bootstrapBackend.specVseSel` -/

section linkedSel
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

/-- Linked `bootstrapBackend.specVseSel` at `E_swap = ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN` and `rd = true`,
using `SetBackend.wp_proofNC` and `bootstrapBackend.metaRT0Q_real`. -/
theorem wp_bootstrapBackendVseSel [HasExt reflectExt] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WPre WPost PostEmpty : IProp GF) (PostPair : w64 × w64 → IProp GF) (Tk : w64 → IProp GF)
    (XE : Bool → IProp GF)
    (hVSE : wal.ValidSnapshotEntries.specVse (GF := GF) (hG := hG) cfg (fun b => iprop(WPre ∗ XE b))
      WPost PostEmpty PostPair Tk) :
    bootstrapBackend.specVseSel (GF := GF) (hG := hG) cfg (((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN)
      WPre WPost PostEmpty PostPair Tk XE true := by
  intro _ _
  have hE : (↑applyN : CoPset) ⊆ ((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN :=
    etcd_dist.Skel.setBackend_masks.2.2
  have hMS : bootstrapBackend.metaSnap.lawAt (GF := GF) true :=
    bootstrapBackend.metaSnap_rdTrue backend.backend.wp_ReadTx backend.readTx.wp_RLock
      backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
      (backend.readTx.UnsafeRange.wp_proofBL backend.baseReadTx.wp_UnsafeRange) schema.bucket.wp_ID
      schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
  have hRS : recoverSnapshot.specVseSel (GF := GF) (hG := hG) cfg (((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN)
      (fun b => iprop(WPre ∗ XE b)) WPost PostEmpty PostPair Tk :=
    recoverSnapshot.wp_proofVseSel cfg (((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN) hE
      (fun b => iprop(WPre ∗ XE b)) WPost PostEmpty PostPair Tk
      config.ServerConfig.wp_WALDir hVSE wp_newestSnapshotEntry
      (fun [_] => go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.wp_proof)
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.wp_proof
      proto.CloneWalCs.wp_proof_linked raftpb.SnapshotMetadata.wp_GetIndexCC
      proto.SizeSnapshot.wp_proof_linked raftpb.ConfState.wp_String zap.wp_Uint64 zap.wp_Int'
      zap.wp_String zap.Logger.wp_Info storage.wp_RecoverSnapshotBackendPrIn
      consistentIndex.wp_SetBackend consistentIndex.SetBackend.wp_proofNC consistentIndex.wp_ConsistentIndex
  exact bootstrapBackend.wp_proofVseSel cfg (((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN) hE
    WPre WPost PostEmpty PostPair Tk XE true
    config.ServerConfig.wp_BackendPath wp_NewConsistentIndex storage.wp_NewBackendHooks
    storage.wp_OpenBackendIn consistentIndex.SetBackend.wp_proofNC backend.backend.wp_BatchTx
    schema.wp_CreateMetaBucket consistentIndex.wp_ConsistentIndex zap.Logger.wp_Info zap.wp_Uint64
    storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_UnsafeSave
    backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID
    schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket mvcc.api.mvccApi_mvccW_alloc_law_holds
    hMS (bootstrapBackend.metaRT0Q_real backend.backend.wp_ReadTx backend.readTx.wp_RLock
      backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange schema.bucket.wp_ID schema.bucket.wp_Name
      schema.bucket.wp_IsSafeRangeBucket) hRS backend.backend.wp_Size backend.backend.wp_SizeInUse
    go_humanize.wp_Bytes zap.wp_Int64 zap.wp_String schema.wp_Validate zap.Logger.wp_Error
    zap.wp_Error backend.backend.wp_Close wp_syncBackendDir

end linkedSel

/-! ### Part 2: Generic `dataR.bootstrapBackend_holdsB_Sel` at `restartDMBSel` and `q = 1/4` -/

namespace etcd_dist
namespace Skel

open Perennial.EtcdGrove.Robust (atCtxD dataBkPath SDK)

section holdsBSel
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-L, I-S, I-W, I-F. **Selected-owner `dataR.bootstrapBackend.specPrQ` at `q = 1/4`** over
`restartDMBSel`, `pendingMd`, `SetBackend.specNC`, `openCertBRSel` (live-only `liveStageR`, no `hooksOk`
or `applyRetired`), and `bornRestartRec_bundle_sel` (retiring `ρ0` to recover full `applyThread`). -/
theorem dataR.bootstrapBackend_holdsB_Sel [HasExt reflectExt]
    (R : ImgR GF) (W : RestartWI GF) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop)
    (WLb : GooseLocalGS GF → GName → Nat → IProp GF)
    [∀ L γf j, Timeless (WLb L γf j)]
    (γ0 γ : SrvRaft) (k0 : Nat) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (rd : Bool)
    (hdd : c.dd = cfg.DataDir') (hwne : cfg.DedicatedWALDir' ≠ [])
    (hγreg : { γ with reg := c.γ.reg } = c.γ)
    (hSD : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γd γf j, R.SD (atCtxD L) γd γf j = SDK (bkImage.srvSnapSd c.γsd γf) j)
    (hWLb : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γf j, WLb L γf j ⊢ R.WLb (atCtxD L) γf j ∨ ImgR.NRB R (atCtxD L) γf)
    (hWlbMono : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γf a b, a ≤ b → (WLb L γf b ⊢ WLb L γf a))
    (hImgEq : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; img L = srvImageM c.γ)
    (hMem : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γw γd, memberReceipt R (atCtxD L) γw γd ⊢ bornMember c L γd)
    (hWlbPost : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γw γf, R.CodeW (atCtxD L) γw γf ⊢ R.CodeW (atCtxD L) γw γf ∗
        □ (∀ p : w64 × w64, (W.newestR γw p ∨ W.tornR γw) -∗ WLb L γf (uint.nat p.1)))
    (hFloorNz : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γw γf, R.CodeW (atCtxD L) γw γf ⊢ R.CodeW (atCtxD L) γw γf ∗ floorNz γf)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C)
    (hso : storage.snapOpensOk)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ThreadBoundLe GF (2 ^ 29))
    (hR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ReceiptBoundLe GF (2 ^ 60))
    (hOn : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF))
    (hSave : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; consistentIndex.UnsafeSave.spec (GF := GF))
    (hPut : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; backend.batchTxBuffered.UnsafePut.spec (GF := GF))
    (hUR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; backend.batchTxBuffered.UnsafeRange.spec (GF := GF))
    (hID : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.ID.spec (GF := GF))
    (hName : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.Name.spec (GF := GF))
    (hSafe : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.IsSafeRangeBucket.spec (GF := GF))
    (hSpecVse : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γw γd γf,
        EtcdGrove.bootstrapBackend.specVseSel (GF := GF) cfg (((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN)
          iprop(W.sdAt γw γd γf ∗ R.CodeW (atCtxD L) γw γf)
          (R.CodeW (atCtxD L) γw γf)
          iprop(False)
          (fun s => iprop(□ (W.newestR γw s ∨ W.tornR γw)))
          (fun j => iprop(SDK (bkImage.srvSnapSd c.γsd γf) (uint.nat j) ∨ snapSaved c.γsd j))
          (fun b => iprop(⌜b = true⌝)) rd)
    (hEx : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      EtcdGrove.bootstrapBackend.existHalfIff.law (GF := GF))
    (hOpenCertSel : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ⊢ openCertBRSel c L) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
      dataStoreB c img eqD L g γd γf (WLb L γf) ∗ □ bootClosed g.γb ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
      (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ snapHB c L g ss)
    dataR.bootstrapBackend.specPrQ R W (restartDMBSel c img eqD WLb γ0 L) cfg γ S rd (1 : Qp).half.half
      (fun ρo γA => srvPr (readNamesAt γ ρo) k0 γA.ph.ls)
      (fun ρo Lk => iprop(⌜∃ L0 γl, Lk = writerLink L0 (readNamesAt γ ρo) k0 γl⌝))
      (fun ρo γA P Hk => srvHkRowProp P (readNamesAt γ ρo) k0 γA.m0.1 Hk)
      (selectedQd c img eqD WLb L rd) := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  haveI := hT
  haveI := hR
  have hγcl : c.γ.cl = γ.cl := by rw [← hγreg]
  have hγboot : c.γ.boot = γ.boot := by rw [← hγreg]
  have hγmt : c.γ.mt = γ.mt := by rw [← hγreg]
  dsimp only
  intro ρo N γw γd γf Lk Ir hwb
  iintro %Φ ⟨#Hpkg, #Hz, %hcfg, Hfg, #Hvoff, #Htp, %hPin, #Hsrl, #Hkv, Hlc, HS, Hcw, HsdAt, Hrcpt, HLB, %hLkEx, #HIr⟩ HΦ
  obtain ⟨L0, γl, rfl⟩ := hLkEx
  let γr : ReadNames := readNamesAt γ ρo
  let γr' : ReadNames := { γr with raft := { γr.raft with raft := { γr.raft.raft with reg := c.γ.reg } } }
  have hraft' : γr'.raft.raft = c.γ := hγreg
  have eHlog : srvRaftLogInv (GF := GF) γr.raft ⊢ srvRaftLogInv (GF := GF) γr'.raft := BIBase.Entails.rfl
  ihave #Hsrl' := eHlog $$ Hsrl
  have eHkv : kvInv (GF := GF) γr.raft γr.kv ⊢ kvInv (GF := GF) γr'.raft γr'.kv := BIBase.Entails.rfl
  ihave #Hkv' := eHkv $$ Hkv
  have hlim : 0 < sint.Z (storage.openLimit cfg) ∧ sint.Z (storage.openLimit cfg) ≤ 2 ^ 57 :=
    ⟨hcfg.2.1, hcfg.2.2.1⟩
  have hfacts : γr'.raft.raft = c.γ ∧ γr'.raft.pre = [] ∧ γr'.raft.ai0 = W64 0 ∧ γr'.kv.c0 = W64 0 ∧
      γr'.kv.ch0 = apply.alarmChain true false false ∧ γr'.kv.log0 = [[], []] ∧ γr'.kv.lt.mt = c.γ.mt :=
    ⟨hraft', rfl, rfl, hPin.1, hPin.2.1, hPin.2.2.1, hPin.2.2.2.trans hγmt.symm⟩
  have hQtrue : ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ (iprop(True) : IProp GF) ==∗ True) :=
    fun _ => by iintro !> %_ %_ - -; imodintro; itrivial
  -- Extract persistent `bornMember`, `W*` provenance split, and `floorNz` before `VSE` consumes `CodeW`
  ihave #Hmem : bornMember c L γd $$ [Hrcpt]
  · iapply hMem γw γd $$ Hrcpt
  icases hWlbPost γw γf $$ Hcw with ⟨Hcw, #HwlPost⟩
  icases hFloorNz γw γf $$ Hcw with ⟨Hcw, #Hfz⟩
  icases HS with ⟨%g, %ss, #Hs, #HclB, Hv, ⟨%pv, Hpc⟩, Hsnap⟩
  obtain ⟨r, odb⟩ := pv
  iunfold snapHB at Hsnap
  icases Hsnap with ⟨%R0, %q, #HpR, Hq, -⟩
  ihave #Hs' := Hs
  iunfold dataStoreB at Hs'
  icases Hs' with ⟨-, ⟨%hg, %hfs, %hfit⟩, #Hh, -⟩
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
    have h1 := cf.ne; rw [hS] at h1; exact h1
  have hlen : cfg.DataDir'.length < 2 ^ 60 := by rw [← hdd]; have := hfit.1; omega
  have hnf : cfg.UnsafeNoFsync' = false := hcfg.2.2.2.2.2.2.1
  -- Split the 8 credits: 3 for first open, 4 for `bornRestartTake_sel` (2 for `runName_closed_sel` + 2 for `takeAtCeiling`), 1 for `Kp`
  icases (lc_split (n := 3) (m := 5)).1 $$ Hlc with ⟨HlcO, HlcR⟩
  icases (lc_split (n := 1) (m := 4)).1 $$ HlcR with ⟨Hlc1, HlcR1⟩
  icases (lc_split (n := 1) (m := 3)).1 $$ HlcR1 with ⟨HlcPin, HlcR2⟩
  icases (lc_split (n := 1) (m := 2)).1 $$ HlcR2 with ⟨Hlc2, HlcR3⟩
  icases (lc_split (n := 1) (m := 1)).1 $$ HlcR3 with ⟨Hlc3, Hlc4⟩
  -- Entry: open `dataStoreB` at `rest none none` with `bootClosed`, get `D0`, `dbCertS`, `optLb`
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod bornRestartEntry c img eqD L g γd γf (WLb L γf) R0 q r odb
    $$ Hnc Hs HclB Hv Hpc HpR Hq with ⟨Hnc, %js, %hs, %D0, ⟨%hfile, %hname, %hodb⟩, Hpc, #Hcert0, #HprovLb, #HpS, Hdbc, Hcp, Hv⟩
  subst hodb
  imod dbCertS_restartImgFacts c.γ γ ρo hγcl hγboot hγmt hPin r D0 $$ Hsrl Hkv Hcert0
    with ⟨#Hdb0, %A0, %u0, %hImg0, #HLb0, #Hmv0, #Hpair0, #Hconf0⟩
  obtain ⟨hD0ne, hm0, hLen0, hRest0, hSt0, hClm0, hAtP0, hAtV0, hCvl0, hCio0, hPurl0⟩ := hImg0
  -- Allocate owner `ρ0` and ghost names for `md0`
  imod dghostVar_alloc (GF := GF) false with ⟨%ρ0, Hl0⟩
  ihave Hl0 : srvLive ρ0 $$ [Hl0]
  · iunfold srvLive; iexact Hl0
  imod token_alloc (GF := GF) with ⟨%γo, Ho⟩
  imod mono_nat_own_alloc (GF := GF) (uint.nat (metaIdx D0)) with ⟨%γc, Hcap, -⟩
  let Out0 : Data → IProp GF := pendingOut ρ0 γc
  imod saved_pred_alloc (GF := GF) (fun x : Data × Data => kbStageIC c g.γb x.1 x.2)
    DFrac.discard DFrac.valid_discard with ⟨%gic, #Hgic⟩
  imod saved_pred_alloc (GF := GF) Out0 DFrac.discard DFrac.valid_discard with ⟨%gout, #Hgout⟩
  -- Pre-allocate replacement owner `ρ1` and ghost names for `bmJ`
  imod dghostVar_alloc (GF := GF) false with ⟨%ρ1, Hl1⟩
  ihave Hl1 : srvLive ρ1 $$ [Hl1]
  · iunfold srvLive; iexact Hl1
  imod ghostVar_alloc (GF := GF) (0 : Ino) with ⟨%γi0, Hi0pin⟩
  imod token_alloc (GF := GF) with ⟨%γo', Ho'⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γc', Hcap', -⟩
  let Out1 : Data → IProp GF := pendingOut ρ1 γc'
  imod saved_pred_alloc (GF := GF) (fun x : Data × Data => kbStageIC c g.γb x.1 x.2)
    DFrac.discard DFrac.valid_discard with ⟨%gic', #Hgic'⟩
  imod saved_pred_alloc (GF := GF) Out1 DFrac.discard DFrac.valid_discard with ⟨%gout', #Hgout'⟩
  imodintro
  iframe Hnc
  let Lk : TLink GF := writerLink L0 γr k0 γl
  let md0 : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF := fun γ0 π0 =>
    pendingMd c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half gic gout γo
  let Qu0 : ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun γ0 _ _ =>
    iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0) (some ρ0)) ∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0))
  let Qc0 : ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun γ0 _ y =>
    iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0) (some ρ0)) ∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) ∗
      onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 js))
  let QcS : ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun γ0 _ y =>
    iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0) (some ρ0)) ∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) ∗
      onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 js))
  let Qc0Out : ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun _ _ y =>
    iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0) (some ρ0)) ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) ∗
      onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 js))
  let QcSOut : ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun _ _ y =>
    iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0) (some ρ0)) ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) ∗
      onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 js))
  let Qs : ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := Qc0Out
  have hnd : ∀ J, hs.cur !! go!"db" ≠ some (.dir J) := by
    intro J hJ
    rcases hfile with h | ⟨i, h⟩ <;> rw [h] at hJ <;> cases hJ
  isimp only [hdd] at HpS Hcp
  ihave HFx := existHalfPre_ofU cfg R0 js q hs (by rw [← hdd]; exact hfit) hnd $$ [Hcp Hdbc]
  · iframe Hos Hsi HpS Hcp Hdbc
  let Qtriv : DA → Unit → IProp GF := fun _ _ => iprop(False)
  -- First open (`newFileM` over `bornOpenGlue_sel` + `dataOpen0KC` + `writer_pending_laws`)
  ihave HnewF : iprop(bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs -∗
      £ 1 -∗ ∀ (γ0 : ApplyNames) (π0 : ApplyPhys),
      inv applyN (consInv γ0 TRow.triv Lk) -∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph -∗
      dghostVar π0.wr (DFrac.own 1) false -∗
      ∀ (P : BParams) (W Pk : BNames → IProp GF),
        newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D0 (Qu0 γ0 π0) (Qc0 γ0 π0) P W Pk (md0 γ0 π0))
      $$ [Hv Hpc Hl0 Ho HlcO Hcap]
  · iintro Hpre HlcO1 %γ0 %π0 #Hinv0 Hcu0 Hwr0
    have hQu : ∀ y : Option (Nat × Nat × Ino) × Ino,
        ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0) (some ρ0)) ∗
        ghostVar g.γpv (1 : Qp).half (r, some D0) ∗
        ghostVar γ0.cur (1 : Qp).half γ0.ph ∗
        ((∃ d, Qtriv d ()) ∨ ⌜true = true ∧ (some D0 : Option Data) ≠ none⌝) ⊢ Qu0 γ0 π0 y := by
      intro _
      iintro ⟨Hv, Hp, Hcu, -⟩
      dsimp only [Qu0]; iframe Hv Hcu Hp
    ihave Hupd := bornOpenGlue_sel cfg c img eqD L g γd γf (WLb L γf) js hs r (some D0) D0
      γo γc ρ0 gic gout γ0 π0 Lk true Qtriv (Or.inl rfl) (Qu0 γ0 π0) (fun y => hQu y)
      $$ Hs Hinv0 Hv Hpc Hcu0 Hl0 Hwr0 Ho [HlcO HlcO1] Hcap [] []
    · iapply (lc_split (n := 3) (m := 1)).2; iframe HlcO HlcO1
    · iintro !> %hn; cases hn
    · iunfold bornClient; iright; isplitr; · ipureintro; exact ⟨rfl, by simp⟩
      iintro !>; iexact HclB
    ihave Hn0 := existHalfPre_openU cfg js hs (fun _ => iprop(True)) hfile $$ [Hpre]
    · isplitl [Hpre]; · iexact Hpre
      imodintro; itrivial
    ihave #Hlaws := writer_pending_laws c γc g.γb ρ0 r (γ0.withPh π0) (1 : Qp).half.half
    icases Hlaws with ⟨#Hst, #Hsy⟩
    dsimp only [md0, pendingMd]
    iapply dataOpen0KC cfg js hs D0 (pendingKB c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half) (fun _ _ => inferInstance)
      (kbStageIC c g.γb) Out0 gic gout γo (config.snapDirOf cfg.DataDir') hnf rfl
      (fun _ => iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0) (some ρ0)) ∗
        ghostVar γ0.cur (1 : Qp).half γ0.ph ∗ ghostVar g.γpv (1 : Qp).half (r, some D0)))
      (Qu0 γ0 π0) (Qc0 γ0 π0) (fun _ => .rfl)
      (fun y => by dsimp only [Qc0]; iintro ⟨⟨Hv, Hcu, Hp⟩, Hn⟩; iframe Hv Hcu Hp Hn)
      (fun _ => iprop(True))
    iframe Hn0 Hgic Hgout Hupd
    isplitr; · iExactEq Hst; rfl
    iExactEq Hsy; rfl
  -- First open's `bootOpenLawRP` via `openCertBRSel_bootOpenLawRP` (discharging `hooksOk` & `applyRetired`)
  ihave #HopenC := hOpenCertSel
  ihave #Himg0M : srvImageM (GF := GF) γr'.raft.raft (metaIdx D0) D0 $$ []
  · rw [hraft']
    iunfold dbCertS at Hcert0
    icases Hcert0 with ⟨#Hi0, -, -⟩
    iunfold srvImageM; iexact Hi0
  ihave #Hlaw0' := openCertBRSel_bootOpenLawRP c L γc g.γb ρ0 r (1 : Qp).half.half gic gout γo cfg
    γr' k0 L0 γl Ir (fun _ _ => iprop(True)) D0 hOn hSave hPut hUR hID hName hSafe hQtrue hlim hfacts $$
    HopenC HclB Himg0M Hsrl' Hkv'
  let PrA : ApplyNames → GMap GoString backend.BktData → IProp GF := fun γA => srvPr γr k0 γA.ph.ls
  have eLaw0 : bootOpenLawRP c.cl (bootP (storage.openLimit cfg)) md0 D0 (writerLink L0 γr' k0 γl) Ir
      (fun _ _ => iprop(True)) (fun γA => srvPr (GF := GF) γr' k0 γA.ph.ls)
      (fun Hk => ∀ γB, srvHkRowProp (GF := GF) (bootP (storage.openLimit cfg)) γr' k0 (metaIdx D0) (Hk γB)) ⊢
    bootOpenLawRP c.cl (bootP (storage.openLimit cfg)) md0 D0 Lk Ir
      (fun _ _ => iprop(True)) PrA
      (fun Hk => ∀ γB, srvHkRowProp (GF := GF) (bootP (storage.openLimit cfg)) γr k0 (metaIdx D0) (Hk γB)) :=
    BIBase.Entails.rfl
  ihave #Hlaw0 := eLaw0 $$ Hlaw0'
  -- Concrete recovery mode family & frames over `pendingMd`
  let bmJ : w64 → Data → ApplyNames → ApplyPhys → Fs.Ino → BModeF HasLC.hasLC GF := fun j _ γA πJ _ =>
    pendingMd c γc' g.γb ρ1 (some (uint.nat j)) γA πJ (1 : Qp).half.half gic' gout' γo'
  let QuJ : w64 → ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun j γA _ y =>
    iprop(⌜y.1 = none⌝ ∗
      ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1)) ∗
      (ghostVar γA.cur (1 : Qp).half.half.half γA.ph ∗
      ghostVar γA.cur (1 : Qp).half.half γA.ph ∗
      monoNatLbOwn γf (uint.nat j)) ∗
      onFs (iprop(∃ h : NamesH, ⌜h.cur !! go!"db" = some (.file y.2)⌝ ∗
        osNames (L := atCtxD L) js (.only [go!"db"]) (.own Qp.quarter) h)))
  let QcJ : w64 → ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun j γA _ y =>
    iprop(ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1)) ∗
      ghostVar γA.cur (1 : Qp).half.half.half γA.ph ∗
      ghostVar γA.cur (1 : Qp).half.half γA.ph ∗
      monoNatLbOwn γf (uint.nat j) ∗
      snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (WLb L γf)) ∗
      □ WLb L γf (uint.nat j) ∗
      (∃ J' : Fs.Ino, onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare y.2 J')))
  let QcJOut : w64 → ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun j _ _ y =>
    iprop(ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1)) ∗
      monoNatLbOwn γf (uint.nat j) ∗
      snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (WLb L γf)) ∗
      □ WLb L γf (uint.nat j) ∗
      (∃ J' : Fs.Ino, onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare y.2 J')))
  let QrJ : w64 → Data → Fs.Ino → IProp GF := fun j _ _ =>
    iprop(∃ i0' : Ino, ghostVar γi0 (1 : Qp).half i0' ∗
      ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none (uint.nat (metaIdx D0)) (γo, i0', r, γc) true (some ρ0)) ∗
      bornInstallReceipt c L γd j)
  let Rk : IProp GF := iprop(£ 1 ∗ £ 1 ∗ £ 1 ∗ £ 1)
  let Kp : IProp GF := iprop(srvLive ρ1 ∗ ghostVar γi0 1 (0 : Ino) ∗ token γo' ∗ monoNatAuthOwn γc' 1 0 ∗ £ 1)
  have hS := hSpecVse γw γd γf N γ.cl D0 (metaIdx D0, metaTermOf D0) Rk Lk Ir
    (fun _ _ => iprop(True)) PrA
    (fun Hk => ∀ γB, srvHkRowProp (GF := GF) (bootP (storage.openLimit cfg)) γr k0 (metaIdx D0) (Hk γB))
    (bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs)
    md0 Qu0 Qc0 QcS Qc0Out QcSOut Qs Kp ((some D0 : Option Data) ≠ none)
    srvRowShare (some (1 : Qp).half)
    bmJ QuJ QcJ QcJOut QrJ PrA
    (fun j Hk => ∀ γB, srvHkRowProp (GF := GF) (bootP (storage.openLimit cfg)) γr k0 j (Hk γB))
    (fun j D => dbCertS c.γ (some (uint.nat j)) D)
    hlen hwne hcfg hwb trivial (by unfold fracRest srvRowShare; exact Qp.half_add_half 1) bootQMono_true
    (bornExistHalf_trueR hEx cfg js hs D0 hname)
  iapply wp_ncfupd_post _ _ rfl
  wp_apply hS $$ [Hfg HFx HnewF Hcw HsdAt HLB Hlc1 HlcPin Hlc2 Hlc3 Hl1 Hi0pin Ho' Hcap' Hlc4] as %bkl %err Hr
  · iframe Hfg HFx HnewF Hcw HsdAt HLB Hz Hvoff Htp
    isplitr; · ipureintro; exact hm0
    isplitr; · rw [← hγcl]; iexact Hlaw0
    isplitr
    · -- `bootSyncLaw` for `md0 γ0 π0`
      iintro %γ0 %π0
      ihave Hsf := bornRestart_syncFrames_sel cfg c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half gic gout γo js
        iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0) (some ρ0)) ∗
          ghostVar γ0.cur (1 : Qp).half γ0.ph ∗ ghostVar g.γpv (1 : Qp).half (r, some D0)) ⟨cf, hcf⟩
      isimp only [bootSyncLaw, md0, pendingMd, hcf] at Hsf
      dsimp only [bootSyncLaw, md0, pendingMd]
      simp only [hcf]
      iintro %y ⟨Hv, Hcu, Hpc, Hn⟩
      imod Hsf $$ %y [Hv Hcu Hpc Hn] with ⟨%n, Hlb, Hw⟩
      · iframe Hv Hcu Hpc Hn
      imodintro; iexists n; iframe Hlb
      iintro Hc
      icases Hw $$ Hc with ⟨⟨Hv, Hcu, Hpc⟩, Hn⟩
      dsimp only [QcS]
      iframe Hv Hcu Hpc Hn
    isplitr
    · iintro !> %γ0 %π0 %y Hy Hnc; imodintro; iframe Hnc Hy
    isplitr
    · iintro !> %γ0 %π0 %y ⟨Hv, Hpc, Hn⟩ Hnc
      dsimp only [Qs, Qc0Out]
      imodintro; iframe Hnc Hv Hpc
      isimp only [onFs_some hcf] at Hn
      isimp only [onFs_some hcf]
      iunfold nameAtFQJD at Hn
      icases Hn with ⟨%R1, %d1, %b1, %dq1, %qc1, %h1, %hp1, #Hi1, #Hs1, Hp1, Hcp1, Hn1, -⟩
      iunfold nameAtFQJ
      iexists R1, d1, b1, dq1, qc1, h1
      iframe Hi1 Hs1 Hp1 Hcp1 Hn1
      ipureintro; exact hp1
    isplitr
    · -- `SwapAu0`: `bornROpen_swap0`
      iintro !> %γ0 %π0 %γB %io %gx %Hk0 %b #Hinv0 Hout Hs0
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        iapply bornROpen_swap0 c img eqD L g γd γf (WLb L γf) js γo γc ρ0 gic gout r (some D0) γ0 π0 Lk
          ⟨W64 0, W64 0, W64 0, false⟩ (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB' => batchLockInv (γ0.withPh (futPhys π0 γB'))
            (metaTMR γ.cl (futPhys π0 γB') γB' (bootP (storage.openLimit cfg)) (Ir γB') (fun _ => iprop(True))))
          cfg.UnsafeNoFsync'
          (fun y => iprop(ghostVar g.γpv (1 : Qp).half (r, some D0) ∗
            onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 js)))
          io (fun γB' => PrA (γ0.withPh (futPhys π0 γB'))) Hk0 $$ Hs Hinv0 Hout Hs0
      · simp only [↓reduceIte]
        iapply bornROpen_swap0 c img eqD L g γd γf (WLb L γf) js γo γc ρ0 gic gout r (some D0) γ0 π0 Lk
          ⟨W64 0, W64 0, W64 0, false⟩ (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB' => batchLockInv (γ0.withPh (futPhys π0 γB'))
            (metaTMR γ.cl (futPhys π0 γB') γB' (bootP (storage.openLimit cfg)) (Ir γB') (fun _ => iprop(True))))
          cfg.UnsafeNoFsync'
          (fun y => iprop(ghostVar g.γpv (1 : Qp).half (r, some D0) ∗
            onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 js)))
          io (fun γB' => PrA (γ0.withPh (futPhys π0 γB'))) Hk0 $$ Hs Hinv0 Hout Hs0
    isplitl [Hl1 Hi0pin Ho' Hcap' Hlc4]; · dsimp only [Kp]; iframe Hl1 Hi0pin Ho' Hcap' Hlc4
    isplitr
    · icases Hpair0 with (%h0 | #Hc)
      · ileft; ipureintro; exact h0
      · iright; iintro !>; iexact Hc
    isplitl [Hlc1 HlcPin Hlc2 Hlc3]; · dsimp only [Rk]; iframe Hlc1 HlcPin Hlc2 Hlc3
    isplitr
    · -- Uniform recovery wand (`uint.Z (metaIdx D0) < uint.Z p.1`)
      iintro %p %i0 %γoB %P0 %W0 %Pk0 %γ0 %π0 %Hk0 ⟨%hlt, -, -⟩ #HinvA Htk #Hpp
        ⟨Hlc1, HlcPin, Hlc2, Hlc3⟩ ⟨Hl1, Hi0pin, Ho', Hcap', Hlc4⟩ #Htag Hout Hlc5 Hnc
      let γA := γ0.withPh (futPhys π0 γoB)
      isimp only [storage.openOutM, md0, pendingMd] at Hout
      icases Hout with ⟨#Hci, ⟨%oc, Hv, Hpc, Hname⟩, -, HinoP⟩
      iunfold cmtInvKc at Hci
      icases Hci with ⟨-, -, -, -, -, -, #Hlast0⟩
      have hltN : uint.nat (metaIdx D0) < uint.nat p.1 := by
        dsimp only at hlt; have := uint_nat_eq (metaIdx D0); have := uint_nat_eq p.1; omega
      have hp_ne : p.1 ≠ W64 0 := by intro h0; rw [h0] at hltN; simp at hltN
      imod bornRestartTake_sel c img eqD L g γd γf (WLb L γf) js i0 γo γc ρ0 r D0
          (config.snapDirOf cfg.DataDir') htrans p.1 hltN
        $$ Hs HclB Hv Hpc [Hname] Htk Hlc1 HlcPin Hlc2 Hlc3 Hnc
        with ⟨Hnc, Hname, -, #HdirJ, %Dj, %js', %isrc, Hv, #Hip, #Hlit, #HimgJ, #HsvJ, Hheld⟩
      · iExactEq Hname; rfl
      isimp only [md0, pendingMd, BModeF.at, BMode.tagOf] at Htag
      ihave Hbp := dataBPathQU γoB.db (config.backendPathOf cfg.DataDir') i0 js $$ [Hname HinoP]
      · iframe HinoP; iExactEq Hname; rfl
      ihave #HsrvJ : srvImageM c.γ p.1 Dj $$ []
      · rw [← hImgEq]; iexact HimgJ
      ihave #HonJ : srvImageOn c.γ p.1 Dj $$ []
      · iunfold srvImageM at HsrvJ; iexact HsrvJ
      icases srvImageOn_meta_ci c.γ p.1 Dj $$ HonJ with ⟨%hmJ, #HciJ⟩
      ihave %hliveJ := srvImageOn_dbLive c.γ p.1 Dj hp_ne $$ HonJ
      ihave #HonJγ : srvImageOn γ p.1 Dj $$ []
      · iapply srvImageOn_congr c.γ γ hγcl hγboot hγmt p.1 Dj $$ HonJ
      imod srvImageOn_confRowW γ p.1 Dj $$ [$Hsrl $HonJγ] with #HconfJγ
      ihave #HconfJ : iprop(∃ m : Membership, confAt c.γ.cl (uint.nat p.1) m ∗ confRowW c.γ.cl p.1 Dj m) $$ []
      · rw [hγcl]; iexact HconfJγ
      have hmiJ : metaIdx Dj = p.1 := metaIdx_of_metaIs hmJ
      have hidxJ : uint.nat p.1 = uint.nat (metaIdx Dj) := by rw [hmiJ]
      ihave #HcertJ := bornInstall_certificate c p.1 Dj hidxJ $$ [$HsrvJ $HconfJ]
      ihave #HwlJ : □ WLb L γf (uint.nat p.1) $$ []
      · iintro !>; iapply HwlPost $$ %p Hpp
      imod mono_nat_own_update (GF := GF) (γ := γc') (uint.nat (metaIdx Dj)) (Nat.zero_le _) $$ Hcap'
        with ⟨Hcap', #HcapLb'⟩
      ihave #HimgJM : srvImageM (GF := GF) γr'.raft.raft (metaIdx Dj) Dj $$ []
      · rw [hraft', hmiJ]; iunfold srvImageM; iexact HonJ
      ihave #HlawJ' := openCertBRSel_bootOpenLawRFP c L γc' g.γb ρ1 (some (uint.nat p.1)) (1 : Qp).half.half
        gic' gout' γo' cfg γr' k0 L0 γl Ir (fun _ _ => iprop(True)) Dj
        hOn hSave hPut hUR hID hName hSafe hQtrue hlim hfacts $$
        HopenC HclB HimgJM Hsrl' Hkv'
      have eLawJ : bootOpenLawRFP c.cl (bootP (storage.openLimit cfg)) (bmJ p.1 Dj) Dj (writerLink L0 γr' k0 γl) Ir
          (fun _ _ => iprop(True)) (fun γA => srvPr (GF := GF) γr' k0 γA.ph.ls)
          (fun Hk => ∀ γB, srvHkRowProp (GF := GF) (bootP (storage.openLimit cfg)) γr' k0 (metaIdx Dj) (Hk γB)) ⊢
        bootOpenLawRFP c.cl (bootP (storage.openLimit cfg)) (bmJ p.1 Dj) Dj Lk Ir
          (fun _ _ => iprop(True)) PrA
          (fun Hk => ∀ γB, srvHkRowProp (GF := GF) (bootP (storage.openLimit cfg)) γr k0 p.1 (Hk γB)) := by
        rw [hmiJ]; exact BIBase.Entails.rfl
      ihave #HlawJ := eLawJ $$ HlawJ'
      isimp only [hdd] at Hheld
      ihave Hheld' := storage.snapHeldQ_frame (snap.snapDBPath (config.snapDirOf cfg.DataDir') p.1)
          (1 : Qp).half js' (fun i' => iprop(⌜i' = isrc⌝)) (dbCertS c.γ (some (uint.nat p.1)) Dj)
        $$ [$Hheld $HcertJ]
      imodintro
      iframe Hnc Hpp
      iexists Dj, (1 : Qp).half, some (1 : Qp).half, js', (fun i' => iprop(⌜i' = isrc⌝))
      iframe Hheld'
      isplitr
      · ipureintro; exact ⟨by unfold fracRest; exact Qp.half_add_half 1, hso⟩
      isplitr; · ipureintro; exact hmJ
      isplitr; · rw [← hγcl]; iexact HciJ
      isplitr; · iexact HIr
      isplitr; · iintro %_; itrivial
      -- Recovery continuation taking `(πJ, HwrJ, Hcu8)`
      iintro %πJ - HwrJ Hcu8 Hnc
      imod ghostVar_update i0 $$ Hi0pin with Hi0pin
      icases ghostVar_halves γi0 i0 $$ Hi0pin with ⟨Hi0a, Hi0b⟩
      ihave #Hlast0A : cmtInvLastR γoB P0 (W0 γoB) (Pk0 γoB) (Pk0 γoB) (PrA γA) i0
          (pendingKB c γc g.γb ρ0 r γA γA.ph (1 : Qp).half.half) γo (Hk0 γoB) $$ []
      · iExactEq Hlast0; rfl
      imod bornRestartRec_bundle_sel c img eqD L cfg g γd γf (WLb L γf) (hWlbMono γf) hdd hnf hImgEq
          γA πJ Lk γo γc ρ0 r i0 js js' isrc (uint.nat (metaIdx D0))
          γoB P0 (W0 γoB) (Pk0 γoB) (Pk0 γoB) (PrA γA) (Hk0 γoB)
          γo' γc' ρ1 gic' gout' p.1 Dj hliveJ hltN hg
        $$ Hs HclB HinvA Hcu8 Hl1 HwrJ Hv Hmem Hlast0A Hbp Hip Hlit HimgJ HsvJ HcertJ HdirJ HwlJ Hfz
          Ho' Hcap' HcapLb' Hgic' Hgout' Hlc4 Hlc5 with HbkRec
      imodintro
      iframe Hnc
      isplitr; · rw [← hγcl]; iexact HlawJ
      isplitl [HbkRec Hi0a Hi0b]
      · -- Pin `i0` across `renStep` → `newFileM` via `γi0`
        iintro %P %W %Pk
        ihave Hb := HbkRec $$ %P %W %Pk
        iunfold bkRecPartsQ at Hb
        iunfold bkRecPartsQ
        icases Hb with ⟨%J0, Hbp0, Hren0, Hopen0⟩
        iexists J0
        iframe Hbp0
        isplitl [Hren0 Hi0a]
        · iintro %D0' #Hrc #Hcl #Hst
          isimp only [md0, pendingMd, BModeF.at, BMode.tagOf] at Hrc
          ihave Hr := Hren0 $$ %D0' Hrc Hcl Hst
          iunfold renStep at Hr
          iunfold renStep
          icases Hr with (%hn | Hr)
          · ileft; ipureintro; exact hn
          iright
          isimp only [onFs_eq] at Hr
          isimp only [onFs_eq]
          iintro %R1 %d1 %bs %bt %i1 %old %h1 %hd1 %l1 %l2 %hp Hsrc Hdst HF
          ihave Hau := Hr $$ %R1 %d1 %bs %bt %i1 %old %h1 %hd1 %l1 %l2 %hp Hsrc Hdst HF
          let A := iprop(osNames (L := atCtxD L) J0 (.only [bs]) (.own (fracPlus l1 (some (1 : Qp).half))) h1 ∗
            osNames (L := atCtxD L) J0 (.only [bt]) (.own (fracPlus l2 (some (1 : Qp).half))) hd1)
          let B := renFileOut (hG := hG) J0 J0 i1 (.only [bs]) (.only [bt]) bs bt h1 hd1
            (.own (fracPlus l1 (some (1 : Qp).half))) (.own (fracPlus l2 (some (1 : Qp).half)))
          let Qren := fun o => iprop(renFileOut (hG := hG) J0 J0 i1 (.only [bs]) (.only [bt]) bs bt h1 hd1
            (.own l1) (.own l2) o ∗
            (⌜o.isSome = true⌝ -∗
              ghostVar g.γv (1 : Qp).half
                (BornPh.running (some p.1) none (uint.nat (metaIdx D0)) (γo, i0, r, γc) true (some ρ0)) ∗
              bornInstallReceipt c L γd p.1))
          iapply osAUnc_coiter (L := atCtxD L) A B _ iprop(ghostVar γi0 (1 : Qp).half i0 ∗ osAUnc (L := atCtxD L) A B Qren osAuMask) osAuMask $$ [] [Hi0a Hau]
          · iintro !> ⟨Hi0a, Hau⟩
            ihave Hp := osAUnc_unfold (L := atCtxD L) A B Qren osAuMask $$ Hau
            unfold osAUncPre
            iintro Hnc
            imod Hp $$ Hnc with ⟨Hα, Hnc, Hcl⟩
            imodintro
            iframe Hα Hnc
            isplit
            · icases Hcl with ⟨Hab, -⟩
              iintro Hα
              imod Hab $$ Hα with Hau
              imodintro; dsimp only; iframe Hi0a Hau
            · icases Hcl with ⟨-, Hco⟩
              iintro %o Ho
              imod Hco $$ %o Ho with ⟨Hout, Hq⟩
              imodintro
              isplitl [Hout]; · iExactEq Hout; rfl
              iintro %ho
              icases Hq $$ %ho with ⟨Hv', #Hrec'⟩
              dsimp only [QrJ]
              iexists i0
              iframe Hi0a Hv' Hrec'
          · iframe Hi0a Hau
        · iintro %is Hfid Htag'
          iapply Hopen0 $$ %is [Hfid Hi0b] Htag'
          iunfold fileAtID at Hfid
          iunfold fileAtID
          isimp only [onFs_some hcf] at Hfid
          isimp only [onFs_some hcf]
          icases Hfid with ⟨Hnf, %i0', Hi0a, Hv', #Hrec'⟩
          icases ghostVar_agree γi0 _ _ _ _ $$ Hi0a Hi0b with %hi0eq
          subst i0'
          iframe Hnf Hv' Hrec'
      · -- `SwapAu1`: `bornRun_swap1`
        iintro %is %i1 %γB2 %gxJ %HkJ Hout Hst8
        iapply bornRun_swap1 c img eqD L g γd γf (WLb L γf) (uint.nat p.1) γo' γc' ρ1 gic' gout'
          (some (uint.nat p.1)) γA πJ Lk ⟨metaIdx D0, metaIdx D0, W64 0, false⟩
          (config.backendPathOf cfg.DataDir') γB2 (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gxJ)
          (fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
            (metaTMR γ.cl (futPhys πJ γB') γB' (bootP (storage.openLimit cfg)) (Ir γB') (fun _ => iprop(True))))
          cfg.UnsafeNoFsync'
          (fun y => iprop(monoNatLbOwn γf (uint.nat p.1) ∗
            snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (WLb L γf)) ∗
            □ WLb L γf (uint.nat p.1) ∗
            (∃ J' : Fs.Ino, onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare y.2 J'))))
          i1 (fun γB' => PrA (γA.withPh (futPhys πJ γB'))) HkJ $$ Hs HinvA Hout Hst8
    isplitr; · iexact HIr
    iintro %_; itrivial
  -- Postcondition
  icases Hr with (%herr | ⟨%herr, Hcw, (⟨Hfalse, -⟩ | ⟨%p, #Hpp, %bk, %γA, %cil, %d, %Dn, Hbk, %hpp, ⟨%co, Hsn⟩, Hwb, Hbranch⟩)⟩)
  · iintro Hnc; imodintro; iframe Hnc; iapply HΦ; ileft; ipureintro; exact herr
  · iintro Hnc; iexfalso; iexact Hfalse
  obtain ⟨hbeF, hbeT, hbd, hdP⟩ := hpp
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
  icases Hbranch with (⟨⟨%hle, %hDn, %hγm0⟩, ⟨Hlc1, HlcPin, -, -⟩, -, %γ0, %π0, %i0, %Hk0, %hγA, Hrows, Hnew⟩ |
                       ⟨⟨%hlt, %hγm0⟩, #Hcert1, -, %γA0, %πJ, %Hk1, %is, %i1, %hγA, Hrows, Hnew⟩)
  · -- Kept arm (`uint.Z p.1 ≤ uint.Z (metaIdx D0)`, `Dn = D0`, `owner = some ρ0`)
    subst Dn
    iintro Hnc
    iunfold bootBackendRowsRXQ at Hrows
    icases Hrows with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, #Hrt0, #H12, H13, H14, H15, H16, Hpath, H18⟩
    isimp only [hbeTrue, cond, storage.openOutM, md0, pendingMd] at Hpath
    icases Hpath with ⟨#Hci, ⟨%oc, Hv, Hpc, Hname⟩, -, HinoP⟩
    ihave #Hguard : selectedWriterB c g.γb (γo, i0, r, γc) d.γB ρ0 γA $$ []
    · iunfold selectedWriterB
      iexists d.P, mvcc.api.mvccW d.gx,
        batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB)),
        batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB)),
        PrA γA, kbStageIC c g.γb, Hk0 d.γB, gic, gout
      iExactEq Hci; rw [hγA.1]; rfl
    imod bornROpen_runName_closed_sel c img eqD L g γd γf (WLb L γf) js i0 γo γc ρ0 r (some D0) D0
        (config.snapDirOf cfg.DataDir') htrans
      $$ Hs HclB Hv Hpc Hlc1 HlcPin [Hname] Hnc with ⟨Hnc, Hname, #Hfl, #Hdir, Hv⟩
    · iright; isplitr; · ipureintro; simp
      iExactEq Hname; rfl
    isimp only [md0, pendingMd, BModeF.at, BMode.tagOf] at Hnew
    iunfold bootBackendNewInMSel at Hnew
    icases Hnew with ⟨Hnk, Hck⟩
    iunfold backend.newPostKMIn at Hnk
    icases Hnk with ⟨Hnk1, #Hsc, Hnk3⟩
    ihave #Htag : tagIno d.γB.db (some i0) $$ []
    · iapply isStopChansM_tagInoR d.γB d.P _ _ d.be (some i0) (PrA γA) $$ Hsc
    ihave Hbp := dataBPathQU d.γB.db (config.backendPathOf cfg.DataDir') i0 js $$ [Hname HinoP]
    · iframe HinoP; iExactEq Hname; rfl
    ihave HnewIn := bootBackendNewIn_of_newPostKMIn γ.cl N γA d D0 (some i0) Ir (Pr := PrA γA) (Hk := Hk0 d.γB)
      $$ [Hnk1 Hnk3 Hck]
    · iframe Hck; iunfold backend.newPostKMIn; iframe Hnk1 Hsc Hnk3
    imodintro
    iframe Hnc
    iapply HΦ
    iright
    isplitr; · ipureintro; exact herr
    iframe Hcw
    iexists bk, γA, cil, d, D0, i0, r, so, A0, u0, Hk0 d.γB
    iframe Hbk HsnapOpt Hwb HnewIn Hdb0 Hrt0 HLb0 Hmv0 Hpair0 Hconf0
    isplitr; · ipureintro; exact ⟨hbeTrue, hbd, by rw [hγm0]⟩
    isplitr; · ipureintro; exact hshape_so
    isplitr; · rw [hpair_so]; iexact Hpp
    isplitr
    · ipureintro; rw [hpair_so]; have := uint_nat_eq p.1; have := uint_nat_eq (metaIdx D0); omega
    isplitl [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H13 H14 H15 H16 Hbp H18]
    · iunfold bootBackendRowsRXQ
      iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 Hrt0 H12 H13 H14 H15 H16 H18
      iexists js; iexact Hbp
    isplitr; · ipureintro; dsimp only; rw [hdP, hγm0]; exact hγA.2.2 d.γB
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
    iunfold selectedQd
    ihave %hbackend := H12
    ihave Hrd : ⌜γA.rd = rd⌝ $$ []
    · ipureintro; exact hbackend.2.2.2.2
    iframe Hrd
    iunfold selectedActive
    ihave Hclosed : iprop(∃ g' : DataGB, ⌜gnAtB g' γf⌝ ∗ bootClosed g'.γb) $$ []
    · iexists g; iframe HclB; ipureintro; exact hg
    iframe Hmem Hfz Hclosed
    iunfold selectedRunCode
    iframe Hfl Hdir
    iexists ρ0
    iexists g, uint.nat (metaIdx D0), (γo, i0, r, γc)
    iframe Hs Hv Hguard
    ipureintro; exact ⟨hg, rfl, Nat.le_refl _⟩
  · -- Recovery arm (`uint.Z (metaIdx D0) < uint.Z p.1`, `Dn = Dj`, `owner = some ρ1`)
    iintro Hnc
    iunfold bootBackendRowsRXQ at Hrows
    icases Hrows with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, #Hrt0, #H12, H13, H14, H15, H16, Hpath, H18⟩
    isimp only [storage.openOutM, bmJ, pendingMd] at Hpath
    icases Hpath with ⟨#Hci1, ⟨%oc1, Hv1, #Hfl1, #Hdir1, #Hwl1, ⟨%J1, Hname1⟩⟩, -, HinoP⟩
    ihave #Hguard : selectedWriterB c g.γb (γo', i1, some (uint.nat p.1), γc') d.γB ρ1 γA $$ []
    · iunfold selectedWriterB
      iexists d.P, mvcc.api.mvccW d.gx,
        batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB)),
        batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB)),
        PrA γA, kbStageIC c g.γb, Hk1 d.γB, gic', gout'
      iExactEq Hci1; rw [hγA.1]; rfl
    imod dbCertS_restartImgFacts c.γ γ ρo hγcl hγboot hγmt hPin (some (uint.nat p.1)) Dn
      $$ Hsrl Hkv Hcert1 with ⟨#Hdb1, %A1, %u1, %hImg1, #HLb1, #Hmv1, #Hpair1, #Hconf1⟩
    obtain ⟨-, hm1, hLen1, hRest1, hSt1, hClm1, hAtP1, hAtV1, hCvl1, hCio1, hPurl1⟩ := hImg1
    have hidx1 : metaIdx Dn = p.1 := metaIdx_of_metaIs (by rw [← hγm0]; exact hbd.1)
    isimp only [bmJ, pendingMd, BModeF.at, BMode.tagOf] at Hnew
    iunfold bootBackendNewInMSel at Hnew
    icases Hnew with ⟨Hnk, Hck⟩
    iunfold backend.newPostKMIn at Hnk
    icases Hnk with ⟨Hnk1, #Hsc1, Hnk3⟩
    ihave #Htag1 : tagIno d.γB.db (some i1) $$ []
    · iapply isStopChansM_tagInoR d.γB d.P _ _ d.be (some i1) (PrA γA) $$ Hsc1
    ihave Hbp := dataBPathQU d.γB.db (config.backendPathOf cfg.DataDir') i1 J1 $$ [Hname1 HinoP]
    · iframe HinoP; iExactEq Hname1; rfl
    ihave HnewIn := bootBackendNewIn_of_newPostKMIn γ.cl N γA d Dn (some i1) Ir (Pr := PrA γA) (Hk := Hk1 d.γB)
      $$ [Hnk1 Hnk3 Hck]
    · iframe Hck; iunfold backend.newPostKMIn; iframe Hnk1 Hsc1 Hnk3
    imodintro
    iframe Hnc
    iapply HΦ
    iright
    isplitr; · ipureintro; exact herr
    iframe Hcw
    iexists bk, γA, cil, d, Dn, i1, some (uint.nat p.1), so, A1, u1, Hk1 d.γB
    iframe Hbk HsnapOpt Hwb HnewIn Hdb1 Hrt0 HLb1 Hmv1 Hpair1 Hconf1
    isplitr; · ipureintro; exact ⟨hbeTrue, hbd, by rw [hγm0, hidx1]⟩
    isplitr; · ipureintro; exact hshape_so
    isplitr; · rw [hpair_so]; iexact Hpp
    isplitr; · ipureintro; rw [hpair_so, hidx1]; exact Nat.le_refl _
    isplitl [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H13 H14 H15 H16 Hbp H18]
    · iunfold bootBackendRowsRXQ
      iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 Hrt0 H12 H13 H14 H15 H16 H18
      iexists J1; iexact Hbp
    isplitr; · ipureintro; dsimp only; rw [hdP, hγm0]; exact hγA.2 d.γB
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
    iunfold selectedQd
    ihave %hbackend := H12
    ihave Hrd : ⌜γA.rd = rd⌝ $$ []
    · ipureintro; exact hbackend.2.2.2.2
    iframe Hrd
    iunfold selectedActive
    ihave Hclosed : iprop(∃ g' : DataGB, ⌜gnAtB g' γf⌝ ∗ bootClosed g'.γb) $$ []
    · iexists g; iframe HclB; ipureintro; exact hg
    iframe Hmem Hfz Hclosed
    iunfold selectedRunCode
    rw [hidx1]
    iframe Hfl1 Hdir1
    iexists ρ1
    iexists g, uint.nat p.1, (γo', i1, some (uint.nat p.1), γc')
    iframe Hs Hv1 Hguard
    ipureintro; exact ⟨hg, rfl, Nat.le_refl _⟩

end holdsBSel

/-! ### Part 3: Member-level linking (`X04.restart_backend_Sel` and `X04.restart_walk_Sel`) -/

section memberSel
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
open WalKeepR
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- I-S, I-L. Keep the exact writer returned by the member's backend open. -/
abbrev memberSelectedQd (a : Inputs) (L : GooseLocalGS etcdDistGF) :=
  selectedQd (GF := etcdDistGF) (memberDataNU c d bl i) (image c d bl) sameImage
    (codeLbStar c d i (pinInputs a)) L true

/-- I-B, I-L, I-S, I-W, I-F. **Selected-owner restart backend at the member (`specPrQ` at `q = 1/4`)**:
ports both `md0` and `bmJ` and `SetBackend.specNC` on WAL lead 91's combined base (`5605faadfc8`),
retiring `ρ0` to recover full `applyThread` at `bmJ`'s mutating swap, discharging `hooksOk` and
`applyRetired` via `openCertBRSel_bootOpenLawRP`/`RFP`, and leaving only `hso` and live-only
`hOpenCertSel : ⊢ openCertBRSel`. -/
theorem restart_backend_Sel [HasExt reflectExt] (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (r : GName)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hc : (member c d bl i (pinInputs a)).cfgOk cfg)
    (hso : storage.snapOpensOk)
    (hOpenCertSel : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ⊢ openCertBRSel (memberDataNU c d bl i) L) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let R := member c d bl i (pinInputs a)
    let C := memberDataNU c d bl i
    let γ := { c.γ with reg := r }
    let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
      dataStoreB C (image c d bl) sameImage L g γd γf (codeLbStar c d i (pinInputs a) L γf) ∗ □ bootClosed g.γb ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
      (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ snapHB C L g ss)
    dataR.bootstrapBackend.specPrQ R (seamWI c d bl i L cfg)
      (restartDMBSel C (image c d bl) sameImage (codeLbStar c d i (pinInputs a)) c.γ L) cfg γ S true (1 : Qp).half.half
      (fun ρo γA => srvPr (readNamesAt γ ρo) c.γ.boot.length γA.ph.ls)
      (fun ρo Lk => iprop(⌜∃ L0 γl, Lk = writerLink L0 (readNamesAt γ ρo) c.γ.boot.length γl⌝))
      (fun ρo γA P Hk => srvHkRowProp P (readNamesAt γ ρo) c.γ.boot.length γA.m0.1 Hk)
      (memberSelectedQd c d bl i a L) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have hT : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by rw [ht]; unfold etcdThreads; omega⟩
  have hR : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at hb; omega⟩
  have hdd : (memberDataNU c d bl i).dd = cfg.DataDir' := hc.1.symm
  have hwne : cfg.DedicatedWALDir' ≠ [] := by rw [hc.2]; unfold srvWalDirOf; simp
  haveI : ∀ L' γf j, Timeless (codeLbStar c d i (pinInputs a) L' γf j) := fun L' γf => codeLbStar_timeless c d i a L' γf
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
          codeLbStar c d i (pinInputs a) L γf (uint.nat p.1)) := by
    intro γw γf
    iintro Hcw
    ihave Hcw' : codeW c d bl i L γw γf $$ [Hcw]
    · iExactEq Hcw; rfl
    icases codeW_newest_walLbF c d bl i L γw γf $$ Hcw' with ⟨Hcw', #Hnw⟩
    icases codeW_tornNR c d bl i L γw γf $$ Hcw' with ⟨Hcw', #Htn⟩
    isplitl [Hcw']
    · iExactEq Hcw'; rfl
    iintro !> %p (Hn | Ht)
    · isimp only [seamWI] at Hn
      iunfold codeLbStar
      ileft
      simp only [pinInputs]
      iapply Hnw $$ %p Hn
    · isimp only [seamWI] at Ht
      iunfold codeLbStar
      iright
      dsimp only [nrBOf, memberNr]
      iapply Htn $$ Ht
  have hFloorNz : ∀ γw γf, (member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf ⊢
      (member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf ∗ floorNz γf := by
    intro γw γf
    iintro Hcw
    ihave Hcw' : codeW c d bl i L γw γf $$ [Hcw]
    · iExactEq Hcw; rfl
    icases codeW_floorNz c d bl i L γw γf $$ Hcw' with ⟨Hcw', #Hfz⟩
    iframe Hfz
    iExactEq Hcw'; rfl
  have hWlbMono : ∀ γf j k, j ≤ k →
      (codeLbStar c d i (pinInputs a) L γf k ⊢ codeLbStar c d i (pinInputs a) L γf j) := by
    intro γf j k hjk
    dsimp only [codeLbStar, pinInputs]
    iintro (Hl | Hr)
    · ileft; iapply walLbF_mono walOf γf j k hjk $$ Hl
    · iright; iexact Hr
  have hSpecVse : ∀ γw γd γf,
      EtcdGrove.bootstrapBackend.specVseSel (GF := etcdDistGF) cfg (((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN)
        iprop((seamWI c d bl i L cfg).sdAt γw γd γf ∗ (member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf)
        ((member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf)
        iprop(False)
        (fun s => iprop(□ ((seamWI c d bl i L cfg).newestR γw s ∨ (seamWI c d bl i L cfg).tornR γw)))
        (fun j => iprop(SDK (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) (uint.nat j) ∨
          snapSaved (memberDataNU c d bl i).γsd j))
        (fun b => iprop(⌜b = true⌝)) true := fun γw γd γf =>
    wp_bootstrapBackendVseSel cfg
      iprop((seamWI c d bl i L cfg).sdAt γw γd γf ∗ (member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf)
      ((member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf)
      iprop(False)
      (fun s => iprop(□ ((seamWI c d bl i L cfg).newestR γw s ∨ (seamWI c d bl i L cfg).tornR γw)))
      (w06Tk c d bl i L γf)
      (fun b => iprop(⌜b = true⌝))
      (w06_vse c d bl i (pinInputs a) L cfg hc γw γd γf)
  exact dataR.bootstrapBackend_holdsB_Sel (member c d bl i (pinInputs a)) (seamWI c d bl i L cfg)
    (memberDataNU c d bl i) (image c d bl) sameImage (codeLbStar c d i (pinInputs a)) c.γ { c.γ with reg := r }
    c.γ.boot.length L cfg true hdd hwne rfl (fun _ _ _ => rfl)
    (fun γf j => by
      iunfold codeLbStar
      iintro (H | H)
      · ileft; iExactEq H; rfl
      · iright; iunfold ImgR.NRB; iExactEq H; rfl)
    hWlbMono rfl hMem hWlbPost hFloorNz
    (fun _ _ _ h1 h2 => h1.trans h2) hso hT hR
    storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_UnsafeSave
    backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange
    schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
    hSpecVse (fresh_exist_half L) hOpenCertSel

/-- I-B, I-L, I-S, I-W, I-F, I-CU. **First integration boundary (`bootstrapBackend` → `BootRestartWalk`)**:
composes `X04.restart_backend_Sel` directly into `walFromSnapR_wpQ` on WAL lead 91's combined member
(`restart_wal_open`, `restart_toC`, `walCatchUpCUG_linked`, `restart_rows`, `walkR.callees_linked`),
exercising `bootMetaAtRT0Q`, `realBRAtQ`, `realMRAtQ`, `mrReadTx_realAtQ`, `bcsBuild_realAtQ`,
`borrowBR_realAtQ`, and `SetRaftTerm` all the way to `bootBackendRowsRAtXQ ... (1/4)`. -/
theorem restart_walk_Sel [HasExt reflectExt] (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (r : GName)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hbl : 0 < c.γ.cl.bootLen)
    (hc : (member c d bl i (pinInputs a)).cfgOk cfg)
    (hfnc : cfg.ForceNewCluster' = false)
    (hns : cfg.UnsafeNoFsync' = false)
    (hso : storage.snapOpensOk)
    (hOpenCertSel : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ⊢ openCertBRSel (memberDataNU c d bl i) L)
    (ρo : ReqNames) (N : Nat) (γw γd γf lw γl : GName) (Ir : backend.BNames → IProp etcdDistGF)
    (hwb : N + 7 + bootWB ≤ backend.wbInit) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let R := member c d bl i (pinInputs a)
    let W := seamWI c d bl i L cfg
    let C := memberDataNU c d bl i
    let DM := restartDMBSel C (image c d bl) sameImage (codeLbStar c d i (pinInputs a)) c.γ L
    let γ := { c.γ with reg := r }
    let Lk : TLink etcdDistGF := writerLink (srvLink (GF := etcdDistGF) γ lw) (readNamesAt γ ρo) c.γ.boot.length γl
    let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
      dataStoreB C (image c d bl) sameImage L g γd γf (codeLbStar c d i (pinInputs a) L γf) ∗ □ bootClosed g.γb ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
      (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ snapHB C L g ss)
    {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        ⌜bootCfgOk cfg⌝ ∗ (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := etcdDistGF)⌝ ∗ srvTermPos γ.cl ∗ ⌜RestartTmp.kvPin γ ρo.rd.kv⌝ ∗
        □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗ □ kvInv ⟨γ, [], W64 0⟩ ρo.rd.kv ∗ £ 8 ∗
        S γd γf ∗ R.CodeW (atCtx L) γw γf ∗ □ W.sdAt γw γd γf ∗ memberReceipt R (atCtx L) γw γd ∗
        Lk.B ∗ □ (∀ γB : backend.BNames, Ir γB) }}
      (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        ⌜err ≠ GoInterface.nil⌝ ∨
        (⌜err = GoInterface.nil⌝ ∗
          ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (dB : mvcc.KBReal) (Dn : backend.Data)
            (i0 : Fs.Ino) (Hk : backend.Data → IProp etcdDistGF),
            memberSelectedQd c d bl i a L γA γd γf dB.γB i0 Dn ∗
            ⌜srvHkRowProp dB.P (readNamesAt γ ρo) c.γ.boot.length γA.m0.1 Hk⌝ ∗
            (WP (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bkl))
            {{ rv, ∃ (bw : Loc) (v : bootstrappedWAL) (h : WalH etcdDistGF) (σ : StorContents) (Hs : WalHist) (cid : w64),
                  ⌜rv = PairV #bw #(GoInterface.nil)⌝ ∗
                  bw ↦ v ∗ ⌜v.lg' = cfg.Logger' ∧ v.haveWAL' = true⌝ ∗ bkl ↦ bk ∗
                  bootBackendRowsRAtXQ cfg bk γA (1 : Qp).half.half cil dB γ.cl σ.hs.Term'
                    (∃ J : Fs.Ino, backend.bPathQ dB.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J) Lk true ∗
                  bootBackendNewIn γ.cl N γA dB Dn (some i0) (Ir := Ir)
                    (Pr := srvPr (readNamesAt γ ρo) c.γ.boot.length γA.ph.ls) (Hk := Hk) ∗
                  wal.restartOkL cfg (memberIdD d i) cid v.w' h σ Hs ∗ (∃ qp, walAreaHeld h.toWalA qp) ∗
                  walRecRows (memberIdD d i) cid σ v ∗
                  ⌜walReadFacts σ ∧ (σ.b = 0 → σ.base.term' = W64 0) ∧ σ.b ≤ uint.nat (metaIdx Dn) ∧
                    uint.nat (metaIdx Dn) ≤ σ.commit ∧ (uint.nat (metaIdx Dn) = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
                    γ.cl.bootLen ≤ σ.commit⌝ ∗
                  W.WOh γw v.w' h σ Hs (metaIdx Dn) ∗ srvRtCert γ.cl (metaIdx Dn) σ.hs.Term' }})) }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI : MemStorReg etcdDistGF := ⟨r⟩
  let R := member c d bl i (pinInputs a)
  let W := seamWI c d bl i L cfg
  let γ := { c.γ with reg := r }
  let Lk : TLink etcdDistGF := writerLink (srvLink (GF := etcdDistGF) γ lw) (readNamesAt γ ρo) c.γ.boot.length γl
  iintro %Φ ⟨#Hpkg, #Hz, %hcfg, Hfg, #Hvoff, #Htp, %hPin, #Hsrl, #Hkv, Hlc, HS, Hcw, #HsdAt, Hrcpt, HLB, #HIr⟩ HΦ
  have hBoot := restart_backend_Sel c d bl i a L cfg r ht hb hc hso hOpenCertSel ρo N γw γd γf Lk Ir hwb
  wp_apply hBoot $$ [Hfg Hlc HS Hcw Hrcpt HLB] as %bkl %err Hr
  · iframe Hfg Hlc HS Hcw Hrcpt HLB; iframe #
    ipureintro; exact ⟨hcfg, hPin, srvLink γ lw, γl, rfl⟩
  icases Hr with (%hne | ⟨%heq, Hcw, %bk, %γA, %cil, %dB, %Dn, %i0, %r0, %so, %A, %u, %Hk,
      Hbk, ⟨%hbeT, %hbd, %hm0⟩, Hsnap, %hshape, #Hrec, %hsoLe, -, Hrows, Hnew, %hHkOk, #Hdb, #Hprov, #HSD, #HMR,
      ⟨%hLen, %hRest, -⟩, -, -, -, -, HQd⟩)
  · iapply HΦ; ileft; ipureintro; exact hne
  iapply HΦ
  iright
  isplitr; · ipureintro; exact heq
  iexists bk, γA, cil, dB, Dn, i0, Hk
  isplitl [HQd]; · iExactEq HQd; rfl
  isplitr; · ipureintro; exact hHkOk
  let Cw := catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)
  let WOc := catchUpRecord Cw
  have hOpen := restart_wal_open c d bl i (pinInputs a) L cfg hc
  have hToC := restart_toC c d bl i L cfg (pinInputs a) rfl
  have hRows := restart_rows c d bl i L cfg hbl
  have hCU := walCatchUpCUG_linked R W Cw WOc cfg γ (restart_catch_laws c d bl i L cfg (pinInputs a))
  have hC : walkR.callees (GF := etcdDistGF) (hG := hG) := walkR.callees_linked
  ihave Hcw : R.CodeW hG.goose_localGS γw γf $$ [Hcw]
  · iExactEq Hcw; rfl
  wp_apply (walFromSnapR_wpQ R W WOc catchUpRelR
      (fun w j => catchUpCommitGe w (uint.nat j) ∧ γ.cl.bootLen ≤ (walLastRead w).commit)
      cfg (memberIdD d i) γ hOpen hToC hCU hRows hC.hBCSSlot hC.hInfo hC.hIDStrP hC.hStr
      hC.hUint64 hC.hGCh hC.hGTh hC.hSRT hfnc hns N bkl bk so γw γd γf r0 γA (1 : Qp).half.half cil dB Dn i0
      (iprop(∃ J : Fs.Ino, backend.bPathQ dB.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J))
      Lk Ir hbd hm0 (walkR.on_membersDecode dB hRest) hshape hsoLe
      (srvPr (readNamesAt γ ρo) c.γ.boot.length γA.ph.ls) Hk)
    $$ [Hbk Hsnap Hcw Hrows Hnew]
    as %bw ⟨%v, %h, %σ, %Hs, %cid, Hbw, %Hv, Hbk, Hrows, Hnew, HrOk, Harea, HRR, %Hσ, HWOh, #HrtC⟩
  · iframe Hbk Hsnap Hcw Hrows Hnew; iframe #
    isplitr; · iintro !>; iExactEq Hrec; rfl
    isplitr; · iintro !>; iExactEq Hprov; rfl
    iintro !>; iExactEq HSD; rfl
  iexists bw, v, h, σ, Hs, cid
  iframe Hbw Hbk Hrows Hnew HrOk Harea HRR HWOh HrtC
  ipureintro; exact ⟨rfl, Hv, Hσ⟩

/-- I-F, I-B. Post-open member directory probe preserves the selected writer and the member receipt. -/
theorem restartDMBSel_memberWritable (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hc : (member c d bl i (pinInputs a)).cfgOk cfg) :
    ∀ γA, dataR.memberWritable.spec (hG := ⟨G, atCtx L⟩)
      { (restartDMBSel (memberDataNU c d bl i) (image c d bl) sameImage (codeLbStar c d i (pinInputs a)) c.γ L)
        with Qd := memberSelectedQd c d bl i a L γA } cfg := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI : ∀ γf j, Timeless (codeLbStar c d i (pinInputs a) L γf j) := codeLbStar_timeless c d i a L
  let cD := memberDataNU c d bl i
  let lb := codeLbStar c d i (pinInputs a)
  have hdd : cD.dd = cfg.DataDir' := hc.1.symm
  have hWrite := walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_IsDirWriteable (hG := hG)
  intro γA γd γf γB i0 D
  simp only [memberSelectedQd, selectedQd, selectedActive, selectedRunCode]
  iintro %Φ ⟨#Hpkg, ⟨⟨%ρ, %g, %u, %r, %hx, #Hs, Hv, #Hrh⟩, Hmem⟩, Hrd, Hnz, HclB, Hlb, Hsn⟩ HΦ
  let owner := some ρ
  ihave #Hh := dataStoreB_hand cD (image c d bl) sameImage L g γd γf (lb L γf) $$ Hs
  iunfold dataHandB at Hh
  icases Hh with ⟨#Hrest, -⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, -, -, %R0, %M0, #Hp0, -, #Hsi, -⟩
  ihave #Hs2 := Hs
  iunfold dataStoreB at Hs2
  icases Hs2 with ⟨#Hinv, %hst, -⟩
  have hlen : (Fs.child cD.dd go!"member").length < 2 ^ 60 := by
    have h6 : (go!"member" : GoString).length = 6 := by decide
    have hddLen : cD.dd.length < 3800 := hst.2.2.1
    simp only [Fs.child, List.length_append, List.length_cons, h6]
    omega
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod bornRunProbe_open (owner := owner) cD sameImage L g γd γf (lb L γf) $$ [Hrep Hv]
    with ⟨%R, %jd, %jm, %h, %q, %hr, #HpR, #Hm, Hh, Ht, Hq, Hrep, Hv⟩
  · iframe Hrep Hv
  imod Hclose $$ [Hrep] with -
  · inext; ileft; iexact Hrep
  ihave %eR := dataPin_agreeB g.γR R0 R $$ Hp0 HpR
  subst R0
  ihave #Hp := rootPathB L R cD.dd jd hr.2 hr.1
  icases Robust.osPathS_cleanAbsT R cD.dd _ jd $$ Hp with ⟨-, %hcl⟩
  icases Fs.osPathS_callKey R cD.dd _ jd $$ Hp with ⟨-, %hkey⟩
  ihave Hq := Fs.osCallPerm_congr q (hkey go!"member").symm $$ Hq
  ihave #HL := bornRunProbe_lend (owner := owner) cD (image c d bl) sameImage L g γd γf (lb L γf) jm $$ Hs
  imodintro
  iframe Hnc
  iapply wp_ncfupd_post _ _ rfl
  rw [← hdd, WalFs.join_child hcl Robust.nameOk_memberT]
  have hw := hWrite (Fs.child cD.dd go!"member") R jm DFrac.discard (.except [go!"snap"])
    (1 : Qp).half (1 : Qp).half q h (fun h => ghostVar g.γv (1 : Qp).half (BornPh.running none (some (jm, h)) u r false owner))
    hlen (by simp [Fs.NameSet.Mem]) (Qp.half_add_half 1)
  wp_apply hw $$ [Hq Hh Hv Ht] as %err ⟨#He, -, Hq, %h', Hh, Hv, Ht, -⟩
  · iframe Hq Hh Hv Ht
    iframe #
  iintro Hnc
  ihave Hq := Fs.osCallPerm_congr q (hkey go!"member") $$ Hq
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod bornRunProbe_close (owner := owner) cD sameImage L g γd γf (lb L γf) jm h' R q $$ [Hrep Hv Hh Ht Hq] with ⟨Hrep, Hv⟩
  · iframe Hrep Hv HpR Hh Ht Hq
  imod Hclose $$ [Hrep] with -
  · inext; ileft; iexact Hrep
  imodintro
  iframe Hnc
  iapply HΦ
  iframe He Hmem Hrd Hnz HclB Hlb Hsn
  iexists ρ, g, u, r
  iframe Hs Hv Hrh
  ipureintro; exact hx

/-- I-S. Snapshot directory handle at `restartDMBSel`. -/
theorem restartDMBSel_snapDir (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (r : GName)
    (hc : (member c d bl i (pinInputs a)).cfgOk cfg)
    (hloc : c.γ.snapLoc (memberIdD d i) = some (memberDataNU c d bl i).γsd) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let DM := restartDMBSel (memberDataNU c d bl i) (image c d bl) sameImage (codeLbStar c d i (pinInputs a)) c.γ L
    ∀ (γA : ApplyNames) (γd γf : GName) (γB : backend.BNames) (j : Fs.Ino) (D : backend.Data),
      memberSelectedQd c d bl i a L γA γd γf γB j D ⊢
        memberSelectedQd c d bl i a L γA γd γf γB j D ∗
        ∃ γs : GName, ⌜c.γ.snapLoc (memberIdD d i) = some γs⌝ ∗
          snapDirInvH (config.snapDirOf cfg.DataDir') γs (srvImageM { c.γ with reg := r }) (DM.Rm γd γf) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro DM γA γd γf γB j D
  simp only [memberSelectedQd, selectedQd, DM, restartDMBSel]
  have hsd : config.snapDirOf (memberDataNU c d bl i).dd = config.snapDirOf cfg.DataDir' :=
    congrArg config.snapDirOf hc.1.symm
  rw [← hsd]
  iintro ⟨Hc, Hrd, Hnz, HclB, #Hlb, #Hsd⟩
  iframe Hc Hrd Hnz HclB Hlb Hsd
  iexists (memberDataNU c d bl i).γsd
  isplitr; · ipureintro; exact hloc
  iExactEq Hsd; rfl

/-- I-B, I-L, I-S, I-W, I-F, I-CU. **Full selected-owner `bootstrap(cfg)` linked end-to-end through `bootOkRK`**
at quarter-share (`qo := some (1/4)`), `Pr := srvPr`, `Lk := writerLink`, and `HkOk := srvHkRowProp`
(using `bootstrap.wp_restartWalkQ`, `bootstrappedCluster.Finalize.wp_proofPr`, `srvPr_rbUpdS_memBkts`,
`bootRestartG.confState_wp`, and `bootRestartG.okRKQ`), leaving only `hso` and live-only `hOpenCertSel`. -/
theorem restart_boot_Sel [HasExt reflectExt] (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (r : GName)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hbl : 0 < c.γ.cl.bootLen)
    (hc : (member c d bl i (pinInputs a)).cfgOk cfg)
    (hloc : c.γ.snapLoc (memberIdD d i) = some (memberDataNU c d bl i).γsd)
    (hso : storage.snapOpensOk)
    (hOpenCertSel : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ⊢ openCertBRSel (memberDataNU c d bl i) L)
    (ρo : ReqNames) (N : Nat) (dir : w64 → List GoString) (ps : List w64)
    (γw γd γf lw γl : GName) (Ir : backend.BNames → IProp etcdDistGF)
    (hPin : RestartTmp.kvPin { c.γ with reg := r } ρo.rd.kv)
    (Hvs : c.γ.vs = ps) (Hvsb : c.γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hpsne : ps ≠ []) (Hpsnd : ps.Nodup) (Hps0 : W64 0 ∉ ps) (Hidps : memberIdD d i ∈ ps)
    (Hlog : srvBootLogOk ps c.γ.boot)
    (Hid : memberIdD d i = bootGo.id cfg U) (HidOk : bootGo.idRaftOk cfg U)
    (Hdir : ∀ f ∈ ps, ((memBoot c.γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f))
    (Hcok : bootCfgOk cfg) (Hfnc : cfg.ForceNewCluster' = false) (Hns : cfg.UnsafeNoFsync' = false)
    (Hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') (Hlen : cfg.DataDir'.length < 2 ^ 60)
    (HN : N + 7 + bootWB ≤ backend.wbInit) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    letI : MemStorReg etcdDistGF := ⟨r⟩
    let R := member c d bl i (pinInputs a)
    let W := seamWI c d bl i L cfg
    let C := memberDataNU c d bl i
    let DM := restartDMBSel C (image c d bl) sameImage (codeLbStar c d i (pinInputs a)) c.γ L
    let γ := { c.γ with reg := r }
    let Lk : TLink etcdDistGF := writerLink (srvLink (GF := etcdDistGF) γ lw) (readNamesAt γ ρo) c.γ.boot.length γl
    {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        R.CodeW (atCtx L) γw γf ∗ R.CodeD (atCtx L) γd γf ∗ W.sdAt γw γd γf ∗
        memberReceipt R (atCtx L) γw γd ∗
        threadTok ∗ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := etcdDistGF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗ memStorCells (∅ : GMap Loc MemStorNamesRec) ∗
        srvTermPos γ.cl ∗
        Lk.B ∗ □ (∀ γB : backend.BNames, Ir γB) ∗ □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗
        □ kvInv ⟨γ, [], W64 0⟩ ρo.rd.kv }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ (γB : backend.BNames) (i0 : Fs.Ino) (h : WalH etcdDistGF) (σ : StorContents) (Hs : WalHist) (idx : w64)
            (A : List EntryModel) (D : backend.Data) (mb : Membership) (u : Bool)
            (Hk : backend.Data → IProp etcdDistGF) (γA : ApplyNames),
            ⌜σ.b ≤ uint.nat idx ∧ uint.nat idx ≤ σ.commit ∧ γ.cl.bootLen ≤ σ.commit ∧
              uint.nat idx = A.length ∧ imageRestAtOn ρo.rd.kv γ.boot idx A A D ∧
              imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) ∧
              (∀ f, ((restModel (W64 0) γ.boot A).mem.lookup f).map apply.MemberM.peerURLs =
                ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
              claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
                go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρo.rd.kv A⌝ ∗
            srvRLogLb ⟨γ, [], W64 0⟩ A ∗
            mvcc.api.mvccImage D (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) u ∗
            (⌜idx = W64 0⌝ ∨ srvCIPair γ.cl idx (metaTermOf D)) ∗
            confAt γ.cl (uint.nat idx) mb ∗ confRowW γ.cl idx D mb ∗
            bootOkRK cfg γ (memberIdD d i) N dir σ Hs idx A D ∅ b (some i0) (Lk := Lk) (Ir := Ir)
              (hw := some h) (γo := some γB) (rd := true)
              (Pr := fun γA => srvPr (readNamesAt γ ρo) c.γ.boot.length γA.ph.ls)
              (Hk := Hk)
              (HkOk := fun δ P Hk => δ = γA ∧ srvHkRowProp P (readNamesAt γ ρo) c.γ.boot.length δ.m0.1 Hk)
              (qo := some (1 : Qp).half.half) ∗
            ⌜idx = metaIdx D⌝ ∗ (∃ w : Loc, W.WOh γw w h σ Hs idx) ∗ memberSelectedQd c d bl i a L γA γd γf γB i0 D ∗
            memStorCells (∅ : GMap Loc MemStorNamesRec)) }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI : MemStorReg etcdDistGF := ⟨r⟩
  let R := member c d bl i (pinInputs a)
  let W := seamWI c d bl i L cfg
  let C := memberDataNU c d bl i
  let DM := restartDMBSel C (image c d bl) sameImage (codeLbStar c d i (pinInputs a)) c.γ L
  let γ := { c.γ with reg := r }
  let Cw := catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)
  let WOc := catchUpRecord Cw
  let CU := fun (w : WalAbs) (j : w64) => catchUpCommitGe w (uint.nat j) ∧ γ.cl.bootLen ≤ (walLastRead w).commit
  have Hbnd : threadBound etcdDistGF ≤ backend.rdPoolN := by
    change @ThreadGS.threadBound etcdDistGF (atCtx L).goose_threadGS ≤ 2 ^ 28
    have : (atCtx L).goose_threadGS = L.goose_threadGS := rfl
    rw [this, ht]; exact Nat.le_refl _
  obtain ⟨M, hTouchM, hSnap⟩ := restart_data_prefix c d bl i a L cfg hc
  let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
    dataStoreB C (image c d bl) sameImage L g γd γf (codeLbStar c d i (pinInputs a) L γf) ∗ □ bootClosed g.γb ∗
    ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
    (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ snapHB C L g ss)
  have hBoot := restart_backend_Sel c d bl i a L cfg r ht hb hc hso hOpenCertSel
  have hH : RestartHypsPrQ R W DM WOc CU cfg γ (memberIdD d i) true (1 : Qp).half.half
      (fun ρo γA => srvPr (readNamesAt γ ρo) c.γ.boot.length γA.ph.ls)
      (fun ρo Lk => iprop(⌜∃ L0 γl, Lk = writerLink L0 (readNamesAt γ ρo) c.γ.boot.length γl⌝))
      (fun ρo γA P Hk => srvHkRowProp P (readNamesAt γ ρo) c.γ.boot.length γA.m0.1 Hk)
      (memberSelectedQd c d bl i a L) :=
    ⟨restart_wal_exist c d bl i (pinInputs a) L cfg hc,
     restart_wal_unsaved c d bl i (pinInputs a) L cfg hc,
     restart_wal_dirW c d bl i (pinInputs a) L cfg hc,
     restart_wal_open c d bl i (pinInputs a) L cfg hc,
     restart_toC c d bl i L cfg (pinInputs a) rfl,
     restart_rows c d bl i L cfg hbl,
     ⟨M, S, restart_touch c d bl i a L cfg hc M hTouchM, hSnap, hBoot⟩,
     restartDMBSel_memberWritable c d bl i a L cfg hc,
     restartDMBSel_snapDir c d bl i a L cfg r hc hloc⟩
  have hCU := walCatchUpCUG_linked R W Cw WOc cfg γ (restart_catch_laws c d bl i L cfg (pinInputs a))
  have hWalk := bootstrap.wp_restartWalkQ walkR.callees_linked bootstrappedCluster.wp_FinalizePr
    R W DM WOc CU catchUpRelR cfg U γ (memberIdD d i) true (1 : Qp).half.half
    (fun ρo γA => srvPr (readNamesAt γ ρo) c.γ.boot.length γA.ph.ls)
    (fun ρo Lk => iprop(⌜∃ L0 γl, Lk = writerLink L0 (readNamesAt γ ρo) c.γ.boot.length γl⌝))
    (memberSelectedQd c d bl i a L)
    (fun ρo γA P Hk => srvHkRowProp P (readNamesAt γ ρo) c.γ.boot.length γA.m0.1 Hk)
    (fun ρo γA δ P Hk => δ = γA ∧ srvHkRowProp P (readNamesAt γ ρo) c.γ.boot.length δ.m0.1 Hk)
    (fun _ _ _ _ h => ⟨rfl, h⟩)
    (fun ρo γA rB => srvPr_rbUpdS_memBkts (readNamesAt γ ρo) c.γ.boot.length γA.ph.ls rB)
    hH hCU ρo N dir ps γw γd γf
    (writerLink (srvLink (GF := etcdDistGF) γ lw) (readNamesAt γ ρo) c.γ.boot.length γl) Ir
    hPin Hvs Hvsb Hpsne Hpsnd Hps0 Hidps Hlog Hid HidOk Hdir Hcok Hfnc Hns Hwd Hlen Hbnd HN
  iintro %Φ Hpre HΦ
  iapply hWalk $$ [Hpre] HΦ
  icases Hpre with ⟨#Hpkg, Hcw, Hcd, Hsd, Hrcpt, Htok, #Hzlg, Hfg, #Hvoff, #Hro, Hrauth, HMc, #Htp, HLB, #HIr, #Hsrl, #Hkv⟩
  iframe Hpkg Hcw Hcd Hsd Hrcpt Htok Hzlg Hfg Hvoff Hro Hrauth HMc Htp HLB HIr Hsrl Hkv
  iintro !>; ipureintro; exact ⟨srvLink γ lw, γl, rfl⟩

/-- I-B, I-S. Keep the live pin together with the two persistent facts needed by
the next replacement. The path share is separate in restartFactsLaw. -/
def memberSelectedTk (L : GooseLocalGS etcdDistGF) (γd γf : GName) (γA : ApplyNames)
    (γB : BNames) (i0 _J : Ino) (idx : w64) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(selectedActive (memberDataNU c d bl i) (image c d bl) sameImage L γd γf
      (seamLbStar c d i L γf) γB i0 idx γA ∗
    ⌜γA.rd = true⌝ ∗ ∃ g : DataGB, ⌜gnAtB g γf⌝ ∗ bootClosed g.γb)

/-- I-S. Only the receipt and the tickets depend on the names chosen by open. -/
def memberSelectedSeam (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (γA : ApplyNames) : RestartSeam etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let tk := memberSelectedTk c d bl i L γd γf γA
  { (seams G π bl c d i L γw γd γf) with
    Qb := seamQb c d bl i L γw γd γf (memberSelectedQd c d bl i a L γA γd γf)
    Tk := tk
    TkS := fun s _ γB i0 J idx =>
      iprop(tk γB i0 J idx ∗ srvCfgFieldAddr s go!"DataDir" ↦□ (memberDataNU c d bl i).dd) }

/-- I-S, I-W. The bootstrap adapter's success row is exactly the input to the
facts law at the same apply names, including the actual member directory. -/
theorem memberSelected_walk (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf r : GName) (γA : ApplyNames)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hc : cfg.DataDir' = (memberCfgD d i).DataDir') :
    (memberSelectedSeam c d bl i π a L γw γd γf γA).Qb =
      (KSwalk (member c d bl i (pinInputs a)) (seamWI c d bl i L cfg)
        (fun L => { (seamDM c d bl i L) with Qd := memberSelectedQd c d bl i a L γA })
        (fun L γw => seamPr c d bl i L γw γf) (fun L γw => seamQo L γw γf) (seamQs d i)
        (fun L γf => letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩; bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf)
        (fun _ γf => floorNz γf) cfg { c.γ with reg := r } (memberIdD d i) L γw γd γf).Qb := by
  rw [KSwalk_member _ _ _ _ _ _ _ _ cfg (memberCfgD d i) c.γ _ r hc]
  rfl

/-- I-B, I-S. The directory receiver takes only persistent evidence. The same
pin and guard pass to the server ticket at the index actually recovered. -/
theorem memberSelected_facts [HasExt reflectExt] (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf r : GName) (x : DiskImage) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hc : cfg.DataDir' = (memberCfgD d i).DataDir') :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    (member c d bl i (pinInputs a)).CodeR L γw (.image x) ∗ codeW c d bl i L γw γf ∗
      memberReceipt (member c d bl i (pinInputs a)) L γw γd ⊢
      codeW c d bl i L γw γf ∗
      ∀ γA : ApplyNames, restartFactsLaw (memberSelectedSeam c d bl i π a L γw γd γf γA)
        cfg { c.γ with reg := r } (memberIdD d i) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  refine seams_facts_at c d bl i π (pinInputs a) L γw γd γf r x cfg hc
    (fun γA => memberSelectedQd c d bl i a L γA γd γf) (memberSelectedTk c d bl i L γd γf) ?_
  intro γA γB i0 J D hloc
  simp only [memberSelectedQd, selectedQd, selectedActive, selectedRunCode, memberSelectedTk]
  iintro ⟨Hm, ⟨⟨%ρ, %g, %u, %pin, %hg, #Hst, Hv, #Hbk⟩, Hmem⟩, Hrd, -, Hcl, -, #Hd⟩
  ihave Hrecv := seam_receive_store c d bl i (pinInputs a) L γw γd γf g hloc $$ Hm [] []
  · iExactEq Hst; rfl
  · iExactEq Hd; rfl
  iframe Hrecv Hmem Hrd Hcl
  iexists ρ, g, u, pin
  iframe Hv Hbk
  isplitr; · ipureintro; exact hg
  iExactEq Hst; rfl

/-- I-S. Binding the field leaves the apply names and writer unchanged. -/
theorem memberSelected_bind (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (γA : ApplyNames) (dd : GoString)
    (hdd : dd = (memberDataNU c d bl i).dd) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    RestartSeam.bind.law (memberSelectedSeam c d bl i π a L γw γd γf γA) dd := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro s c0 γB I J idx
  subst dd
  simp only [memberSelectedSeam]
  iintro ⟨Hdd, Htk⟩
  imodintro
  iframe Hdd Htk

end X04
end memberSel

end Skel
end etcd_dist
end EtcdGrove
end Perennial
