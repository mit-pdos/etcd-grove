/- Guarded fresh file open and owner selection. Keep the actual held
commit row, the tracked rest buckets and the writer's last-write share. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornExchange
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshBackendLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshSwapLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartCaller.Results
public import Proof.go_etcd_io.etcd.server.v3.storage.newBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenBackend
import all Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornBackendSel

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD dataBkPath)
open go_etcd_io.etcd.server.v3.etcdserver.cindex

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] [HasExt idIssueExt]

/-- The matching held rows stay attached to both the live backend and
its commit invariant. The caller keeps the other cold half until activation. -/
def freshOuterRows (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (γd : GName) (bkl : Loc) (lw γl gr : GName) (γr : ReadNames) (γs : srvApi.KVSNames) (k0 : Nat) (Ir : BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (WLb : GName → Nat → IProp GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  let BQ : BNames → w64 → IProp GF := fun _ _ => iprop(True)
  let TM := freshClaimRow p.cl none lw Ir BQ
  let TMh := heldClaimRow (freshRtMeta p.cl none lw) lw Ir BQ
  iprop(∃ (γf : GName) (g : DataGB) (γo : GName) (i0 : Ino) (r : Option Nat) (γc ρ : GName)
      (γA : ApplyNames) (gBoot : GName) (bk : bootstrappedBackend) (cil : Loc) (d : mvcc.KBReal)
      (D : Data) (gic gout : GName) (Hk : Data → IProp GF),
    bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗ dataStoreB c img eqD L g γd γf (WLb γf) ∗
    ghostVar g.γv (1 : Qp).half (BornPh.running none none 0 (γo, i0, r, γc) false (some ρ)) ∗
    bkCloseBG (G := G) L (openingGate 2 g.γb γA) bkl d.γB ∗
    runMoveCellB L γo i0 d.γB ∗
    tmpCell (atCtxD L) (config.snapDirOf c.dd) ∗
    lastWriteHalf γA.ph.q γA.ph.m0.1 ∗ bootSeal gBoot (W64 0) ∗
    bkl ↦□ bk ∗ ⌜bk.snapshot' = null ∧ bootBackendData γA d D⌝ ∗
    bootBackendRowsQGTM cfg bk γA (1 : Qp).half.half cil d p.cl (monoNatLbOwn g.γb 2)
      (ciSavedFreshAt gBoot lw p.cl)
      (Lk := writerLink (gatedLink 2 g.γb (writeLink (revisionLink γr lw))) γr k0 γl) (rd := true)
      (Hp := iprop(cmtInvKcH d.γB d.P (mvcc.api.mvccW d.gx)
          (batchLockInv γA (TM γA.ph d.γB d.P (Ir d.γB) (BQ d.γB)))
          (batchLockInv γA (TMh γA γA.ph d.γB d.P (Ir d.γB) (BQ d.γB)))
          (freshRestPr γr k0 γA.ph.ls lw gr)
          (freshPendingKB gr c γc g.γb ρ r γA γA.ph (1 : Qp).half.half) (kbStageIC c g.γb)
          (pendingOut ρ γc) gic gout γo Hk ∗
        ∃ J : Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) ∗
    dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) ∗ dataHalfKA cfg.DataDir' ∗
    ⌜Hk = fun S => iprop(openedHk 2 g.γb γr k0 γA γA.ph d.P d.γB S ∗ applyRegd γA)⌝ ∗
    (freshPhaseTicket γr γA.ph {d with cm := true} D γs lw gr ρ .installed ∗
      freshSnapshot γr {d with cm := true}
        (batchLockInv γA (TM γA.ph d.γB d.P (Ir d.γB) (BQ d.γB))) (freshRestPr γr k0 γA.ph.ls lw gr)) ∗
    isBackendSG (openingGate 2 g.γb γA) d.γB d.P (mvcc.api.mvccW d.gx)
      (batchLockInv γA (TM γA.ph d.γB d.P (Ir d.γB) (BQ d.γB)))
      (batchLockInv γA (TMh γA γA.ph d.γB d.P (Ir d.γB) (BQ d.γB)))
      iprop(True) d.be (freshRestPr γr k0 γA.ph.ls lw gr) Hk ∗
    isStopChansMG (openingGate 2 g.γb γA) d.γB d.P (mvcc.api.mvccW d.gx)
      (batchLockInv γA (TM γA.ph d.γB d.P (Ir d.γB) (BQ d.γB))) d.be (some i0)
      (freshRestPr γr k0 γA.ph.ls lw gr) ∗ bootLeftW p.N d.γB ∗
    freshStorageReserve {d with cm := true}
      (batchLockInv γA (TM γA.ph d.γB d.P (Ir d.γB) (BQ d.γB))) D
      (freshRestPr γr k0 γA.ph.ls lw gr) ∗
    plHook d.γB func.nil ∗ rbOwnIn d.γB (fun _ => True) (rbData d.P D) ∗
    backendReaderTokens rdSlotsN d.γB d.P d.be ∗ dlInit d.γB ∗ hvV d.γB (hvWInit d.P D) ∗
    srSlot d.γB d.be ∗ rbClaimToks d.γB d.P (fun _ => True) ∗ okCl d.γB d.P D ∗ backend.wbTok d.γB)

/-- `dataU.bootstrapBackend_freshWriter` for any predicate of the error (p2-su-err). -/
theorem dataU.bootstrapBackend_freshWriterErr (Er : GoInterface → IProp GF) [HasExt reflectExt]
    [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hdd : c.dd = cfg.DataDir') (hcl : p.cl = c.cl)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C)
    (hwb : p.N + 7 + bootWB ≤ backend.wbInit) (hdbo : storage.dbOpensOk)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ThreadBoundLe GF (2 ^ 29))
    (hR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ReceiptBoundLe GF (2 ^ 60))
    (hVal : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.Validate.specErr Er (GF := GF))
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf)
    [∀ γf j, Timeless (WLb γf j)] :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ∀ (γd : GName) (ss : Loc) (Q : DA → Unit → IProp GF) (lw γl gr : GName)
      (γr : ReadNames) (γs : srvApi.KVSNames) (k0 : Nat) (Ir : backend.BNames → IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗ ⌜bootCfgOk cfg⌝ ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos p.cl ∗ £ 3 ∗
        isDataStoreUB c img eqD L γd WLb ∗ snapUB c L γd ss ∗
        ⌜γr.raft = ⟨c.γ, [], W64 0⟩ ∧ kvPin c.γ γr.kv⌝ ∗
        srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft [] ∗ freshRestCold gr ∗
        dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate) ∗
        (crLink γr lw k0 γl).B ∗ (∀ γB : backend.BNames, Ir γB) ∗
        osAUncX (L := atCtxD L) (fun d => iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗
          ⌜∀ D0, (d.db = some D0 ∨ d.pend = some D0) → bkPreImageU D0⌝))
          (fun d _ => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q dataMB }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend)) (Val #cfg)) (Val #false))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        (⌜err = GoInterface.nil⌝ ∗ (∃ d, Q d ()) ∗ isDataStoreOB c img eqD L γd WLb ∗
          snapUB c L γd ss ∗ freshOuterRows c img eqD p L γd bkl lw γl gr γr γs k0 Ir cfg WLb) ∨
        Er err }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  haveI := hT
  haveI := hR
  have hEx : EtcdGrove.bootstrapBackend.existHalfIff.law (GF := GF) :=
    bootstrapBackendExistHalf.wp_proofIff
      _root_.Perennial.EtcdGrove.walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_Exist
  have hMS : bootstrapBackend.metaSnap.lawAtG_TM (GF := GF) true :=
    bootstrapBackend.metaSnap_rdTrueG_TM backend.backend.wp_ReadTxG backend.readTx.wp_RLockG
      backend.readTx.wp_RUnlockG backend.readTx.wp_UnsafeRangeG backend.readTx.wp_UnsafeRangeBLG
      schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
  have hOB : storage.OpenBackend.specInGHWith (GF := GF) (hG := hG) :=
    storage.OpenBackend.wp_proofInGHWith config.ServerConfig.wp_BackendPath _root_.Perennial.time.wp_Now
      _root_.Perennial.time.wp_Since _root_.Perennial.time.wp_After zap.wp_String zap.wp_Duration zap.Logger.wp_Info
      (storage.newBackend.wp_proofInGHWith backend.wp_DefaultBackendConfig config.ServerConfig.wp_BackendPath
        zap.Logger.wp_Info zap.wp_Int' zap.wp_Duration
        (backend.New.wp_proofInGHWith (backend.newBackend.wp_proofInGHWith
          backend.wp_newBoltLoggerZap backend.BackendConfig.wp_mmapSize backend.zap.wp_NewNop
          backend.zap.wp_String backend.zap.wp_Error backend.zap.Logger.wp_Panic
          backend.wp_newBatchTxBuffered backend.backend.wp_runG bbolt.wp_Open)))
  have hspec : EtcdGrove.bootstrapBackend.specFirstFreshWriterErr Er (GF := GF) (((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN) :=
    EtcdGrove.bootstrapBackend.wp_proofFirstFreshWriterErr Er mvcc.api.mvccApi_persistent_law_holds
      mvcc.api.mvccApi_mvccState_reachable_law_holds mvcc.api.mvccApi_mvccImage_fresh_law_holds
      mvcc.api.mvccApi_mvccImage_commit_law_holds _ setBackend_masks.2.2
      config.ServerConfig.wp_BackendPath wp_NewConsistentIndex storage.wp_NewBackendHooksG
      hOB consistentIndex.SetBackend.wp_proofNC backend.backend.wp_BatchTxG
      schema.wp_CreateMetaBucketG consistentIndex.wp_ConsistentIndex zap.Logger.wp_Info zap.wp_Uint64
      mvcc.api.mvccApi_mvccW_alloc_law_holds hMS backend.backend.wp_Size backend.backend.wp_SizeInUseG
      go_humanize.wp_Bytes zap.wp_Int64 zap.wp_String hVal zap.Logger.wp_Error zap.wp_Error
      backend.backend.wp_CloseG wp_syncBackendDir
  intro γd ss Q lw γl gr γr γs k0 Ir
  iintro %Φ ⟨#Hpkg, #Hz, %hcfg, Hfg, #Hvoff, #Htp, Hlc, Hst, Hsn, %hf, #Hlog, #Hlb,
    Hcold, Hun, HLB, HIr, Hau⟩ HΦ
  iunfold isDataStoreUB at Hst
  icases Hst with ⟨%γf, %g, #Hpin, %hg, #Hs, Hv, %pv, -, Hpc⟩
  obtain ⟨r, odb⟩ := pv
  iunfold snapUB at Hsn
  icases Hsn with ⟨%γf', %g', %w0, #Hpin', ⟨%hg', %hw0⟩, #HB0, Hh⟩
  ihave %ef := bornPinD_agree γd γf γf' $$ Hpin Hpin'
  subst ef
  obtain rfl := gnAtB_agree hg hg'
  iunfold snapHB at Hh
  icases Hh with ⟨%R, %q, #HpR, Hq, #Hss⟩
  icases (Fs.osCallPerm_halves (L := atCtxD L) (Fs.callKey R c.dd) q).1 $$ Hq with ⟨Hq, Hq2⟩
  ihave #Hs' := Hs
  iunfold dataStoreB at Hs'
  icases Hs' with ⟨-, ⟨-, %hfs, %hfit⟩, #Hh, -⟩
  iunfold dataHandB at Hh
  icases Hh with ⟨#Hrest, -⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, #Hab, -, %R', %M0, #HpR', -, #Hsi, -⟩
  ihave %eR := dataPin_agreeB g.γR R' R $$ HpR' HpR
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
  have hra : γr.raft.raft = c.γ := by rw [hf.1]
  let LkG : TLink GF := writerLink (gatedLink 2 g.γb (writeLink (revisionLink γr lw))) γr k0 γl
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod bornEntrySel c img eqD L g γd γf (WLb γf) R q.half r odb Q
    $$ Hnc Hs Hv Hpc HpR Hq Hau with ⟨Hnc, Hpc, Hau, %js, %hs, %D0, ⟨%hfile, %hname, %hdata, %hpre⟩, #HpS, Hdbc, Hcp, Hv⟩
  imod empty_dsKBSel L γr.raft r $$ Hlog with #Hempty
  imod tokQ_alloc_cell L with ⟨%γo, Ho, Hbind⟩
  imod srvLive_alloc (GF := GF) with ⟨%ρ0, Hl0⟩
  imod mono_nat_own_alloc (GF := GF) (uint.nat (metaIdx D0)) with ⟨%γc, Hcap, -⟩
  let Out := pendingOut (GF := GF) ρ0 γc
  imod saved_pred_alloc (GF := GF) (fun x : Data × Data => kbStageIC c g.γb x.1 x.2)
    DFrac.discard DFrac.valid_discard with ⟨%gic, #Hgic⟩
  imod saved_pred_alloc (GF := GF) Out DFrac.discard DFrac.valid_discard with ⟨%gout, #Hgout⟩
  imodintro
  iframe Hnc
  let mf : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF :=
    fun γ0 π0 => freshPendingMd gr c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half gic gout γo
  let A_in : ApplyNames → IProp GF := fun γ0 =>
    iprop(ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) ∗ ∃ d, Q d ())
  let A_out : IProp GF :=
    iprop(ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) ∗ ∃ d, Q d ())
  let Qo0 : ApplyNames → ApplyPhys → Option (Nat × Nat × Ino) × Ino → IProp GF :=
    fun γ0 _ y => iprop(A_in γ0 ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 js))
  let Qs0 : ApplyNames → ApplyPhys → Option (Nat × Nat × Ino) × Ino → IProp GF :=
    fun γ0 _ y => iprop(A_in γ0 ∗ onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 js))
  let Qo0Out : ApplyNames → ApplyPhys → Option (Nat × Nat × Ino) × Ino → IProp GF :=
    fun _ _ y => iprop(A_out ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 js))
  let Qs0Out : ApplyNames → ApplyPhys → Option (Nat × Nat × Ino) × Ino → IProp GF :=
    fun _ _ y => iprop(A_out ∗ onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 js))
  have hnd : ∀ J, hs.cur !! go!"db" ≠ some (.dir J) := by
    intro J hJ
    rcases hfile with h | ⟨i, h⟩ <;> rw [h] at hJ <;> cases hJ
  isimp only [hdd] at HpS Hcp
  ihave HFx := existHalfPre_ofU cfg R js q.half hs (by rw [← hdd]; exact hfit) hnd $$ [Hcp Hdbc]
  · iframe Hos Hsi HpS Hcp Hdbc
  ihave Hdirs : dataHalfKA (GF := GF) cfg.DataDir' $$ []
  · unfold dataHalfKA
    rw [onFs_eq]
    iexists R, js
    iframe Hos Hsi Hab HpS
    ipureintro; exact hlen
  have hQu : ∀ (γ0 : ApplyNames) (_ : Option (Nat × Nat × Ino) × Ino),
      ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) ∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph ∗
      ((∃ d, Q d ()) ∨ ⌜false = true ∧ odb ≠ none⌝) ⊢ A_in γ0 := by
    intro γ0 _
    iintro ⟨Hv, Hp, Hcu, (HQ | %hx)⟩
    · dsimp only [A_in]; iframe Hv Hcu Hp HQ
    · cases hx.1
  ihave Hnew : iprop(bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs -∗
      £ 1 -∗ ∀ (γ0 : ApplyNames) (π0 : ApplyPhys),
      inv applyN (consInv γ0 TRow.triv LkG) -∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph -∗
      dghostVar π0.wr (DFrac.own 1) false -∗
      ∀ (P : BParams) (W Pk : BNames → IProp GF),
        newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D0 (fun _ => A_in γ0) (Qo0 γ0 π0) P W Pk (mf γ0 π0))
      $$ [Hv Hpc Ho Hl0 Hlc Hcap Hau]
  · iintro Hpre Hlc1 %γ0 %π0 #HinvA Hcu0 Hwr0
    ihave Hupd := bornOpenGlue_selStage cfg c img eqD L g γd γf (WLb γf) js hs r odb D0 γo γc ρ0
      gic gout γ0 π0 LkG false Q hdata (fun _ => A_in γ0) (hQu γ0)
      (freshKBStage gr c γc g.γb r) (freshKBStage_forget gr c γc g.γb r)
      $$ [] Hs HinvA Hv Hpc Hcu0 Hl0 Hwr0 Ho [Hlc Hlc1] Hcap [] [Hau]
    · iintro !> %w %n %hn #Hb Hst
      ihave %ew := walBootPin_agree γf w0 w $$ HB0 Hb
      iapply freshKBStage_beforeStart gr c γc g.γb r D0 D0 n (hn (ew ▸ hw0)) $$ Hst
    · iapply (lc_split (n := 3) (m := 1)).2; iframe Hlc Hlc1
    · iintro !> %hn
      have he : D0 = ∅ := by
        rcases hdata with h | h
        · rw [hn] at h; cases h
        exact h.2
      rw [he, ← hra]
      iexact Hempty
    · iunfold bornClient; ileft; isplitr; · ipureintro; exact hpre
      iExactEq Hau; rfl
    ihave Hn0 := existHalfPre_openU cfg js hs (fun _ => iprop(True)) hfile $$ [Hpre]
    · isplitl [Hpre]; · iexact Hpre
      imodintro; itrivial
    ihave Hwpl := freshPendingKB_laws gr c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half
    icases Hwpl with ⟨Hst, Hsy⟩
    dsimp only [mf, freshPendingMd]
    iapply dataOpen0KC cfg js hs D0 (freshPendingKB gr c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half)
      (fun _ _ => inferInstance)
      (kbStageIC c g.γb) Out gic gout γo (gqOf γo) (config.snapDirOf cfg.DataDir') hnf rfl
      (fun _ => A_in γ0) (fun _ => A_in γ0) (Qo0 γ0 π0) (fun _ => .rfl) (fun _ => .rfl) (fun _ => iprop(True))
    iframe Hn0 Hgic Hgout
    isplitl [Hst]; · iExactEq Hst; rfl
    isplitl [Hsy]; · iExactEq Hsy; rfl
    iExactEq Hupd; rfl
  let BQ : BNames → w64 → IProp GF := fun _ _ => iprop(True)
  let G_f : ApplyNames → ApplyPhys → BNames → Data → IProp GF :=
    fun γA π0 γB => openingGate 2 g.γb (γA.withPh (futPhys π0 γB))
  have hS := hspec c γr γs k0 lw gr γl γc g.γb ρ0 gic gout γo r cfg p.N Ir BQ
    (bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs)
    D0 (fun γ0 _ _ => A_in γ0) Qo0 Qs0 Qo0Out Qs0Out (odb ≠ none)
    hf.1 hf.2 hlen hcfg hwb hdbo bootQMono_true
    (bornExistHalf hEx cfg js hs odb D0 hname hdata)
  isimp only [hcl] at Htp
  iapply wp_ncfupd_post _ _ rfl
  wp_apply hS $$ [Hfg HFx Hnew HLB HIr Hcold Hun] as %bkl %err Hr
  · iframe Hfg HIr HFx Hnew Hcold Hun
    iframe #
    isplitr [HLB]
    · isplitr; · ipureintro; exact hpre.2
      isplitr; · iintro %_; itrivial
      isplitr
      · iintro %γ0 %π0
        ihave Hsync := syncFramesSel L cfg c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half gic gout γo js (A_in γ0) ⟨cf, hcf⟩
        iExactEq Hsync
        simp only [freshPendingMd, pendingMd, bootSyncLaw, hcf, Qo0, Qs0]
      iintro !> %γ0 %π0 %γB %io %gx %Hk %b #HinvA Hout Hs0
      let R0 : Option (Nat × Nat × Ino) × Ino → IProp GF := fun y =>
        iprop((ghostVar g.γpv (1 : Qp).half (r, some D0) ∗ ∃ d, Q d ()) ∗
          (if b then onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 js)
           else onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 js)))
      have hIn : openOutMH (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (freshClaimRow c.cl none lw Ir BQ (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (BQ γB)))
          (incomingHeld (freshRtMeta c.cl none lw) γ0 π0 (bootP (storage.openLimit cfg)) lw Ir BQ)
          cfg.UnsafeNoFsync' (bootQoS b (Qo0 γ0 π0) (Qs0 γ0 π0)) io (mf γ0 π0)
          (fun γB => freshRestPr γr k0 (γ0.withPh (futPhys π0 γB)).ph.ls lw gr) Hk ⊢
        openOutMH (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (freshClaimRow c.cl none lw Ir BQ (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (BQ γB)))
          (incomingHeld (freshRtMeta c.cl none lw) γ0 π0 (bootP (storage.openLimit cfg)) lw Ir BQ)
          cfg.UnsafeNoFsync'
          (fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗
            ghostVar γ0.cur (1 : Qp).half γ0.ph ∗ R0 y))
          io (mf γ0 π0) (fun γB => freshRestPr γr k0 (γ0.withPh (futPhys π0 γB)).ph.ls lw gr) Hk := by
        iintro H
        iunfold openOutMH at H; iunfold openOutMH
        isimp only [mf, freshPendingMd] at H
        isimp only [mf, freshPendingMd]
        icases H with ⟨Hcmt, ⟨%oc, Hq⟩, Hdir⟩
        iframe Hcmt Hdir; iexists oc
        cases b
        · isimp only [bootQoS, Qo0, Qs0, A_in, R0, Bool.false_eq_true, ↓reduceIte] at Hq
          isimp only [bootQoS, Qo0, Qs0, A_in, R0, Bool.false_eq_true, ↓reduceIte]
          icases Hq with ⟨⟨Hv, Hcu, Hpc, HQ⟩, Hn⟩; iframe Hv Hcu Hpc HQ Hn
        · isimp only [bootQoS, Qo0, Qs0, A_in, R0, Bool.false_eq_true, ↓reduceIte] at Hq
          isimp only [bootQoS, Qo0, Qs0, A_in, R0, Bool.false_eq_true, ↓reduceIte]
          icases Hq with ⟨⟨Hv, Hcu, Hpc, HQ⟩, Hn⟩; iframe Hv Hcu Hpc HQ Hn
      have hOut : openOutMH (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (freshClaimRow c.cl none lw Ir BQ (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (BQ γB)))
          (incomingHeld (freshRtMeta c.cl none lw) γ0 π0 (bootP (storage.openLimit cfg)) lw Ir BQ)
          cfg.UnsafeNoFsync'
          (fun y => iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc odb (some ρ0)) ∗ R0 y))
          io (mf γ0 π0) (fun γB => freshRestPr γr k0 (γ0.withPh (futPhys π0 γB)).ph.ls lw gr) Hk ⊢
        openOutMH (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (freshClaimRow c.cl none lw Ir BQ (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (BQ γB)))
          (incomingHeld (freshRtMeta c.cl none lw) γ0 π0 (bootP (storage.openLimit cfg)) lw Ir BQ)
          cfg.UnsafeNoFsync' (bootQoS b (Qo0Out γ0 π0) (Qs0Out γ0 π0)) io (mf γ0 π0)
          (fun γB => freshRestPr γr k0 (γ0.withPh (futPhys π0 γB)).ph.ls lw gr) Hk := by
        iintro H
        iunfold openOutMH at H; iunfold openOutMH
        isimp only [mf, freshPendingMd] at H
        isimp only [mf, freshPendingMd]
        icases H with ⟨Hcmt, ⟨%oc, Hq⟩, Hdir⟩
        iframe Hcmt Hdir; iexists oc
        cases b
        · isimp only [bootQoS, Qo0Out, Qs0Out, A_out, R0, Bool.false_eq_true, ↓reduceIte] at Hq
          isimp only [bootQoS, Qo0Out, Qs0Out, A_out, R0, Bool.false_eq_true, ↓reduceIte]
          icases Hq with ⟨Hv, ⟨Hpc, HQ⟩, Hn⟩; iframe Hv Hpc HQ Hn
        · isimp only [bootQoS, Qo0Out, Qs0Out, A_out, R0, Bool.false_eq_true, ↓reduceIte] at Hq
          isimp only [bootQoS, Qo0Out, Qs0Out, A_out, R0, Bool.false_eq_true, ↓reduceIte]
          icases Hq with ⟨Hv, ⟨Hpc, HQ⟩, Hn⟩; iframe Hv Hpc HQ Hn
      ihave Hout := hIn $$ Hout
      iintro Hnc
      imod bornROpen_swap0H gr c img eqD L g γd γf (WLb γf) js γo γc ρ0 gic gout r odb
          γ0 π0 LkG ⟨W64 0, W64 0, W64 0, false⟩ (config.backendPathOf cfg.DataDir') γB
          (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (freshClaimRow c.cl none lw Ir BQ (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (BQ γB)))
          (incomingHeld (freshRtMeta c.cl none lw) γ0 π0 (bootP (storage.openLimit cfg)) lw Ir BQ)
          cfg.UnsafeNoFsync' R0 io (fun γB => freshRestPr γr k0 (γ0.withPh (futPhys π0 γB)).ph.ls lw gr) Hk
        $$ Hs HinvA Hout Hs0 Hnc with ⟨Hnc, Hst, Hwr, Hback⟩
      imodintro
      iframe Hnc Hst Hwr
      iintro Hcur4
      imod Hback $$ Hcur4 with Hres
      imodintro
      iapply hOut $$ Hres
    · iExactEq HLB; rfl
  icases Hr with (⟨He, -⟩ | ⟨%he, %gBoot, %bk, %γ0, %π0, %γA, %cil, %d, %D, %i0, %Hk, Hlwh, #Hseal, Hbk, %hpp, %hHkOk, Hrows, Hphase, Hnew, Hwb, Hlc1, HlcPin⟩)
  · iintro Hnc
    imodintro
    iframe Hnc
    iapply HΦ
    iright; iexact He
  obtain ⟨hsn, hγA, hdP, hD, -, hprior⟩ := hpp
  have hHkRel : Hk d.γB = fun S => iprop(openedHk (GF := GF) 2 g.γb γr k0 γA γA.ph d.P d.γB S ∗ applyRegd γA) := by
    rw [hHkOk, hγA, hdP] <;> rfl
  ihave Hlwh : lastWriteHalf γA.ph.q γA.ph.m0.1 $$ [Hlwh]
  · rw [hγA]; iExactEq Hlwh; rfl
  iintro Hnc
  imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ Hbk with #Hbk
  iunfold bootBackendRowsQGTM at Hrows
  icases Hrows with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, %hbe, H14, H15, Hpath, H17⟩
  isimp only [storage.openOutMH, mf, freshPendingMd] at Hpath
  icases Hpath with ⟨#Hci, ⟨%oc, Hq⟩, -, HinoP, #Htag⟩
  imod Hbind $$ %d.γB %i0 Htag with #Hmove
  have hTake : bootQoS bk.beExist' (Qo0Out γ0 π0) (Qs0Out γ0 π0) (oc, i0) ⊢
      A_out ∗ (onFs (nameAtFQJD (dataBkPath cfg) srvRowShare i0 js) ∨
        (⌜odb ≠ none⌝ ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare i0 js))) := by
    cases hbeE : bk.beExist' <;> simp only [bootQoS, Qo0Out, Qs0Out, Bool.false_eq_true, ↓reduceIte]
    · iintro ⟨HA, Hn⟩; iframe HA; ileft; iexact Hn
    · iintro ⟨HA, Hn⟩; iframe HA; iright; iframe Hn; ipureintro; exact hprior hbeE
  icases hTake $$ Hq with ⟨⟨Hv, Hpc, HQ⟩, Hname⟩
  let Pk := batchLockInv γA (freshClaimRow c.cl none lw Ir BQ γA.ph d.γB d.P (Ir d.γB) (BQ d.γB))
  let Pkh := batchLockInv γA (heldClaimRow (freshRtMeta c.cl none lw) lw Ir BQ γA γA.ph d.γB d.P (Ir d.γB) (BQ d.γB))
  let Pr := freshRestPr (GF := GF) γr k0 γA.ph.ls lw gr
  imod bornROpen_runName_fresh_sel_ticket c img eqD L g γd γf (WLb γf) js i0 γo γc ρ0 r odb D0
      (config.snapDirOf cfg.DataDir') htrans hpre.2
    $$ Hs Hv Hpc Hlc1 HlcPin [Hname] Hnc with ⟨Hnc, Htmp, Hn, -, #HsiO, Hvw⟩
  · iExactEq Hname; rfl
  isimp only [mf, freshPendingMd, BModeF.at, BMode.tagOf] at Hnew
  iunfold freshBootBackendNew at Hnew
  icases Hnew with ⟨#HBS, #HSC, Hleft, Hreserve, Hpl, Hrb, Hrd, Hdl, Hhv, Hsr, Hclaim, Hok, Hck⟩
  iunfold bootLeft at Hleft
  icases Hleft with ⟨Hw, Hopen⟩
  ihave Hck : dghostVar (GF := GF) γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) $$ [Hck]
  · rw [claimOfP_none (bootBackendData_claim0 hD)]; iexact Hck
  ihave #HB := isBackendSG_isBackendG (G_f γ0 π0 d.γB) d.γB d.P _ _ _ _ d.be Pr $$ HBS
  ihave Hbp := dataBPathQU d.γB.db (config.backendPathOf cfg.DataDir') i0 js $$ [Hn HinoP]
  · iframe HinoP; iExactEq Hn; rfl
  ihave #HciA : cmtInvKcH d.γB d.P (mvcc.api.mvccW d.gx) Pk Pkh Pr
      (freshPendingKB gr c γc g.γb ρ0 r γA γA.ph (1 : Qp).half.half) (kbStageIC c g.γb)
      (pendingOut ρ0 γc) gic gout γo (Hk d.γB) $$ []
  · iExactEq Hci; dsimp only [Pk, Pkh, Pr]; rw [hγA] <;> rfl
  imodintro
  iframe Hnc
  iapply HΦ
  ileft
  iframe HQ
  isplitr; · ipureintro; exact he
  isplitr
  · iunfold isDataStoreOB
    iexists γf, g
    iframe Hpin Hs HsiO
    ipureintro; exact hg
  isplitl [Hq2]
  · iunfold snapUB
    iexists γf, g, w0
    iframe Hpin HB0
    isplitr; · ipureintro; exact ⟨hg, hw0⟩
    iunfold snapHB
    iexists R, q.half
    iframe HpR Hq2 Hss
  iunfold freshOuterRows
  rw [hcl]
  iexists γf, g, γo, i0, r, γc, ρ0, γA, gBoot, bk, cil, d, D, gic, gout, Hk d.γB
  iframe Hpin Hs Hvw Hmove Htmp Hlwh Hseal Hbk Hck Hdirs
  isplitr; · ipureintro; exact hg
  isplitl [Hopen]
  · iunfold bkCloseBG
    iexists bk, d.P, mvcc.api.mvccW d.gx, Pk, Pr, d.be, some i0
    iframe Hbk Hopen
    isplitr; · ipureintro; exact hbe.1
    isplitr
    · iExactEq HB; dsimp only [G_f, Pk, Pr, BQ]; rw [hγA] <;> rfl
    · iExactEq HSC; dsimp only [G_f, Pk, Pr, BQ]; rw [hγA] <;> rfl
  isplitr; · ipureintro; exact ⟨hsn, hD⟩
  isplitl [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15 H17 Hbp]
  · iunfold bootBackendRowsQGTM
    iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15 H17
    isplitr; · ipureintro; exact hbe
    isplitr; · iExactEq HciA; rfl
    iexists js; iexact Hbp
  isplitr; · ipureintro; exact hHkRel
  isplitl [Hphase]; · iExactEq Hphase; rfl
  iframe Hwb
  isplitr
  · iExactEq HBS; dsimp only [G_f]; rw [hγA] <;> rfl
  isplitr
  · iExactEq HSC; dsimp only [G_f]; rw [hγA] <;> rfl
  isplitl [Hw]; · iunfold bootLeftW; iexact Hw
  isplitl [Hreserve]; · iExactEq Hreserve; rfl
  iframe Hpl Hrb Hrd Hdl Hhv Hsr Hclaim Hok

/-- Establish the selected owner's running file state for either an
existing pre-create file or an absent file created by this invocation. -/
theorem dataU.bootstrapBackend_freshWriter [HasExt reflectExt]
    [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hdd : c.dd = cfg.DataDir') (hcl : p.cl = c.cl)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C)
    (hwb : p.N + 7 + bootWB ≤ backend.wbInit) (hdbo : storage.dbOpensOk)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ThreadBoundLe GF (2 ^ 29))
    (hR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ReceiptBoundLe GF (2 ^ 60))
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf)
    [∀ γf j, Timeless (WLb γf j)] :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ∀ (γd : GName) (ss : Loc) (Q : DA → Unit → IProp GF) (lw γl gr : GName)
      (γr : ReadNames) (γs : srvApi.KVSNames) (k0 : Nat) (Ir : backend.BNames → IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗ ⌜bootCfgOk cfg⌝ ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos p.cl ∗ £ 3 ∗
        isDataStoreUB c img eqD L γd WLb ∗ snapUB c L γd ss ∗
        ⌜γr.raft = ⟨c.γ, [], W64 0⟩ ∧ kvPin c.γ γr.kv⌝ ∗
        srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft [] ∗ freshRestCold gr ∗
        dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate) ∗
        (crLink γr lw k0 γl).B ∗ (∀ γB : backend.BNames, Ir γB) ∗
        osAUncX (L := atCtxD L) (fun d => iprop(dataAbsU (GF := GF) γd (1 : Qp).half d ∗
          ⌜∀ D0, (d.db = some D0 ∨ d.pend = some D0) → bkPreImageU D0⌝))
          (fun d _ => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q dataMB }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend)) (Val #cfg)) (Val #false))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        (⌜err = GoInterface.nil⌝ ∗ (∃ d, Q d ()) ∗ isDataStoreOB c img eqD L γd WLb ∗
          snapUB c L γd ss ∗ freshOuterRows c img eqD p L γd bkl lw γl gr γr γs k0 Ir cfg WLb) ∨
        ⌜err ≠ GoInterface.nil⌝ }} :=
  dataU.bootstrapBackend_freshWriterErr errNe c img eqD p L cfg hdd hcl htrans hwb hdbo hT hR (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.Validate.specErr_errNe schema.wp_Validate) WLb

end Perennial.EtcdGrove.etcd_dist.Skel
