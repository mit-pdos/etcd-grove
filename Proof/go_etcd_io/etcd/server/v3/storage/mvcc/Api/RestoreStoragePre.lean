/- Restore a storage image while the timer retains its fractional witness. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.ImageBridge
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.RestoreTimerDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial.EtcdGrove.mvcc.api

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [backend_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- Derive the storage contracts before choosing index names. New fixes
the names once, while Restore chooses them when it installs the writer. -/
theorem storagePre_views
    (hrFE : backend.readTx.UnsafeForEach.spec (GF := GF) (hG := hG))
    (hCRT : backend.backend.ConcurrentReadTx.spec (GF := GF) (hG := hG))
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hFC : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))
    (hSz : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSzU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hcRL : backend.concurrentReadTx.RLock.spec (GF := GF) (hG := hG))
    (hcRU : backend.concurrentReadTx.RUnlock.spec (GF := GF) (hG := hG))
    (hcUR : backend.concurrentReadTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hrRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hrRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hrUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hrRLB : backend.readTx.RLock.specBare (GF := GF) (hG := hG))
    (hrRUB : backend.readTx.RUnlock.specBare (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hLO : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (hSP : backend.batchTxBuffered.UnsafeSeqPut.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hbUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hCB : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (hDel : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hLSR : backend.backend.LockForSafeRangeDelete.spec (GF := GF) (hG := hG))
    (hUSR : backend.backend.UnlockForSafeRangeDelete.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hrb : receiptBound GF ≤ 2 ^ 48) (bk : KBReal) (Pk : IProp GF) (L : Log) (c : Int) (u : Bool)
    (D : backend.Data) (γb : GName) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      mvccStorageForPre bk Pk L c u D ⊢
    ∃ (r : CmpRecs) (R : Log),
      ⌜bk.cm = true ∧ L = [[], []] ++ R ∧ restoreLogOk R ∧
        r.crev = c ∧ r.resumes = u ∧ leaseParams bk.P ∧ recsOk L r⌝ ∗
      restoreRcptM bk L ∗ ⧖ (logCh L) ∗
      (∀ (γi : IdxNames) (s : Loc) (γ : StoreNames), ⌜γ.bucket = γb ∧ γ.kb = some bk ∧ γ.idx = γi⌝ →
        storeSessT (storageVal (etcdStorage bk)) s γ Pk) ∗
      (∀ (γi : IdxNames) (s : Loc) (γ : StoreNames), ⌜γ.bucket = γb ∧ γ.kb = some bk ∧ γ.idx = γi⌝ →
        restoreFixM bk γ -∗ storeBackendTR (storageVal (etcdStorage bk)) s γ Pk r) ∗
      (∀ (γi : IdxNames) (γ : StoreNames), ⌜γ.bucket = γb ∧ γ.kb = some bk ∧ γ.idx = γi⌝ →
        keyCleanReadR (storageVal (etcdStorage bk)) (bucketViewC γ) iprop(storeRT γ ∗ restoreRegM bk)
          (kbRecs γ.kb γ.bucket r) r) ∗
      restoreImageSplitM bk γb L r D ∗ kbNoDelOff (some bk) ∗ kbRegRight (some bk) ∗
      restoreRegM bk ∗ kbWT (some bk) ∗ kbWT (some bk) ∗ kbSRM (some bk) ∗
      kbWTSupplyM (some bk) ∗
      mvcc.restoreReads bk ∗
      □ (∃ Pr : GMap GoString backend.BktData → IProp GF, backend.isBackend bk.γB bk.P (lateW bk.gx) Pk bk.be Pr) ∗
      □ (⧗ 1 ={⊤}=∗ backend.wbTok bk.γB) := by
  iintro ⟨#Hbpkg, #Hsch, Hfor⟩
  iunfold mvccStorageForPre at Hfor
  icases Hfor with ⟨%Hf, #Hrc, #Hb, #Hrp, #Hsz, Hv1, Hcv2, Hcl2, Ho, Hd1, Hx1, #Hvr,
    Hdl, Hsr, Hrs, Hrg, Hw1, Hw2, #Hsup, Hopen⟩
  icases Hb with ⟨%PrB, #Hb, #HU, #Hstamp⟩
  obtain ⟨hP, hcm, himg, hlp⟩ := Hf
  obtain ⟨r, hkim, hrc, hru, -⟩ := snap.imageOk_keyImageM himg
  have hkim' := hkim
  unfold keyImageM at hkim'
  simp only [↓reduceIte] at hkim'
  obtain ⟨ents, hk, hfin, hsched, hok, hpos, hcut⟩ := hkim'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hb, hwf', R, hR, hRne⟩ := himg
  subst hR
  ihave %Hlt := preceipt_lt _ $$ Hrc
  have hch := restoreLog_ch R hRne
  have hidx : IdxWf ([[], []] ++ R) [] :=
    ⟨hwf'.append_nil (by simp), by omega, by simp, hb.2⟩
  have hlok : restoreLogOk R := ⟨hRne, hidx⟩
  have hsign : recsSign r := recsOk_sign _ r hok
  have hwfD := imgFkWfD bk ([[], []] ++ R) r D hb hkim
  have hfin' : backend.dget D go!"meta" go!"finishedCompactRev" = mvcc.recBytes r.fin := hfin
  have hsched' : backend.dget D go!"meta" go!"scheduledCompactRev" = mvcc.recBytes r.sched := hsched
  have hfv : backend.fkVals D = (mvcc.recBytes r.fin, mvcc.recBytes r.sched) := by
    unfold backend.fkVals; rw [hfin', hsched']
  have hvd : backend.vData bk.P (D, ⟨∅, W64 0⟩) = backend.sData bk.P D := rfl
  have hkv : mvcc.keyView (backend.sData bk.P D) (mvcc.bucketOfEnts ents) := by
    rw [← hvd]; exact mvcc.keyView_of_dget hP hk
  have hds := (ghostVar_fractional (GF := GF) bk.γB.fkd (backend.fkVals D)).fractional
    (1 : Qp).half.half (1 : Qp).half.half
  have hxs := (ghostVar_fractional (GF := GF) bk.γB.dls (∅ : backend.VData)).fractional
    (1 : Qp).half.half (1 : Qp).half.half
  simp only [Qp.half_add_half] at hds hxs
  ihave #Hfv : backend.fkV bk.γB true $$ []
  · unfold backend.fkV; iexists _, _, _
    isimp only [backend.fkWInit_of_wf hwfD] at Hvr
    iunfold backend.fkVR at Hvr; iexact Hvr
  ihave Himg : restoreImageSplitM bk γb ([[], []] ++ R) r D $$ [Hv1 Hcv2 Hcl2 Ho Hd1 Hx1]
  · iunfold restoreImageSplitM
    iexists ents
    isplitl [Hv1]
    · simp only [mvcc.kbViewC, mvcc.bkViewC]
      iexists (backend.sData bk.P D)
      iframe Hv1; ipureintro; exact hkv
    isplitl [Hcv2 Hcl2 Hd1 Hx1]
    · iintro Hpre
      iunfold mvcc.preNewImageWit at Hpre
      icases Hpre with ⟨Hv2, Hx2, Hd2⟩
      isplitl [Hv2 Hcv2 Hcl2]
      · simp only [mvcc.kbViewC, mvcc.bkViewC]
        iexists (backend.sData bk.P D)
        isplitl [Hv2 Hcv2 Hcl2]
        · iunfold backend.bViewC; iframe Hv2 Hcv2 Hcl2
        · ipureintro; exact hkv
      · simp only [mvcc.kbVals]
        rw [← hfv]
        isplitl [Hd1 Hd2]
        · iunfold backend.fkdOwn; iapply hds.2; iframe Hd1 Hd2
        · iunfold backend.dlsOwn; iapply hxs.2; iframe Hx1 Hx2
    isplitl [Ho]
    · unfold mvcc.kbRecs
      by_cases hr : r = mvcc.CmpRecs.empty
      · have habs : backend.fkAbsD D := by
          intro n k hk'
          obtain ⟨rfl, hk'⟩ := hk'
          subst hr
          rcases hk' with rfl | rfl
          · rw [hsched']; rfl
          · rw [hfin']; rfl
        simp only [hr, ↓reduceIte]
        rw [mvcc.kbNoCmpF_some, backend.fkInit_of_abs habs]
        unfold mvcc.bkNoCmpF backend.fkFlag; iexact Ho
      · simp only [hr, ↓reduceIte]
        iexists _; unfold backend.fkFlag; iframe Ho
        unfold backend.fkOpenD backend.fkVD
        isimp only [backend.fkWInit_of_wf hwfD] at Hvr
        iexists (true, _); rw [← hfv]; iunfold backend.fkVR at Hvr; iexact Hvr
    isplitr
    · unfold backend.fkVM backend.fkVD
      isimp only [backend.fkWInit_of_wf hwfD] at Hvr
      iexists _, _, _; iunfold backend.fkVR at Hvr; iexact Hvr
    ipureintro; exact ⟨hok, hpos, hcut⟩
  ihave #Hsz1 := Hsz $$ %bk.γB %bk.be
  ihave #Hkc := keyCleanRead_of_backendC hRT hrRL hrRU hrUR hID hName hSafe bk hP Pk γb r hsign (Pr := PrB)
    $$ [$Hbpkg $Hsch $Hb $Hsz1]
  ihave Hrts := imgRdToks bk.γB bk.P bk.be nReaders $$ [Hrs Hopen]
  · iframe Hrs Hopen
  rw [etcdStorage_val]
  iexists r, R
  isplitr
  · ipureintro; exact ⟨hcm, rfl, hlok, hrc, hru, hlp, hok⟩
  isplitr
  · unfold restoreRcptM; simp only [hcm, ↓reduceIte]; iexact Hrc
  iframe Hrc
  isplitr
  · iintro %γi
    iapply storeSessT_of_backendC hrFE hCRT hRT hBT hFC hSz hSzU hcRL hcRU hcUR hrRL hrRU hrUR hrRLB hrRUB
      hLI hLO hSP hUL hbUR hCB hDel hID hName hSafe hLSR hUSR hUP bk hP Pk γb γi (Pr := PrB)
    iframe Hbpkg Hsch Hb Hrp Hsz1 Hfv HU Hstamp
  isplitr
  · iintro %γi %s %γ %hγ
    have hfx : restoreFixM (GF := GF) bk γ = storeDlReg bk.γB γi := by
      unfold restoreFixM; simp [hcm, hγ.2.2]
    rw [hfx]
    iintro Hfix
    ihave HbkTR := storeBackendTR_of_backendC hrFE hCRT hRT hBT hFC hSz hSzU hcRL hcRU hcUR hrRL hrRU hrUR hrRLB hrRUB
      hLI hLO hSP hUL hbUR hCB hDel hID hName hSafe hLSR hUSR hUP bk hP Pk γb γi r hsign PrB
      $$ [$Hbpkg $Hsch $Hb $Hrp $Hsz1 $Hfix $Hfv $HU $Hstamp]
    iapply HbkTR $$ %s %γ; ipureintro; exact hγ
  isplitr
  · iintro %γi %γ %hγ
    ihave Hk := Hkc $$ %γ %(And.intro hγ.1 hγ.2.1)
    unfold restoreRegM; simp only [hcm, ↓reduceIte, hγ.2.1, kbRecs_some]; iexact Hk
  iframe Himg
  isplitr
  · unfold kbNoDelOff; simp only [kbCmpM, hcm, ↓reduceIte]; itrivial
  isplitl [Hrg]; · simp only [kbRegRight]; iexact Hrg
  isplitl [Hdl]; · unfold restoreRegM; simp only [hcm, ↓reduceIte]; iexact Hdl
  isplitl [Hw1]; · simp only [kbWT]; iexact Hw1
  isplitl [Hw2]; · simp only [kbWT]; iexact Hw2
  isplitl [Hsr]; · unfold kbSRM; simp only [kbCmpM, hcm, kbSR, ↓reduceIte]; iexact Hsr
  isplitr; · simp only [kbWTSupplyM, kbCmpM, hcm, kbWTSupply, ↓reduceIte]; iexact Hsup
  isplitl [Hrts]
  · iunfold mvcc.restoreReads
    have hkrt : kbRT (GF := GF) (some bk) = bkRTx bk.γB bk.P bk.be := by unfold kbRT bkRTx; rfl
    rw [hkrt]; iexact Hrts
  iframe Hsup
  imodintro; iexists PrB; iexact Hb

/-- Prepare the split image and backend contracts for Restore. Both contracts
accept the fresh physical names chosen when Restore rebuilds the index. -/
theorem restore_of_storagePre
    (hrFE : backend.readTx.UnsafeForEach.spec (GF := GF) (hG := hG))
    (hCRT : backend.backend.ConcurrentReadTx.spec (GF := GF) (hG := hG))
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hFC : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))
    (hSz : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSzU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hcRL : backend.concurrentReadTx.RLock.spec (GF := GF) (hG := hG))
    (hcRU : backend.concurrentReadTx.RUnlock.spec (GF := GF) (hG := hG))
    (hcUR : backend.concurrentReadTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hrRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hrRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hrUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hrRLB : backend.readTx.RLock.specBare (GF := GF) (hG := hG))
    (hrRUB : backend.readTx.RUnlock.specBare (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hLO : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (hSP : backend.batchTxBuffered.UnsafeSeqPut.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hbUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hCB : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (hDel : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hLSR : backend.backend.LockForSafeRangeDelete.spec (GF := GF) (hG := hG))
    (hUSR : backend.backend.UnlockForSafeRangeDelete.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hrb : receiptBound GF ≤ 2 ^ 48)
    (bk : KBReal) (Pk' : IProp GF) (L : Log) (c : Int) (u : Bool) (s : Loc) (γ : StoreNames)
    (D : backend.Data) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      mvccStorageForPre bk Pk' L c u D ⊢
    ∃ (r : CmpRecs) (R : Log),
      ⌜bk.cm = true ∧ L = [[], []] ++ R ∧ restoreLogOk R ∧
        r.crev = c ∧ r.resumes = u ∧ leaseParams bk.P ∧ recsOk L r⌝ ∗
      restoreRcptM bk L ∗ ⧖ (logCh L) ∗
      (∀ p : PhysNames, ⌜p.bucket = γ.bucket ∧ p.kb = some bk⌝ →
        restoreFixM bk (γ.withPhys p) -∗ storeBackendTR (storageVal (etcdStorage bk)) s (γ.withPhys p) Pk' r) ∗
      (∀ p : PhysNames, ⌜p.bucket = γ.bucket ∧ p.kb = some bk⌝ →
        keyCleanReadR (storageVal (etcdStorage bk)) (bucketViewC (γ.withPhys p))
          iprop(storeRT (γ.withPhys p) ∗ restoreRegM bk)
          (kbRecs (γ.withPhys p).kb (γ.withPhys p).bucket r) r) ∗
      restoreImageSplitM bk γ.bucket L r D ∗ kbNoDelOff (some bk) ∗ kbRegRight (some bk) ∗
      restoreRegM bk ∗ kbSRM (some bk) ∗ kbWTSupplyM (some bk) ∗
      mvcc.restoreReads bk ∗
      □ (∃ Pr : GMap GoString backend.BktData → IProp GF, backend.isBackend bk.γB bk.P (lateW bk.gx) Pk' bk.be Pr) ∗
      □ (⧗ 1 ={⊤}=∗ backend.wbTok bk.γB) := by
  iintro H
  icases storagePre_views hrFE hCRT hRT hBT hFC hSz hSzU hcRL hcRU hcUR hrRL hrRU hrUR
      hrRLB hrRUB hLI hLO hSP hUL hbUR hCB hDel hID hName hSafe hLSR hUSR hUP hrb bk Pk' L c u D γ.bucket
    $$ H with ⟨%r,%R,Hok,Hrc,Hch,-,Htr,Hkc,Himg,Hnd,Hreg,Hdl,-,-,Hsr,Hsup,Hrts,Hb,Hwb⟩
  iexists r,R
  iframe Hok Hrc Hch Himg Hnd Hreg Hdl Hsr Hsup Hrts Hb Hwb
  isplitl [Htr]
  · iintro %p %hp
    iapply Htr $$ %((γ.withPhys p).idx) %s %(γ.withPhys p)
    ipureintro; exact ⟨hp.1,hp.2,rfl⟩
  iintro %p %hp
  iapply Hkc $$ %((γ.withPhys p).idx) %(γ.withPhys p)
  ipureintro; exact ⟨hp.1,hp.2,rfl⟩

end Perennial.EtcdGrove.mvcc.api
