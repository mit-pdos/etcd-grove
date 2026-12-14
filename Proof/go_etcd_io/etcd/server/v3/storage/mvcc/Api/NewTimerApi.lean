/-
Additive API-level timer-handoff law for `mvcc.api.New` (Interval 2, #92 7705340581):
* `mvccStorageForPre`: `mvccStorageFor` minus `preNewImageWit bk D` (the fractional `(view, dls, fkd)`
  witness parked in the caller's pre-writer timer invariant at backend open).
* `mvccStorageFor_split` & `etcdStorage_openM_split`: extract `preNewImageWit bk D` and
  `mvccStorageForPre` from `mvccStorageFor` or directly from `backend.newPostKPM`.
* `newStore_of_storagePre`: bridge `mvccStorageForPre` into `NewStore.specT`'s premises
  (`restoreImageSplitM`, `storeSessT`, `storeBackendTR`, `keyCleanReadR`, etc.).
* `newWatchableStore.specT` / `wp_proofT`, `mvcc.New.specT` / `wp_proofT`, and
  `mvcc.api.New.specT` / `wp_proofT`: additive timer-handoff constructors forwarding
  `newStoreHandoff` through `NewStore` (switching atomically at `writerReg_allocP` / `writerInv`
  allocation before `u = true` `compactLockfree`), returning `mvccBackend γ callerShare`,
  `TimerSlot.observing γ bk g_t`, caller post `Z γ r_t`, and the `TimerSlot` retirement wand.

Zero edits to existing `mvcc.api.New.spec`, `NewApi.lean`, `EtcdBackend.lean`, or trusted boundary.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackendM
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackendM
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.NewStoreTimerDefs
import all Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.NewStoreTimerDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.ImageBridge
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.Retire2
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.NewStoreApiLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.RdSupply
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.WatchTxnApi
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.New
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.newWatchableStore
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.NewStore
public import Spec.go_uber_org.zap.NewNop
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.newWatcherGroup
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore__Write
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.TODO
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore__syncWatchersLoop
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore__syncVictimsLoop
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvWatchFrac
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.NewWatchableLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.NewWatchableAt

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc
namespace api

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

/-- `MvccName` is countable (inherited from `StoreNames`'s `storeNames_countable`). -/
@[no_expose] instance mvccName_countable : Pos.Countable MvccName := storeNames_countable

section storage_pre
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- `mvccStorageFor` on `bk` at opened data `D`, with `preNewImageWit bk D` (`1/4` each of
`view`, `dls`, `fkd`) split out for the caller's pre-writer timer invariant. -/
def mvccStorageForPre (bk : KBReal) (Pk : IProp GF) (L : Log) (c : Int) (u : Bool)
    (D : backend.Data) : IProp GF :=
  iprop(⌜bridgeParams bk.P ∧ bk.cm = true ∧ snap.imageOk D L c u ∧ leaseParams bk.P⌝ ∗
    ⧖ (logCh L) ∗
    □ (∃ Pr : GMap GoString backend.BktData → IProp GF,
      backend.isBackend bk.γB bk.P (lateW bk.gx) Pk bk.be Pr ∗ rbUpdAll Pr) ∗
    □ backend.rdPool bk.γB bk.P bk.be ∗
    □ (∀ γ b', keySized γ bk.P b') ∗
    backend.bViewC bk.γB (1 : Qp).half (backend.sData bk.P D) true ∗
    ghostVar bk.γB.cvw (1 : Qp).half.half () ∗
    ghostVar bk.γB.cln (1 : Qp).half.half true ∗
    monoNatAuthOwn bk.γB.fk (1 : Qp).half (backend.fkInit D) ∗
    ghostVar bk.γB.fkd (1 : Qp).half.half (backend.fkVals D) ∗
    ghostVar bk.γB.dls (1 : Qp).half.half (∅ : backend.VData) ∗
    backend.fkVR bk.γB ((backend.fkWInit bk.P D, backend.hvWInit bk.P D),
      backend.fkInit D, backend.fkVals D) ∗
    backend.dlInit bk.γB ∗ backend.srSlot bk.be ∗
    ([∗list] _x ∈ List.replicate nReaders (), backend.rdTok bk.γB bk.P bk.be) ∗
    lateReg bk.gx ∗
    backend.wbTok bk.γB ∗ backend.wbTok bk.γB ∗ □ (⧗ 1 ={⊤}=∗ backend.wbTok bk.γB) ∗
    ([∗list] _x ∈ List.replicate nReaders (), backend.bOpen bk.γB backend.rdOpen))

/-- Split `mvccStorageFor` into `preNewImageWit bk D` and `mvccStorageForPre bk Pk L c u D`. -/
theorem mvccStorageFor_split (bk : KBReal) (Pk : IProp GF) (L : Log) (c : Int) (u : Bool) :
    mvccStorageFor (GF := GF) (etcdStorage bk) Pk L c u ⊢
      ∃ D : backend.Data, mvcc.preNewImageWit bk D ∗ mvccStorageForPre bk Pk L c u D := by
  iintro Hfor
  iunfold mvccStorageFor at Hfor
  icases Hfor with ⟨%bk', %D, %Hf, #Hrc, #Hb, #Hrp, #Hsz, Hv, Hdl, Hfk, Hsr, Hrs, Hrg, Hw1, Hw2,
    #Hsup, Hopen⟩
  obtain ⟨hB, hP, hcm, himg, hlp⟩ := Hf
  have hbk : bk' = bk := etcdStorage_inj hB
  cases hbk
  have hvd : backend.vData bk.P (D, ⟨∅, W64 0⟩) = backend.sData bk.P D := rfl
  iunfold backend.bViewC at Hv
  isimp only [hvd] at Hv
  icases Hv with ⟨Hv, Hcv, Hcl⟩
  have hvs := (ghostVar_fractional (GF := GF) bk.γB.view (backend.sData bk.P D)).fractional
    (1 : Qp).half.half (1 : Qp).half.half
  have hcs := (ghostVar_fractional (GF := GF) bk.γB.cvw ()).fractional
    (1 : Qp).half.half (1 : Qp).half.half
  have hls := (ghostVar_fractional (GF := GF) bk.γB.cln true).fractional
    (1 : Qp).half.half (1 : Qp).half.half
  simp only [Qp.half_add_half] at hvs hcs hls
  icases hvs.1 $$ Hv with ⟨Hv1, Hv2⟩
  icases hcs.1 $$ Hcv with ⟨Hcv1, Hcv2⟩
  icases hls.1 $$ Hcl with ⟨Hcl1, Hcl2⟩
  iunfold backend.fkCl at Hfk
  icases Hfk with ⟨Ho, Hd, Hx, #Hvr⟩
  iunfold backend.fkdOwn at Hd
  iunfold backend.dlsOwn at Hx
  have hds := (ghostVar_fractional (GF := GF) bk.γB.fkd (backend.fkVals D)).fractional
    (1 : Qp).half.half (1 : Qp).half.half
  have hxs := (ghostVar_fractional (GF := GF) bk.γB.dls (∅ : backend.VData)).fractional
    (1 : Qp).half.half (1 : Qp).half.half
  simp only [Qp.half_add_half] at hds hxs
  icases hds.1 $$ Hd with ⟨Hd1, Hd2⟩
  icases hxs.1 $$ Hx with ⟨Hx1, Hx2⟩
  iexists D
  isplitl [Hv2 Hx2 Hd2]
  · iunfold mvcc.preNewImageWit; iframe Hv2 Hx2 Hd2
  iunfold mvccStorageForPre
  isplitr
  · ipureintro; exact ⟨hP, hcm, himg, hlp⟩
  iframe Hrc Hb Hrp Hsz Hcv2 Hcl2 Ho Hd1 Hx1 Hvr Hdl Hsr Hrs Hrg Hw1 Hw2 Hsup Hopen
  iunfold backend.bViewC; iframe Hv1 Hcv1 Hcl1

/-- A snapshot installs the new backend before it obtains the write and reader tokens
needed to open MVCC storage. Split the image while its data `D` is still named. The timer
keeps its witness throughout the swap, and the caller can open the remaining storage
afterwards without taking that witness back. -/
theorem etcdStorage_openM.of_parts_pre (bk : KBReal) (Pk : IProp GF)
    (D : backend.Data) (L : Log) (c : Int) (u : Bool)
    (Pr : GMap GoString backend.BktData → IProp GF)
    (hP : bridgeParams bk.P) (hlp : leaseParams bk.P) (hcm : bk.cm = true) :
    backend.bViewC (GF := GF) bk.γB 1 (backend.vData bk.P (D, ⟨∅, W64 0⟩)) true ∗
      backend.fkCl bk.γB bk.P D ⊢
    mvcc.preNewImageWit bk D ∗
      (□ (∀ γ b', keySized γ bk.P b') ∗ mvccImage D L c u ∗
        backend.isBackend bk.γB bk.P (mvccW bk.gx) Pk bk.be Pr ∗ backend.rdPool bk.γB bk.P bk.be ∗
        backend.rdStock bk.γB bk.P bk.be ∗ backend.dlInit bk.γB ∗ backend.srSlot bk.be ∗
        mvccWReg bk.gx ∗ rbUpdAll Pr ∗ backend.wbTok bk.γB ∗ backend.wbTok bk.γB ∗
        □ (⧗ 1 ={⊤}=∗ backend.wbTok bk.γB) ∗ storageRest (etcdStorage bk) ={⊤}=∗
        mvccStorageForPre bk Pk L c u D ∗
        backend.rdTok bk.γB bk.P bk.be ∗ backend.rdTok bk.γB bk.P bk.be) := by
  rw [etcdStorage_rest]
  iintro ⟨HnV, HnFk⟩
  have hvd : backend.vData bk.P (D, ⟨∅, W64 0⟩) = backend.sData bk.P D := rfl
  iunfold backend.bViewC at HnV
  isimp only [hvd] at HnV
  icases HnV with ⟨Hv, Hcv, Hcl⟩
  have hvs := (ghostVar_fractional (GF := GF) bk.γB.view (backend.sData bk.P D)).fractional
    (1 : Qp).half.half (1 : Qp).half.half
  have hcs := (ghostVar_fractional (GF := GF) bk.γB.cvw ()).fractional
    (1 : Qp).half.half (1 : Qp).half.half
  have hls := (ghostVar_fractional (GF := GF) bk.γB.cln true).fractional
    (1 : Qp).half.half (1 : Qp).half.half
  simp only [Qp.half_add_half] at hvs hcs hls
  icases hvs.1 $$ Hv with ⟨Hv1, Hv2⟩
  icases hcs.1 $$ Hcv with ⟨Hcv1, Hcv2⟩
  icases hls.1 $$ Hcl with ⟨Hcl1, Hcl2⟩
  iunfold backend.fkCl at HnFk
  icases HnFk with ⟨Ho, Hd, Hx, #Hvr⟩
  iunfold backend.fkdOwn at Hd
  iunfold backend.dlsOwn at Hx
  have hds := (ghostVar_fractional (GF := GF) bk.γB.fkd (backend.fkVals D)).fractional
    (1 : Qp).half.half (1 : Qp).half.half
  have hxs := (ghostVar_fractional (GF := GF) bk.γB.dls (∅ : backend.VData)).fractional
    (1 : Qp).half.half (1 : Qp).half.half
  simp only [Qp.half_add_half] at hds hxs
  icases hds.1 $$ Hd with ⟨Hd1, Hd2⟩
  icases hxs.1 $$ Hx with ⟨Hx1, Hx2⟩
  isplitl [Hv2 Hx2 Hd2]
  · iunfold mvcc.preNewImageWit; iframe Hv2 Hx2 Hd2
  iintro ⟨#Hsz, Himg, #HnB, #HnPool, HnRT, HnDl, HnSr, Hreg, #HU, Hw1, Hw2, #Hsup, Hops⟩
  iunfold mvccImage at Himg
  icases Himg with ⟨#Hrc, %Himg⟩
  iunfold backend.rdStock at HnRT
  icases rep_sub _ 2 backend.rdStockN (by rw [backend.rdStockN_val]; omega) $$ HnRT
    with ⟨HnRT, Hrt2⟩
  simp only [List.replicate]
  icases BigSepL.bigSepL_cons.1 $$ Hrt2 with ⟨Hrt1, Hrt2⟩
  icases BigSepL.bigSepL_cons.1 $$ Hrt2 with ⟨Hrt2, -⟩
  imodintro
  iframe Hrt1 Hrt2
  iunfold mvccStorageForPre
  isplitr
  · ipureintro; exact ⟨hP, hcm, Himg, hlp⟩
  iunfold mvccW at HnB
  iunfold mvccWReg at Hreg
  iframe Hrc
  isplitr
  · iexists Pr; iframe HnB HU
  iframe HnPool Hsz Hcv2 Hcl2 Ho Hd1 Hx1 Hvr HnDl HnSr HnRT Hreg Hw1 Hw2 Hsup Hops
  iunfold backend.bViewC; iframe Hv1 Hcv1 Hcl1

/-- Open a tagged backend post (`newPostKPM`) directly into `preNewImageWit bk D` +
`mvccStorageForPre bk Pk L c u D` + `backendRestM` + two client `rdTok`s. -/
theorem etcdStorage_openM_split (bk : KBReal) (Pk K : backend.BNames → IProp GF) (D : backend.Data)
    (L : Log) (c : Int) (u : Bool) (t : Option Fs.Ino)
    (Pr : backend.BNames → GMap GoString backend.BktData → IProp GF)
    (Hk : backend.BNames → backend.Data → IProp GF)
    (hP : bridgeParams bk.P) (hlp : leaseParams bk.P) (hcm : bk.cm = true) :
    □ (∀ γ b', keySized (GF := GF) γ bk.P b') ∗ mvccImage D L c u ∗
      backend.newPostKPM bk.γB bk.P (fun _ => mvccW bk.gx) Pk K bk.be D t Pr Hk ∗
      mvccWReg bk.gx ∗ rbUpdAll (Pr bk.γB) ∗
      backend.wbTok bk.γB ∗ backend.wbTok bk.γB ∗ □ (⧗ 1 ={⊤}=∗ backend.wbTok bk.γB) ∗
      ([∗list] _x ∈ List.replicate (backend.rdStockN - 2) (), backend.bOpen bk.γB backend.rdOpen) ={⊤}=∗
      mvcc.preNewImageWit bk D ∗ mvccStorageForPre bk (Pk bk.γB) L c u D ∗
      backendRestM bk.γB bk.P K bk.be D t ∗
      backend.rdTok bk.γB bk.P bk.be ∗ backend.rdTok bk.γB bk.P bk.be := by
  iintro ⟨#Hsz, Himg, Hpost, Hreg, #HU, Hw1, Hw2, #Hsup, Hops⟩
  icases (backend.newPostKPM_named bk.γB bk.P (fun _ => mvccW bk.gx) Pk K bk.be D t Pr Hk) $$ Hpost with
    ⟨#HnBS, #HnSC, HnK, HnV, HnH, HnRB, #HnPool, HnRA, HnRT, HnDl, HnFk, HnSr⟩
  ihave #HnB := backend.isBackendS_isBackend _ _ _ _ _ _ bk.be (Pr bk.γB) $$ HnBS
  icases etcdStorage_openM.of_parts_pre bk (Pk bk.γB) D L c u (Pr bk.γB) hP hlp hcm
    $$ [$HnV $HnFk] with ⟨Hwit, Hopen⟩
  isimp only [etcdStorage_rest] at Hopen
  imod Hopen $$ [$Hsz $Himg $HnB $HnPool $HnRT $HnDl $HnSr $Hreg $HU $Hw1 $Hw2 $Hsup $Hops]
    with ⟨Hstorage, Hrt1, Hrt2⟩
  imodintro
  iframe Hwit Hstorage Hrt1 Hrt2
  iunfold backendRestM
  iframe HnK HnH HnRB HnPool HnRA
  iexists _, _, _
  iframe HnB HnSC

/-- Bridge `mvccStorageForPre` into the internal premises of `NewStore.specT` (replacing
`restoreImageM` with `restoreImageSplitM`). -/
theorem newStore_of_storagePre
    [backend_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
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
    (D : backend.Data) (γb : GName) (γi : IdxNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      mvccStorageForPre bk Pk L c u D ⊢
    ∃ (r : CmpRecs) (R : Log),
      ⌜bk.cm = true ∧ L = [[], []] ++ R ∧ restoreLogOk R ∧
        r.crev = c ∧ r.resumes = u ∧ leaseParams bk.P ∧ recsOk L r⌝ ∗
      restoreRcptM bk L ∗ ⧖ (logCh L) ∗
      (∀ (s : Loc) (γ : StoreNames), ⌜γ.bucket = γb ∧ γ.kb = some bk ∧ γ.idx = γi⌝ →
        storeSessT (storageVal (etcdStorage bk)) s γ Pk) ∗
      (∀ (s : Loc) (γ : StoreNames), ⌜γ.bucket = γb ∧ γ.kb = some bk ∧ γ.idx = γi⌝ →
        restoreFixM bk γ -∗ storeBackendTR (storageVal (etcdStorage bk)) s γ Pk r) ∗
      (∀ γ : StoreNames, ⌜γ.bucket = γb ∧ γ.kb = some bk ∧ γ.idx = γi⌝ →
        keyCleanReadR (storageVal (etcdStorage bk)) (bucketViewC γ) iprop(storeRT γ ∗ restoreRegM bk)
          (kbRecs γ.kb γ.bucket r) r) ∗
      restoreImageSplitM bk γb L r D ∗ kbNoDelOff (some bk) ∗ kbRegRight (some bk) ∗
      restoreRegM bk ∗ kbWT (some bk) ∗ kbWT (some bk) ∗ kbSRM (some bk) ∗
      kbWTSupplyM (some bk) ∗
      ([∗list] _x ∈ List.replicate nReaders (), kbRT (some bk)) ∗
      □ (∃ Pr : GMap GoString backend.BktData → IProp GF, backend.isBackend bk.γB bk.P (lateW bk.gx) Pk bk.be Pr) ∗
      □ (⧗ 1 ={⊤}=∗ backend.wbTok bk.γB) := by
  iintro ⟨#Hbpkg, #Hsch, Hfor⟩
  iunfold mvccStorageForPre at Hfor
  icases Hfor with ⟨%Hf, #Hrc, #Hb, #Hrp, #Hsz, Hv1, Hcv2, Hcl2, Ho, Hd1, Hx1, #Hvr,
    Hdl, Hsr, Hrs, Hrg, Hw1, Hw2, #Hsup, Hopen⟩
  icases Hb with ⟨%PrB, #Hb, #HU⟩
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
  ihave #Hsess := storeSessT_of_backendC hrFE hCRT hRT hBT hFC hSz hSzU hcRL hcRU hcUR hrRL hrRU hrUR hrRLB hrRUB
    hLI hLO hSP hUL hbUR hCB hDel hID hName hSafe hLSR hUSR hUP bk hP Pk γb γi (Pr := PrB)
    $$ [$Hbpkg $Hsch $Hb $Hrp $Hsz1 $Hfv $HU]
  ihave Hrts := imgRdToks bk.γB bk.P bk.be nReaders $$ [Hrs Hopen]
  · iframe Hrs Hopen
  rw [show (storageVal (etcdStorage bk) : GoInterface) = interface.mkOk
    (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #bk.be from rfl]
  iexists r, R
  isplitr
  · ipureintro; exact ⟨hcm, rfl, hlok, hrc, hru, hlp, hok⟩
  isplitr
  · unfold restoreRcptM; simp only [hcm, ↓reduceIte]; iexact Hrc
  iframe Hrc Hsess
  isplitr
  · iintro %s %γ %hγ
    have hfx : restoreFixM (GF := GF) bk γ = storeDlReg bk.γB γi := by
      unfold restoreFixM; simp [hcm, hγ.2.2]
    rw [hfx]
    iintro Hfix
    ihave HbkTR := storeBackendTR_of_backendC hrFE hCRT hRT hBT hFC hSz hSzU hcRL hcRU hcUR hrRL hrRU hrUR hrRLB hrRUB
      hLI hLO hSP hUL hbUR hCB hDel hID hName hSafe hLSR hUSR hUP bk hP Pk γb γi r hsign PrB
      $$ [$Hbpkg $Hsch $Hb $Hrp $Hsz1 $Hfix $Hfv $HU]
    iapply HbkTR $$ %s %γ; ipureintro; exact hγ
  isplitr
  · iintro %γ %hγ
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
  · have hkrt : kbRT (GF := GF) (some bk) = bkRTx bk.γB bk.P bk.be := by unfold kbRT bkRTx; rfl
    rw [hkrt]; iexact Hrts
  iframe Hsup
  imodintro; iexists PrB; iexact Hb

end storage_pre

/-! ### Additive `newWatchableStore.specT`, `mvcc.New.specT`, and `mvcc.api.New.specT` -/

section watchable_and_api
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- Post-handoff client resources forwarded from `newWatchableStore.specT` / `mvcc.New.specT`
into `mvcc.api.New.wp_proofT` (`pndPart (1/4)` and `#nlLb` already consumed by `watchStoreInv`). -/
def newWsClientT (γ : mvcc.StoreNames) (d : mvcc.KBReal) (c : Int) (st : Loc)
    (Z : mvcc.api.MvccName → GName → IProp GF) : IProp GF :=
  iprop(mvcc.api.crevAuth γ.api (1 : Qp).half.half c ∗
    mvcc.api.crevAtLeast γ.api c ∗
    mvcc.api.shareTok γ.api mvcc.api.TimerSlot.callerShare ∗
    mvcc.api.locIs γ.api st ∗
    ownTokAuth γ.api.rdk 0 ∗
    ∃ (o : mvcc.StoreObjs) (r_t g_t : GName),
      mvcc.curAt γ (DFrac.own mvcc.api.TimerSlot.callerShare.half.half.half) o ∗
      mvcc.api.TimerSlot.observing (mvcc.api.mvccNameOf γ) d g_t ∗
      Z (mvcc.api.mvccNameOf γ) r_t ∗
      □ (∀ N : CoPset, ⌜↑mvcc.api.mvccN ⊆ N⌝ -∗
          mvcc.api.TimerSlot.live r_t -∗ mvcc.api.TimerSlot.observing (mvcc.api.mvccNameOf γ) d g_t ={N}=∗
          mvcc.api.shareTok γ.api mvcc.api.TimerSlot.quarter ∗
            mvcc.curAt γ (DFrac.own mvcc.api.TimerSlot.quarter.half.half.half) o))

abbrev newWatchableStore.specT : Prop :=
  ∀ [ReceiptBoundLe GF (2 ^ 48)] (lg : Loc) (b le : GoInterface) (cfg : StoreConfig)
    (d : mvcc.KBReal) (D : backend.Data) (γb γl : GName) (P : IProp GF) (rd0 : GoFunc)
    (γi : mvcc.IdxNames) (γok γtag : GName) (M : GMap w64 mvcc.Log) (Perm : Int → IProp GF)
    (R : mvcc.Log) (r : mvcc.CmpRecs) (Ls : List w64)
    (hk : Option val) (Pre Q Post X Y : IProp GF) (dq : DFrac)
    (E : CoPset) (Z : mvcc.api.MvccName → GName → IProp GF),
  d.cm = true →
  mvcc.api.MvccReachable ⟨[[], []] ++ R, r.crev, none⟩ →
  {{ ⌜mvcc.batchLimitOk cfg.CompactionBatchLimit' ∧ mvcc.restoreLogOk R⌝ ∗
      zapLoggerOrNil lg ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      (∀ (s : Loc) (γ : mvcc.StoreNames), ⌜γ.bucket = γb ∧ γ.kb = some d ∧ γ.idx = γi⌝ →
        mvcc.storeSessT b s γ P) ∗
      (∀ (s : Loc) (γ : mvcc.StoreNames), ⌜γ.bucket = γb ∧ γ.kb = some d ∧ γ.idx = γi⌝ →
        mvcc.restoreFixM d γ -∗ mvcc.storeBackendTR b s γ P r) ∗
      (∀ γ : mvcc.StoreNames, ⌜γ.bucket = γb ∧ γ.kb = some d ∧ γ.idx = γi⌝ →
        mvcc.keyCleanReadR b (mvcc.bucketViewC γ) iprop(mvcc.storeRT γ ∗ mvcc.restoreRegM d)
          (mvcc.kbRecs γ.kb γ.bucket r) r) ∗ mvcc.restoreRegM d ∗
      mvcc.restoreImageSplitM d γb ([[], []] ++ R) r D ∗ mvcc.restoreRcptM d ([[], []] ++ R) ∗
      mvcc.kbNoDelOff (some d) ∗ mvcc.kbRegRight (some d) ∗
      mvcc.kbWT (some d) ∗ mvcc.kbWT (some d) ∗ mvcc.kbSRM (some d) ∗
      ([∗list] _x ∈ List.replicate mvcc.nReaders (), mvcc.kbRT (some d)) ∗
      lease.lessorRdOf γl ∗ mvcc.isLessor le γl ∗ lease.rdOwn γl rd0 ∗
      lease.leaseOwn γl Ls ∅ ∗
      ⌜∀ it lid, (mvcc.pendItems ([[], []] ++ R) []).lookup it = some lid →
        lid ∈ Ls ∧ (it.Key'.length : Int) < 2 ^ 63 - 1⌝ ∗
      mvcc.idxFresh γi ∗ ghostMapAuth γok 1 M ∗
      (⌜([[], []] ++ R).length ≤ 2⌝ ∨ (W64 (([[], []] ++ R).length : Int)) ↪[γok]□ ([[], []] ++ R) ∨
        (W64 0) ↪[γok]□ ([] : mvcc.Log)) ∗
      (⌜r.finRev = -1⌝ ∨ □ Perm r.finRev) ∗ (⌜r.crev = -1⌝ ∨ □ Perm r.crev) ∗
      mvcc.resumeCtxM d r P hk Pre Q Post dq X Y ∗
      (if r.resumes then mvcc.kbWTSupplyM (some d) else iprop(True)) ∗
      mvcc.api.newStoreHandoff d D ([[], []] ++ R) r.crev E Z }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.mvcc.newWatchableStore)) (Val #lg))
      (Val #b)) (Val #le)) (Val #cfg))
  {{ (s : Loc), RET #s; ∃ (st : Loc) (γ : mvcc.WsNames), ⌜γ.st.bucket = γb ∧ γ.st.leases = γl ∧
        γ.st.kb = some d ∧ γ.st.idx = γi ∧ γ.st.cok = γok ∧ γ.tag = γtag ∧ γ.st.cm = d.cm⌝ ∗
      mvcc.isWatchableStore s st γ ∗ (∃ rd : GoFunc, lease.rdOwn γl rd ∗ mvcc.rdIs rd s st γ ∗
        mvcc.rdCalls rd (go.GoType.PointerType watchableStore.ty) #s) ∗ mvcc.hookP γ.st P ∗
      mvcc.watchToks γ (2 ^ 63 - 3) ∗ ghostMapAuth γ.st.cok 1 M ∗
      ([∗list] _x ∈ List.replicate (mvcc.nReaders - mvcc.nJobRd (some d)) (),
        mvcc.watchReader s st γ) ∗
      (∃ stc : Loc, s.[watchableStore, go!"stopc"] ↦□ stc ∗ mvcc.stopCloser stc) ∗
      mvcc.storeCloserM st γ.st r.crev ∗
      mvcc.retiredAt γ.st (mvcc.nJobRd (some d)) ∗
      mvcc.crevPermIs γ.st Perm ∗
      typedPointsto (mvcc.wsWgAddr s) (zero_val sync.WaitGroup) (DFrac.own 1) ∗
      mvcc.writerReg st γ.st ∗
      newWsClientT γ.st d r.crev st Z ∗
      lease.leaseOwn γl Ls (mvcc.pendItems ([[], []] ++ R) []) ∗
      mvcc.resumeBackM d r hk dq Post Y ∗ £ 1 ∗ mvcc.revLentI γ.st false }}

theorem newWatchableStore.wp_proofT
    (hNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (hNewStore : mvcc.NewStore.specT (GF := GF) (hG := hG))
    (hNewWG : mvcc.newWatcherGroup.spec (GF := GF) (hG := hG))
    (hsplit : adt.ownIvt_split.spec (GF := GF) (hG := hG))
    (hWrite : mvcc.watchableStore.Write.spec (GF := GF) (hG := hG))
    (hTODO : traceutil.TODO.spec (GF := GF) (hG := hG)) :
    newWatchableStore.specT (GF := GF) (hG := hG) := by
  intro _ lg b le cfg d D γb γl P rd0 γi γok γtag M Perm R r Ls hk Pre Q Post X Y dq E Z hcmT hreach
  wp_start as ⟨%Hpre, #Hzl, #Hpkg, Hsess, Hbtr, Hkcr, Hreg, Himg, Hrcpt, #Hnd, Hrg, Hwt1, Hwt2, Hsrm, Hrts, Hlrd,
    #Hlessor, Hro, Hlo, %Hpend, Hifresh, Hok0, Hcert0, Hfin, Hcrv, Hres, Hsup, Hhandoff⟩
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_auto
  wp_join iprop(∃ lg' : Loc, lg_ptr ↦ lg' ∗ zapLoggerOrNil lg') with [lg] as ⟨%lg', lg, #Hzl'⟩
  · wp_apply hNop as %l #Hlz
    ihave #Hl := zapLoggerOk_orNil l $$ Hlz
    isplitr; · ipureintro; rfl
    iexists l; iframe lg; iexact Hl
  · iexists lg; iframe lg; iexact Hzl
  wp_apply (hNewStore _ b le cfg d D γb γl P rd0 γi γok M Perm R r Ls hk Pre Q Post X Y dq E Z hcmT hreach)
    $$ [$Hsess $Hbtr $Hkcr $Hreg $Himg $Hrcpt $Hnd $Hrg $Hwt1 $Hwt2 $Hsrm $Hrts $Hlrd $Hlessor $Hro
      $Hlo $Hifresh $Hok0 $Hcert0 $Hfin $Hcrv $Hres $Hsup $Hhandoff] as %st
    ⟨%γs, ⟨%hγb, %hγl, %hγk, %hγw, %hγi, %hγok, %hγcm⟩, #Hst, ⟨%rd1, Hro, -⟩, Hok, #HhookP, Hviews,
      Hreaders, #Hcert, HlogQ, Hsclose, Hfw, Hwsd, Hret, #HcpIs, #Hwreg, Hnc, Hlo, Hrb, Hlc, HrevL⟩
  · iframe #; ipureintro; exact ⟨Hpre, Hpend⟩
  ihave #Hfrz : mvcc.wsFrozenM γs $$ []
  · unfold mvcc.wsFrozenM; rw [hγcm, hcmT]; simp only [↓reduceIte]; itrivial
  ihave Hreaders := mvcc.storeReaders_of st γs _ $$ Hreaders
  wp_apply chan.wp_make2 (V := Unit) $$ [] as %vc %γv ⟨#Hvc, %Hvcap, Hvown⟩
  · ipureintro; decide
  wp_apply hNewWG as %gu Hgu
  wp_apply hNewWG as %gs Hgs
  wp_apply chan.wp_make1 (V := Unit) as %stc %γstc ⟨#Hstc, %Hstcap, Hstown⟩
  iStructNamed «$r0»
  icases Hviews with ⟨%rv0, %wv0, HRV, -, HWV, -⟩
  ipersist store; ipersist victimc; ipersist stopc
  ihave #Hst' := Hst; iunfold mvcc.isStore at Hst'; iNamed Hst'
  wp_alloc rv as Hrv; (try wp_auto)
  wp_alloc wv as Hwv; (try wp_auto)
  ihave #Hlessor1 := Hlessor; iunfold mvcc.isLessor at Hlessor1
  icases Hlessor1 with ⟨%lp, %Hli, -, -, -, -, #HSetRD⟩
  subst Hli
  iStructNamed Hrv; ipersist kv; ipersist HRV
  iStructNamedSuffix Hwv "W"; ipersist kvW; ipersist HWV
  imod ghost_map_alloc_empty (K := Loc) (V := mvcc.WatcherNames) (GF := GF) with ⟨%γm, Hmeta⟩
  imod mono_list_own_alloc (GF := GF) (([[], []] ++ R) : mvcc.Log) with ⟨%γwl, Hwl1, -⟩
  imod ghostVar_alloc (GF := GF) (mvcc.wsInitAt ([[], []] ++ R)) with ⟨%γwst, Hwst⟩
  imod ownTokAuth_alloc (GF := GF) with ⟨%γt, Hta⟩
  imod ownTokAuth_add (2 ^ 63 - 3) γt 0 $$ Hta with ⟨Hta, Htw⟩
  imod mono_nat_own_alloc (GF := GF) (mvcc.wsInitAt ([[], []] ++ R)).Lmu.length with ⟨%γrel, Hrel, -⟩
  let γ : mvcc.WsNames := ⟨γs, γm, γwl, γwst, γt, γrel, γtag⟩
  ihave Hwt : mvcc.watchBudget γ 1 (∅ : GMap Loc mvcc.WatcherNames) $$ [Hta]
  · iunfold mvcc.watchBudget; iexists 0 + (2 ^ 63 - 3); iframe Hta
    ipureintro; rw [GMap.map_size_empty]; omega
  ihave Hsy := Hgs $$ %(mvcc.syncedAddr «$r0_ptr») synced
  ihave Hun := Hgu $$ %(mvcc.unsyncedAddr «$r0_ptr») unsynced
  ihave Hwsf : mvcc.wsFields «$r0_ptr» γ 1 $$ [Hfw Hwsd]
  · iunfold mvcc.wsFields; iexists st; iframe store Hfw; iunfold mvcc.wsDep at Hwsd; iexact Hwsd
  iunfold mvcc.api.newClientT at Hnc
  icases Hnc with ⟨Hpq, #Hnlb, Hcr4, #Hclb, Htok, #Hloc, Hrdk, HobsT⟩
  ihave Hrel : mvcc.relAuth γ 1 (mvcc.wsInitAt ([[], []] ++ R)).Lmu $$ [Hrel Hpq]
  · iunfold mvcc.relAuth; iframe Hrel; iunfold mvcc.wsSlot
    isplitl [Hpq]; · iexact Hpq
    · simp only [mvcc.wsInitAt]; iexact Hnlb
  ihave Hbody : mvcc.watchStoreInv «$r0_ptr» γ 1 $$ [Hwst Hwl1 Hsy Hun victims Hmeta Hwt HlogQ Hrel Hwsf]
  · iunfold mvcc.watchStoreInv
    iexists mvcc.wsInitAt ([[], []] ++ R)
    isplitl [Hwst Hwl1 Hsy Hun victims Hmeta Hwt HlogQ]
    rotate_left
    · iframe Hrel Hwsf; ipureintro
      exact ⟨mvcc.wsInitAt_settled _, mvcc.wsInitAt_srBelow _, mvcc.wsInitAt_unsRst _⟩
    iunfold mvcc.watchStoreBody; simp only [named, mvcc.wsInitAt]
    iframe Hwst Hsy Hun victims Hmeta Hwt
    isplitl [Hwl1 HlogQ]; · iunfold mvcc.wlogQ; iframe Hwl1; iexact HlogQ
    isplitr; · iexact Hcert
    isplitr; · iunfold mvcc.wsWatchFrozen; itrivial
    isplitr; · iapply ownSlice_nil
    isplitr; · iapply ownSliceCap_nil
    isplitr; · ipureintro; rfl
    isplitr; · rw [List.zip_nil_left]; iapply BigSepL.bigSepL_nil.2; iempintro
    isplitr; · iapply BigSepM.bigSepM_empty.2; iempintro
    isplitr; · iapply BigSepM.bigSepM_empty.2; iempintro
    isplitr; · iapply BigSepM.bigSepM_empty.2; iempintro
    isplitr; · iapply BigSepM.bigSepM_empty.2; iempintro
    isplitr; · iapply BigSepM.bigSepM_empty.2; iempintro
    ipureintro; exact mvcc.wsInitAt_ok _
  haveI := mvcc.watchStoreInv_fractional hsplit «$r0_ptr» γ
  imod sync.init_RWMutex (mvcc.watchStoreInv «$r0_ptr» γ) (mvcc.wsMuAddr «$r0_ptr») $$ Hbody mu with Hmus
  icases sync.ownRWMutex_slots_guard _ _ $$ Hmus with ⟨Hmus, #Hmug⟩
  imod start_bag (V := Unit) (fun _ => iprop(True)) _ vc γv trivial $$ Hvc Hvown with #Hvcb
  imod alloc_broadcast_chan (E := ⊤) iprop(True) γstc stc $$ Hstc Hstown with Hstop
  ihave #Hstop0 := ownBroadcastChan_Unknown _ _ _ _ $$ Hstop
  ihave #Hws : mvcc.isWatchableStore «$r0_ptr» st γ $$ []
  · iunfold mvcc.isWatchableStore; iexists vc, stc, rv, γv; simp only [named]
    iframe store Hst HRV kv Hmug victimc Hvcb stopc Hfrz
    isplitr; · iexists wv; iframe HWV kvW
    isplitr; · iunfold mvcc.isStopChan; iexists γstc; iexact Hstop0
    ipureintro; exact hγw
  ipersist s; (try wp_auto)
  wp_apply HSetRD $$ [Hro] as Hro
  · rw [hγl]; iexact Hro
  (try wp_auto)
  iapply HΦ
  iexists st, γ
  isplitr; · ipureintro; exact ⟨hγb, hγl, hγk, hγi, hγok, rfl, hγcm⟩
  isplitr; · iexact Hws
  isplitl [Hro]
  · iexists _; rw [← hγl]; iframe Hro
    isplitl []
    · iunfold mvcc.rdIs
      isplitr; · ipureintro; intro h; injection h with _ _ h3; cases h3
      iintro !> %Pw %Pre %Q %fw %G %Φ' !> ⟨Hrd, Hwt, Hh, Hpre, #Hfw, HG, #HFG⟩ HΦ'
      ihave #Htpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.traceutil $$ []
      · iPkgInit
      ihave #Hmpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
      · iPkgInit
      wp_auto
      wp_apply hTODO as %tr ⟨%Htrnn, Htr⟩
      wp_apply (hWrite «$r0_ptr» st γ tr Pw Pre Q fw true G)
        $$ [$Hrd $Hwt $Hh $Hpre $Htr $HG] as %tw %ilog %crev ⟨Htw, HQ, Hh', HG⟩
      · iframe #; ipureintro; exact Htrnn
      iapply HΦ'; iframe HQ Hh' HG; iexists ilog, crev; iexact Htw
    iunfold mvcc.rdCalls
    isplitr; · ipureintro; intro h; injection h with _ _ h3; cases h3
    iintro !> %Pre %Ψ %hTODO' #Hw %Φ' !> HPre HΦ'
    ihave #Htpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.traceutil $$ []
    · iPkgInit
    wp_auto
    wp_apply hTODO' as %tr ⟨%Htrnn, Htr⟩
    wp_apply Hw $$ [$HPre $Htr] as %t Ht
    · ipureintro; exact Htrnn
    (try wp_auto)
    iapply HΦ'; iexact Ht
  iframe HhookP Hsclose wg Hret Hlo Hrb
  isplitl [Htw]; · iunfold mvcc.watchToks; iexact Htw
  isplitl [Hok]; · iexact Hok
  isplitr [Hstop Hcr4 Htok Hlc Hrdk HobsT HrevL]
  · have hjr : mvcc.nJobRd (some d) ≤ mvcc.nReaders := by
      have := mvcc.nReaders_val; have := mvcc.nJobRd_le (some d); omega
    ihave Hmus := mvcc.rep_nReaders _ $$ Hmus
    icases mvcc.rep_sub _ (mvcc.nJobRd (some d)) _ hjr $$ Hmus with ⟨Hmus, -⟩
    iapply mvcc.watchReaders_of «$r0_ptr» st γ; iframe Hreaders Hmus
  iframe HcpIs Hwreg Hlc HrevL
  isplitl [Hstop]
  · iexists stc; iframe stopc; iunfold mvcc.stopCloser; iexists γstc; iexact Hstop
  iunfold newWsClientT
  iframe Hcr4 Hclb Htok Hloc Hrdk HobsT

abbrev mvccNew.specT : Prop :=
  ∀ [ReceiptBoundLe GF (2 ^ 48)] (lg : Loc) (b le : GoInterface) (cfg : StoreConfig)
    (d : mvcc.KBReal) (D : backend.Data) (γb γl : GName) (P : IProp GF) (rd0 : GoFunc)
    (γi : mvcc.IdxNames) (γok γtag : GName) (M : GMap w64 mvcc.Log) (Perm : Int → IProp GF)
    (R : mvcc.Log) (r : mvcc.CmpRecs) (Ls : List w64)
    (hk : Option val) (Pre Q Post X Y : IProp GF) (dq : DFrac)
    (E : CoPset) (Z : mvcc.api.MvccName → GName → IProp GF),
  d.cm = true →
  mvcc.api.MvccReachable ⟨[[], []] ++ R, r.crev, none⟩ →
  {{ ⌜mvcc.batchLimitOk cfg.CompactionBatchLimit' ∧ mvcc.restoreLogOk R⌝ ∗
      zapLoggerOrNil lg ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      (∀ (s : Loc) (γ : mvcc.StoreNames), ⌜γ.bucket = γb ∧ γ.kb = some d ∧ γ.idx = γi⌝ →
        mvcc.storeSessT b s γ P) ∗
      (∀ (s : Loc) (γ : mvcc.StoreNames), ⌜γ.bucket = γb ∧ γ.kb = some d ∧ γ.idx = γi⌝ →
        mvcc.restoreFixM d γ -∗ mvcc.storeBackendTR b s γ P r) ∗
      (∀ γ : mvcc.StoreNames, ⌜γ.bucket = γb ∧ γ.kb = some d ∧ γ.idx = γi⌝ →
        mvcc.keyCleanReadR b (mvcc.bucketViewC γ) iprop(mvcc.storeRT γ ∗ mvcc.restoreRegM d)
          (mvcc.kbRecs γ.kb γ.bucket r) r) ∗ mvcc.restoreRegM d ∗
      mvcc.restoreImageSplitM d γb ([[], []] ++ R) r D ∗ mvcc.restoreRcptM d ([[], []] ++ R) ∗
      mvcc.kbNoDelOff (some d) ∗ mvcc.kbRegRight (some d) ∗
      mvcc.kbWT (some d) ∗ mvcc.kbWT (some d) ∗ mvcc.kbSRM (some d) ∗
      ([∗list] _x ∈ List.replicate mvcc.nReaders (), mvcc.kbRT (some d)) ∗
      lease.lessorRdOf γl ∗ mvcc.isLessor le γl ∗ lease.rdOwn γl rd0 ∗
      lease.leaseOwn γl Ls ∅ ∗
      ⌜∀ it lid, (mvcc.pendItems ([[], []] ++ R) []).lookup it = some lid →
        lid ∈ Ls ∧ (it.Key'.length : Int) < 2 ^ 63 - 1⌝ ∗
      mvcc.idxFresh γi ∗ ghostMapAuth γok 1 M ∗
      (⌜([[], []] ++ R).length ≤ 2⌝ ∨ (W64 (([[], []] ++ R).length : Int)) ↪[γok]□ ([[], []] ++ R) ∨
        (W64 0) ↪[γok]□ ([] : mvcc.Log)) ∗
      (⌜r.finRev = -1⌝ ∨ □ Perm r.finRev) ∗ (⌜r.crev = -1⌝ ∨ □ Perm r.crev) ∗
      mvcc.resumeCtxM d r P hk Pre Q Post dq X Y ∗
      (if r.resumes then mvcc.kbWTSupplyM (some d) else iprop(True)) ∗
      mvcc.api.newStoreHandoff d D ([[], []] ++ R) r.crev E Z }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.mvcc.New)) (Val #lg))
      (Val #b)) (Val #le)) (Val #cfg))
  {{ (s : Loc), RET #(interface.mkOk (go.GoType.PointerType watchableStore.ty) #s);
      ∃ (st : Loc) (γ : mvcc.WsNames), ⌜γ.st.bucket = γb ∧ γ.st.leases = γl ∧
        γ.st.kb = some d ∧ γ.st.idx = γi ∧ γ.st.cok = γok ∧ γ.tag = γtag ∧ γ.st.cm = d.cm⌝ ∗
        mvcc.isWatchableStore s st γ ∗ (∃ rd : GoFunc, lease.rdOwn γl rd ∗ mvcc.rdIs rd s st γ ∗
          mvcc.rdCalls rd (go.GoType.PointerType watchableStore.ty) #s) ∗ mvcc.hookP γ.st P ∗
        mvcc.watchToks γ (2 ^ 63 - 3) ∗ ghostMapAuth γ.st.cok 1 M ∗
        ([∗list] _x ∈ List.replicate (mvcc.nReaders - mvcc.nJobRd (some d) - 2) (),
          mvcc.watchReader s st γ) ∗
        mvcc.wsCloserM s st γ.st r.crev ∗
        mvcc.retiredAt γ.st (mvcc.nJobRd (some d)) ∗
        mvcc.crevPermIs γ.st Perm ∗
        mvcc.writerReg st γ.st ∗
        newWsClientT γ.st d r.crev st Z ∗
        lease.leaseOwn γl Ls (mvcc.pendItems ([[], []] ++ R) []) ∗
        mvcc.resumeBackM d r hk dq Post Y ∗ £ 1 ∗ mvcc.revLentI γ.st false }}

private theorem nta_slots_take2 (Q : IProp GF) (n : Nat) (h : 2 ≤ n) :
    ([∗list] _x ∈ List.replicate n (), Q) ⊢
      Q ∗ Q ∗ [∗list] _x ∈ List.replicate (n - 2) (), Q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 2 = m by omega, List.replicate_succ, List.replicate_succ]
  iintro H
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, H⟩
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨H2, H⟩
  iframe

theorem mvccNew.wp_proofT
    (hNew : newWatchableStore.specT (GF := GF) (hG := hG))
    (hSWL : mvcc.watchableStore.syncWatchersLoop.spec (GF := GF) (hG := hG))
    (hSVL : mvcc.watchableStore.syncVictimsLoop.spec (GF := GF) (hG := hG)) :
    mvccNew.specT (GF := GF) (hG := hG) := by
  intro _ lg b le cfg d D γb γl P rd0 γi γok γtag M Perm R r Ls hk Pre Q Post X Y dq E Z hcmT hreach
  wp_start as ⟨%Hpre, #Hzl, #Hpkg, Hsess, Hbtr, Hkcr, Hreg, Himg, Hrcpt, #Hnd, Hrg, Hwt1, Hwt2, Hsrm, Hrts, Hlrd,
    #Hlessor, Hro, Hlo, %Hpend, Hifresh, Hok0, Hcert0, Hfin, Hcrv, Hres, Hsup, Hhandoff⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto
  wp_apply (hNew _ b le cfg d D γb γl P rd0 γi γok γtag M Perm R r Ls hk Pre Q Post X Y dq E Z hcmT hreach)
    $$ [$Hsess $Hbtr $Hkcr $Hreg $Himg $Hrcpt $Hnd $Hrg $Hwt1 $Hwt2 $Hsrm $Hrts $Hlrd $Hlessor $Hro
      $Hlo $Hifresh $Hok0 $Hcert0 $Hfin $Hcrv $Hres $Hsup $Hhandoff]
    as %s ⟨%st, %γ, %Hγ, #Hws, Hro, #Hhook, Htw, Hok, Hreaders,
    ⟨%stc, #Hstc, Hstop⟩, Hsclose, Hret, #HcpIs, Hwg, #Hwreg, Hnc, Hlo, Hrb, Hlc, HrevL⟩
  · iframe #; ipureintro; exact ⟨Hpre, Hpend⟩
  (try wp_auto)
  imod sync.init_WaitGroup mvcc.wsWgWGN (mvcc.wsWgAddr s) $$ Hwg with ⟨%γwg, #HisWg, Hctr, Hwaiters⟩
  wp_apply mvcc.wp_wsWg_Add2_init s γwg $$ [$Hctr $Hwaiters] as ⟨Hctr, Hwaiters⟩
  · iframe #
  imod ownTokAuth_alloc (GF := GF) with ⟨%γd, Hauth⟩
  imod ownTokAuth_add 2 γd 0 $$ Hauth with ⟨Hauth, Hdone⟩
  icases (ownToks_add 1 1 γd).1 $$ Hdone with ⟨Hd1, Hd2⟩
  imod token_alloc (GF := GF) with ⟨%γw, Hγw⟩
  imod inv_alloc mvcc.wsWgN ⊤ (mvcc.wsWgInv st γ.st γwg γd γw) $$ [Hctr Hauth] with #Hinv
  · inext; iunfold mvcc.wsWgInv; iexists W32 2, 0 + 2, 0; iframe Hctr Hauth
    isplitr; · ipureintro; exact ⟨by decide, rfl⟩
    ileft; rw [List.replicate_zero]; iapply BigSepL.bigSepL_nil_intro; iempintro
  have hN : 2 ≤ mvcc.nReaders - mvcc.nJobRd (some d) := by
    have := mvcc.nReaders_val; have := mvcc.nJobRd_le (some d); omega
  icases nta_slots_take2 _ _ hN $$ Hreaders with ⟨Hr1, Hr2, Hreaders⟩
  (try wp_auto)
  wp_apply wp_fork $$ [Hr1 Hd1]
  · wp_apply hSWL s st γ $$ [$Hws $Hr1 Hd1]
    · iunfold mvcc.wsDone; iexists γwg, γd, γw; iframe HisWg Hinv Hd1
    itrivial
  (try wp_auto)
  wp_apply wp_fork $$ [Hr2 Hd2]
  · wp_apply hSVL s st γ $$ [$Hws $Hr2 Hd2]
    · iunfold mvcc.wsDone; iexists γwg, γd, γw; iframe HisWg Hinv Hd2
    itrivial
  (try wp_auto)
  iapply HΦ
  iexists st, γ
  iframe Hws Hro Hhook Htw Hok Hreaders Hret HcpIs Hwreg Hnc Hlo Hrb Hlc HrevL
  isplitr; · ipureintro; exact Hγ
  iapply mvcc.wsCloserM_of s st γ.st r.crev stc
  iframe Hstc Hstop Hsclose
  iunfold mvcc.wsWaiter; iexists γwg, γd, γw; iframe HisWg Hinv Hwaiters Hγw

/-- **Additive timer-handoff API spec for `mvcc.New`** (Interval 2, #92 7705340581):
takes `mvccStorageForPre` (keeping `preNewImageWit bk D` in the caller's pre-writer timer invariant)
and `newStoreHandoff` (atomically switching from `preNewImageWit bk D` to the newly allocated
pending-writer `TimerSlot` and `mvccState` at `writerReg_allocP` / `writerInv` before the `u = true`
resumed compaction `compactLockfree`), returning `mvccBackend γ callerShare`, `TimerSlot.observing`,
caller post `Z γ r_t`, and the `TimerSlot` retirement wand for `mvccBackend γ quarter`. -/
abbrev New.specT : Prop :=
  ∀ [ReceiptBoundLe GF (2 ^ 48)] (lg : Loc) (le : GoInterface) (cfg : StoreConfig) (bk : KBReal)
    (D : backend.Data) (Pk : IProp GF) (γl : GName) (rd0 : GoFunc) (σ : MvccState) (u : Bool)
    (Ls : List w64) (dq : DFrac) (f : GoFunc) (Pre Q' Post X Y : IProp GF)
    (E : CoPset) (Z : MvccName → GName → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      zapLoggerOrNil lg ∗
      mvccStorageForPre bk Pk σ.log σ.crev u D ∗
      ⌜batchLimitOk cfg.CompactionBatchLimit' ∧ MvccReachable σ ∧ σ.pending = none⌝ ∗
      lease.lessorRdOf γl ∗ isLessor le γl ∗ lease.rdOwn γl rd0 ∗
      lease.leaseOwn γl Ls ∅ ∗
      ⌜∀ it lid, (pendItems σ.log []).lookup it = some lid →
        lid ∈ Ls ∧ (it.Key'.length : Int) < 2 ^ 63 - 1⌝ ∗
      (if u then iprop(storageHook (etcdStorage bk) dq f ∗ ⌜f = func.nil ∨ dq = DFrac.discard⌝ ∗
        Pre ∗ hookRun Pk f Pre Q' (storageBL (etcdStorage bk)) ∗ (Q' ={⊤}=∗ Pk ∗ Post) ∗
        X ∗ storageReq (etcdStorage bk) Pk X Y)
       else iprop(True)) ∗
      newStoreHandoff bk D σ.log σ.crev E Z }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.mvcc.New)) (Val #lg))
      (Val #(storageVal (etcdStorage bk))))
      (Val #le)) (Val #cfg))
  {{ (ws : Loc), RET #(interface.mkOk (go.GoType.PointerType watchableStore.ty) #ws);
      ∃ (γ : MvccName) (r_t g_t : GName), ⌜mvccLeases γ = γl⌝ ∗
        isMvcc (interface.mkOk (go.GoType.PointerType watchableStore.ty) #ws) γ ∗
        mvccOpen γ ∗
        mvccBackend γ TimerSlot.callerShare (etcdStorage bk) Pk ∗
        TimerSlot.observing γ bk g_t ∗
        Z γ r_t ∗
        □ (∀ N : CoPset, ⌜↑mvccN ⊆ N⌝ -∗
            TimerSlot.live r_t -∗ TimerSlot.observing γ bk g_t ={N}=∗
            mvccBackend γ TimerSlot.quarter (etcdStorage bk) Pk) ∗
        mvccReaders γ mvccReaderN ∗ mvccRevLent γ false ∗
        (∃ rd : GoFunc, lease.rdOwn γl rd ∗ mvccDeleter rd γ) ∗
        lease.leaseOwn γl Ls (pendItems σ.log []) ∗ ⧖ (logCh σ.log) ∗
        (if u then iprop(storageHook (etcdStorage bk) dq f ∗ Post ∗ Y) else iprop(True)) }}

theorem New.wp_proofT
    [backend_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
    (hNew : mvccNew.specT (GF := GF) (hG := hG))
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
    (hTODO : traceutil.TODO.spec (GF := GF) (hG := hG))
    (hWr : mvcc.store.Write.spec (GF := GF) (hG := hG)) :
    New.specT (GF := GF) (hG := hG) := by
  intro hrbI lg le cfg bk D Pk γl rd0 σ u Ls dq f Pre Q' Post X Y E Z
  have hrb : receiptBound GF ≤ 2 ^ 48 := hrbI.receiptBound_le
  iintro %Φ ⟨#Hpkg, #Hbpkg, #Hsch, #Hzl, Hfor, %Hpre, Hlrd, #Hle, Hro, HLo, %HLs, Hif, Hhandoff⟩ HΦ
  obtain ⟨hcfg, hreach, hpend⟩ := Hpre
  imod idxFresh_alloc (GF := GF) with ⟨%γi, Hifresh⟩
  icases newStore_of_storagePre hrFE hCRT hRT hBT hFC hSz hSzU hcRL hcRU hcUR hrRL hrRU hrUR hrRLB hrRUB hLI hLO hSP hUL
      hbUR hCB hDel hID hName hSafe hLSR hUSR hUP hrb bk Pk σ.log σ.crev u D γl γi
      $$ [$Hbpkg $Hsch $Hfor]
    with ⟨%r, %R, %Hb, Hrcpt, #Hrc, #Hsess, HbkT, HcrT, Himg, HndO, Hrg, Hreg, Hw1, Hw2,
      Hsr, #Hsup, Hrts, #Hb, #Hwbs⟩
  obtain ⟨hcm, hL, hlok, hrc, hru, hlp, hrec⟩ := Hb
  rcases σ with ⟨log, crev, pend⟩
  simp only at hL hrc hpend hreach HLs ⊢
  subst hL hrc hpend
  icases resumeCtx_of_api bk r u hru Pk dq f Pre Q' Post X Y $$ [$Hb $Hif]
    with ⟨%hkH, %dqh, %PreH, %QH, %PostH, %XH, %YH, Hctx, Hback⟩
  imod ghost_map_alloc_empty (K := w64) (V := Log) (GF := GF) with ⟨%γok, Hok0⟩
  imod ghost_map_insert_persist (W64 0) ([] : Log) (GMap.lookup_empty _) $$ Hok0 with ⟨Hok0, #Hfree⟩
  iapply wp_fupd
  wp_apply +noauto (hNew lg _ le cfg bk D γl γl Pk rd0 γi γok γl _ (fun _ => iprop(True))
      R r Ls hkH PreH QH PostH XH YH dqh E Z hcm hreach)
    $$ [HbkT HcrT Himg Hrcpt HndO Hrg Hreg Hw1 Hw2 Hsr Hrts Hlrd Hro HLo Hifresh Hok0 Hctx Hhandoff]
    as %ws ⟨%st, %γw, %Hγ, #Hws, ⟨%rd, Hro, -, #Hrdc⟩, #Hhk, Htw, Hcok, Hrds, Hcl, Hret,
      #Hcp, #Hwreg, Hnc, HLo, HrB, Hlc1, HrevL⟩
  · iframe Hpkg Hzl Hle Hro Hifresh Hok0 Hsess HbkT HcrT Himg Hrcpt HndO Hrg Hreg Hw1 Hw2 Hsr Hrts
      Hlrd HLo Hctx Hhandoff
    isplitr; · ipureintro; exact ⟨hcfg, hlok⟩
    isplitr; · ipureintro; exact HLs
    isplitr; · iright; iright; iexact Hfree
    isplitr; · iright; iintro !>; itrivial
    isplitr; · iright; iintro !>; itrivial
    cases r.resumes
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    · simp only [↓reduceIte]; iexact Hsup
  obtain ⟨-, hγl, hγk, -, hγc, -, hγcm⟩ := Hγ
  icases Hback $$ HrB with Hres
  have hcm' : γw.st.cm = true := by rw [hγcm]; exact hcm
  have hjr : nJobRd (some bk) = 1 := by simp [nJobRd, hcm]
  ihave #Hws' := Hws
  iunfold isWatchableStore at Hws'
  icases Hws' with ⟨%vc, %stc0, %rv, %γv, Hws'⟩
  iNamed Hws'
  iunfold newWsClientT at Hnc
  icases Hnc with ⟨Hcr4, #Hlb, Htok, #Hloc, Hrdk, %o, %r_t, %g_t, Hcur, Hobs, HZ, #HretW⟩
  isimp only [mvcc.api.mvccNameOf] at Hobs HZ HretW
  rw [hjr]
  have hn : nReaders - 1 - 2 = (nReaders - 5) + 1 + 1 := by
    have : 5 ≤ nReaders := by rw [nReaders_val]; omega
    omega
  rw [hn, List.replicate_succ, List.replicate_succ]
  icases BigSepL.bigSepL_cons.1 $$ Hrds with ⟨Hrd1, Hrds⟩
  icases BigSepL.bigSepL_cons.1 $$ Hrds with ⟨Hrd2, Hrds⟩
  iunfold watchReader at Hrd1 Hrd2
  icases Hrd1 with ⟨Hrd1, -⟩
  icases Hrd2 with ⟨Hrd2, -⟩
  imod storeReader_retire2 st γw.st _ o 1 $$ Hlc1 Hs Hcur Hrd1 Hrd2 Hret with ⟨HRT, HRTw, Hret, Hcur⟩
  imod watchReaders_split ws st γw _ $$ Hrds with ⟨Hrds, Htks⟩
  imod rdkPool_init γw.st (watchSlots ws st γw) _ $$ [Hrdk Htks Hrds] with ⟨#Hpool, Htks⟩
  · iframe Hrdk Htks Hrds
  have hrb' : receiptBound GF ≤ 2 ^ 63 - 2 := by omega
  imod watchTokPool_alloc γw ⊤ hrb' $$ Htw with #Htp
  ihave #Hfree' : certFree (GF := GF) γw.st $$ []
  · iunfold certFree; rw [hγc]; iexact Hfree
  ihave #Hwts : □ (⧗ 1 ={⊤}=∗ storeWT (GF := GF) γw.st) $$ []
  · unfold storeWT kbWT; rw [show γw.st.kb = some bk from hγk]; iexact Hwbs
  have hcmγ : kbCmpM γw.st.kb := by rw [hγk]; exact hcm
  icases (wsCloserM_on ws st γw.st r.crev hcmγ).1 $$ Hcl with Hcl
  icases (wsCloserR_iff ws st γw.st r.crev).1 $$ Hcl with ⟨%stc, #Hstc, Hsc, Hwait, Hright⟩
  ihave #Hmv : □ isMvcc (GF := GF) (interface.mkOk (go.GoType.PointerType watchableStore.ty) #ws)
      γw.st $$ []
  · iintro !>
    iunfold isMvcc; iintro !>; iright
    iunfold isMvccWatchable
    iexists ws, st, γw
    iframe Hws Htp Hpool Hloc Hcp Hfree'
    ipureintro; exact ⟨rfl, rfl⟩
  imodintro
  iapply HΦ
  iexists γw.st, r_t, g_t
  isplitr; · ipureintro; exact hγl
  isplitr; · iexact Hmv
  isplitl [Hright Hcr4 HRT Hsc Hwait HRTw Hret]
  · iunfold mvccOpen
    iexists st, γw.st.phys, r.crev
    rw [StoreNames.withPhys_self]
    iframe Hloc Hright Hcr4 HRT
    isplitr
    · rw [show γw.st.phys.kb = some bk from hγk]
      simp only [kbWTSupplyM, kbCmpM, hcm, kbWTSupply, ↓reduceIte]; iexact Hwbs
    isplitr; · ipureintro; exact CmpRecs.crev_ge _ r hrec
    ihave Hwo : writerOwn (GF := GF) γw.st $$ [HRTw Hret]
    · iunfold writerOwn; iframe HRTw
      have hwo : 2 + nJobRd γw.st.kb = 1 + 2 := by
        rw [show γw.st.kb = some bk from hγk, hjr]
      rw [hwo]; iexact Hret
    iframe Hwo
    iunfold openRest; rw [Hwq]; simp only [↓reduceIte]
    isplitr
    · ipureintro; show kbCmpM γw.st.phys.kb; rw [show γw.st.phys.kb = some bk from hγk]; exact hcm
    iexists ws, rv, stc; iframe Hrv Hrvkv Hstc Hsc Hwait
  isplitl [Htok Hcur]
  · iunfold mvccBackend
    iframe Htok
    iexists γw.st.phys, o, bk
    rw [StoreNames.withPhys_self]
    iframe Hcur Hb
    isplitr; · ipureintro; exact ⟨hγk, hcm, rfl⟩
    isplitr; · iintro !>; iexists st; iexact Hwreg
    isplitr; · iintro !>; iexact Hhk
    isplitr; · iexact Hwts
    ipureintro; exact hlp
  iframe Hobs HZ
  isplitr
  · iintro !> %N %hN Hlive Hobs'
    imod HretW $$ %N %hN Hlive Hobs' with ⟨Htq, Hcurq⟩
    imodintro
    iunfold mvccBackend
    iframe Htq
    iexists γw.st.phys, o, bk
    rw [StoreNames.withPhys_self]
    iframe Hcurq Hb
    isplitr; · ipureintro; exact ⟨hγk, hcm, rfl⟩
    isplitr; · iintro !>; iexists st; iexact Hwreg
    isplitr; · iintro !>; iexact Hhk
    isplitr; · iexact Hwts
    ipureintro; exact hlp
  isplitl [Htks]
  · iunfold mvccReaders
    have hN : nReaders - 5 = mvccReaderN := by
      have h1 : mvccReaderN = backend.rdStockN - 7 := rfl
      have h2 : nReaders = backend.rdStockN - 2 := rfl
      omega
    rw [← hN]; iexact Htks
  isplitl [HrevL]; · iunfold mvccRevLent; iexact HrevL
  iframe HLo Hrc Hres
  iexists rd; iframe Hro
  iapply (mvccDeleter_of hTODO _ _ (watchableStore.Write.wp_api hWr ws) rd γw.st) $$ [$Hpkg $Hmv $Hrdc]

end watchable_and_api

end api
end mvcc
end EtcdGrove
end Perennial
