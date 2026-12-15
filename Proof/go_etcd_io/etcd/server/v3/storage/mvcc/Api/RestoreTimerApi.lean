/- Restore over an already split image. The server's update returns
a handoff that is consumed only at the end of index reconstruction. -/
module
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.RestoreStoragePre
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.RestoreTimerClient
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.WatchRestoreTimerDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.RestoreApi
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
import all Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.NewStoreTimerDefs

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
noncomputable section
namespace Perennial.EtcdGrove.mvcc.api
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

local notation "pkgInit" => isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc

/-- Both concrete KV receivers can restore an image pinned by the timer.
The timer is live before a resumed compaction can cause a commit. -/
abbrev KV.Restore.contractT (ty : go.GoType) (v : val) : Prop :=
  ∀ (γ : MvccName) (B : MvccStorage) (bk : KBReal) (Pk Pk' : IProp GF) (σ' : MvccState) (u : Bool) (L : List w64)
    (dq : DFrac) (f : GoFunc) (Pre Q' Post X Y : IProp GF) (Q : MvccState → IProp GF)
    (D : backend.Data) (M : CoPset) (Z : GName → IProp GF), ↑writerN ⊆ M →
  {{ pkgInit ∗ isMvcc (interface.mkOk ty v) γ ∗ mvccOpen γ ∗ mvccBackend γ 1 B Pk ∗
      mvccStorageForPre bk Pk' σ'.log σ'.crev u D ∗
      ⌜MvccReachable σ' ∧ σ'.pending = none⌝ ∗
      storageHook (etcdStorage bk) dq f ∗ ⌜f = func.nil ∨ dq = DFrac.discard⌝ ∗
      Pre ∗ hookRun Pk' f Pre Q' (storageBL (etcdStorage bk)) ∗ (Q' ={⊤}=∗ Pk' ∗ Post) ∗
      X ∗ storageReq (etcdStorage bk) Pk' X Y ∗
      lease.leaseOwn (mvccLeases γ) L ∅ ∗
      ⌜∀ it lid, (pendItems σ'.log []).lookup it = some lid →
        lid ∈ L ∧ (it.Key'.length : Int) < 2 ^ 63 - 1⌝ ∗
      AU <{ ∃∃ (σ : MvccState), mvccState γ σ ∗ ⌜σ.log <+: σ'.log ∧ σ.crev ≤ σ'.crev⌝ }>
          @ ⊤ \ ↑mvccN, ∅ <{ mvccState γ σ' ∗ ⧖ (logCh σ'.log), COMM (Q σ ∗ restoreTimerHandoff γ bk D M Z) }> }}
    (App (Val #(methods ty go!"Restore" v))
      (Val #(storageVal (etcdStorage bk))))
  {{ RET #(GoInterface.nil); mvccOpen γ ∗ (mvccBackend γ TimerSlot.callerShare (etcdStorage bk) Pk' ∗
      (∃ r g : GName, TimerSlot.observing γ bk g ∗ Z r ∗
        □ (∀ N : CoPset, ⌜↑mvccN ⊆ N⌝ -∗ TimerSlot.live r -∗ TimerSlot.observing γ bk g ={N}=∗
            mvccBackend γ TimerSlot.quarter (etcdStorage bk) Pk'))) ∗
      storageRest B ∗
      storageHook (etcdStorage bk) dq f ∗
      (if u then iprop(Post ∗ Y) else iprop(Pre ∗ X)) ∗
      lease.leaseOwn (mvccLeases γ) L (pendItems σ'.log []) ∗ ∃ σ : MvccState, Q σ }}


private theorem restoreCb_pair (γ : StoreNames) (L : Log) (c : Int)
    (P : IProp GF) (Q : MvccState → IProp GF) (T : IProp GF) :
    restoreCb γ L c iprop(P ∗ ∃ σ, Q σ ∗ T) ⊢ restoreCb γ L c iprop((P ∗ ∃ σ, Q σ) ∗ T) := by
  unfold restoreCb
  iintro H %L0 %c0 %cy Hslot
  imod H $$ %L0 %c0 %cy Hslot with ⟨Hle,Hx,Ha,Hp,Hnl,HP,%σ,HQ,HT⟩
  imodintro; iframe Hle Hx Ha Hp Hnl HP HT
  iexists σ; iexact HQ

variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [backend_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- The same takeover and backend accounting apply to both concrete
receivers. Only a plain store draws its field share from the open token. -/
theorem KV.Restore.wp_apiT
    (hPlain : mvcc.store.Restore.specT (GF := GF) (hG := hG))
    (hWatch : mvcc.watchableStore.Restore.specT (GF := GF) (hG := hG))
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
    (ty : go.GoType) (v : val) :
    KV.Restore.contractT (GF := GF) ty v := by
  intro (γ : StoreNames) B d' Pk Pk' σ' u L dq f Pre Q' Post X Y Q D M Z hM
  iintro %Φ ⟨#Hpkg, Hmv, Hopen, HB, Hfor, %Hσ', Hhook, %Hfdq, HPre, Hrun, Hupd, HX, #Hreq,
    HLo, %Hlok, HAU⟩ HΦ
  ihave %hrb := isMvcc_rb (interface.mkOk ty v) γ $$ [Hmv]
  · iexact Hmv
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  -- the open token, at the inner store's location and current names
  iunfold mvccOpen at Hopen
  icases Hopen with ⟨%st, %p, %c, #Hloc, Hright, Hcra, HRT, #Hsup, %hc, Hor, Hwo⟩
  -- the backend share: its names are the right's
  iunfold mvccBackend at HB
  icases HB with ⟨HF, %p', %o', %d, Hcur', %Hd, #Hbk, #Hrg, #Hhp, #Hwts, %Hlp⟩
  obtain ⟨hpk, hcm, rfl⟩ := Hd
  icases (compactRightR_iff st ((γ : StoreNames).withPhys p) c).1 $$ Hright with
    ⟨Hcr, Hq, %o, ⟨Hfs, #Hsc, Hstc, Htok⟩, #Hstop⟩
  icases fieldShareAt_cur st ((γ : StoreNames).withPhys p) _ o $$ Hfs with ⟨Hcur, Hfsb⟩
  ihave %Hv := curAt_agree ((γ : StoreNames).withPhys p) ((γ : StoreNames).withPhys p')
      rfl _ _ o o' $$ [Hcur Hcur']
  · isplitl [Hcur]
    · iexact Hcur
    · iexact Hcur'
  obtain ⟨-, hp⟩ := Hv
  have hp' : p = p' := hp
  subst hp'
  ihave Hfs := Hfsb $$ Hcur
  ihave Hright : compactRightR (GF := GF) st ((γ : StoreNames).withPhys p) c $$ [Hcr Hq Hfs Hstc Htok]
  · iapply (compactRightR_iff st ((γ : StoreNames).withPhys p) c).2
    iframe Hcr Hq
    iexists o
    iframe Hfs Hsc Hstc Htok Hstop
  -- the new storage
  icases restore_of_storagePre hrFE hCRT hRT hBT hFC hSz hSzU hcRL hcRU hcUR hrRL hrRU hrUR hrRLB hrRUB hLI hLO hSP hUL
      hbUR hCB hDel hID hName hSafe hLSR hUSR hUP hrb d' Pk' σ'.log σ'.crev u st (γ : StoreNames) D
      $$ [$Hbpkg $Hspkg $Hfor]
    with ⟨%r, %R, %Hb, #Hrc, #Hrc2, HbkT, HcrT, Himg, #HndO, Hrr, Hreg, Hsr, #Hwts',
      Hrts, #Hbk', #Hsup'⟩
  obtain ⟨hcm', hL, hlok, hrc, hru, hlp', hrec⟩ := Hb
  ihave ⟨%hkH, %dqh, %PreH, %QH, %PostH, %XH, %YH, Hctx, Hback⟩ :
      ∃ (hkH : Option val) (dqh : DFrac) (PreH QH PostH XH YH : IProp GF),
        resumeCtxM d' r Pk' hkH PreH QH PostH dqh XH YH ∗
        (resumeBackM d' r hkH dqh PostH YH -∗
          storageHook (etcdStorage d') dq f ∗ (if u = true then iprop(Post ∗ Y) else iprop(Pre ∗ X)))
      $$ [Hhook HPre Hrun Hupd HX]
  · cases hu : u
    · iexists none, dq, iprop(True), iprop(True), iprop(True), iprop(True), iprop(True)
      rw [resumeCtxM_no _ _ _ _ _ _ _ _ _ _ (by rw [hru, hu]),
        resumeBackM_no _ _ _ _ _ _ (by rw [hru, hu])]
      isplitr; · itrivial
      iintro -; simp only [Bool.false_eq_true, ↓reduceIte]; iframe Hhook HPre HX
    have hresume := resumeCtx_of_api (GF := GF) d' r true (by rw [hru,hu]) Pk' dq f Pre Q' Post X Y
    simp only [↓reduceIte] at hresume ⊢
    iapply hresume
    iframe Hbk' Hhook HPre Hrun Hupd HX Hreq
    ipureintro; exact Hfdq
  iunfold mvccState at HAU
  ihave Hcb := restoreCb_of_au γ p σ' Hσ'.2 Hσ'.1 c hc
    (fun σ => iprop(Q σ ∗ restoreTimerHandoff (mvccNameOf γ) d' D M Z)) $$ [Hcra HAU]
  · unfold mvccNameOf; iframe Hcra Hrc2 HAU
  ihave Hcb := restoreCb_pair _ _ _ _ Q _ $$ Hcb
  rw [← restoreTimerHandoff_withPhys γ p d' D M Z] at *
  rw [← hrc, hL]
  rw [hL] at Hlok
  have hon : kbCmpM (γ.withPhys p).kb := by
    rw [show (γ.withPhys p).kb = some d from hpk]; exact hcm
  ihave Hfinish : ▷ (∀ p'' : PhysNames, ⌜p''.bucket = γ.bucket ∧ p''.kb = some d'⌝ -∗
      openRest γ p st ∗ storeCloserM st (γ.withPhys p'') r.crev ∗
      restoreTimerClient (γ.withPhys p) d' Z p'' ∗ writerOwn (γ.withPhys p'') ∗
      hookP (γ.withPhys p'') Pk' ∗ writerReg st (γ.withPhys p'') ∗
      resumeBackM d' r hkH dqh PostH YH ∗ compactJobResM (γ.withPhys p).kb ∗
      restoreOpenStock (γ.withPhys p) (nReaders - 1 - nJobRd (γ.withPhys p).kb) ∗
      storeRT (γ.withPhys p'') ∗ lease.leaseOwn γ.leases L (pendItems ([[], []] ++ R) []) ∗
      shareTok γ.api TimerSlot.callerShare ∗ crevAuth γ.api (1 : Qp).half.half r.crev ∗
      (∃ σ, Q σ) -∗ Φ #GoInterface.nil) $$ [HΦ Hback HRT]
  · inext; iintro %p'' %hp'' ⟨Hor,Hcl,Hfrag,Hwo',#Hhp',#Hreg',HrB,Hjob,Hold,Hnew,HLo,HF,Hcra',%σ0,HQ⟩
    icases Hback $$ HrB with ⟨Hhook, Hres⟩
    have hkp'' : ((γ : StoreNames).withPhys p'').kb = some d' := hp''.2
    have hcmp'' : kbCmpM ((γ : StoreNames).withPhys p'').kb := by rw [hkp'']; exact hcm'
    have hj : nJobRd ((γ : StoreNames).withPhys p).kb = 1 := by
      show nJobRd ((γ : StoreNames).withPhys p).kb = 1
      rw [show ((γ : StoreNames).withPhys p).kb = some d from hpk]; simp [nJobRd, hcm]
    iapply HΦ
    iframe Hres Hhook
    isplitl [Hcl Hcra' Hnew Hor Hwo']
    · iunfold mvccOpen
      iexists st, p'', r.crev
      iframe Hloc
      isplitl [Hcl]
      · iapply (storeCloserM_on _ _ _ hcmp'').1; iexact Hcl
      iframe Hcra' Hnew
      isplitr
      · rw [show p''.kb = some d' from hp''.2]; iexact Hwts'
      isplitr
      · ipureintro; exact CmpRecs.crev_ge _ r hrec
      isplitl [Hor]
      · iunfold openRest at Hor
        iunfold openRest
        icases Hor with ⟨-, Hw⟩
        iframe Hw
        ipureintro; show kbCmpM p''.kb; rw [show p''.kb = some d' from hp''.2]; exact hcm'
      iexact Hwo'
    isplitl [HF Hfrag]
    · have hpack := restoreTimerClient_backend (GF := GF) γ p p'' d' Pk' Z st hp''.2 hcm' hlp'
      unfold mvccNameOf at hpack
      iapply hpack
      iframe Hfrag HF Hbk' Hreg' Hhp'
      iintro !> Hlc
      unfold storeWT kbWT
      rw [hkp'']
      iapply Hsup' $$ Hlc
    isplitl [Hold Hjob HRT]
    · iunfold storageRest
      iunfold restoreOpenStock at Hold
      rw [hj]
      unfold compactJobResM
      simp only [show kbCmpM ((γ : StoreNames).withPhys p).kb from by
        rw [show ((γ : StoreNames).withPhys p).kb = some d from hpk]; exact hcm, ↓reduceIte]
      icases Hjob with ⟨Hjrt, -⟩
      have h3 : 3 ≤ nReaders := by rw [nReaders_val]; omega
      have hn : nReaders = (nReaders - 1 - 1) + 1 + 1 := by omega
      have hrt : storeRT (GF := GF) ((γ : StoreNames).withPhys p) = kbRT (some d) := by
        unfold storeRT; rw [show ((γ : StoreNames).withPhys p).kb = some d from hpk]
      rw [hrt]
      rw [show ((γ : StoreNames).withPhys p).kb = some d from hpk] at *
      rw [hn, List.replicate_succ, List.replicate_succ]
      iapply BigSepL.bigSepL_cons.2
      isplitl [HRT]
      · unfold kbRT; icases HRT with ⟨-, H⟩; iexact H
      iapply BigSepL.bigSepL_cons.2
      isplitl [Hjrt]
      · unfold kbRT; icases Hjrt with ⟨-, H⟩; iexact H
      rw [show nReaders - 1 - 1 + 1 + 1 - 1 - 1 = nReaders - 1 - 1 by omega]
      iapply rep_storeOpen_bOpen ((γ : StoreNames).withPhys p) d hpk
      iexact Hold
    iunfold mvccLeases
    iframe HLo
    iexists σ0; iexact HQ

  iunfold isMvcc at Hmv
  icases Hmv with #Hmv
  icases Hmv with (⟨Hmv,%Hwq⟩ | Hmv)
  · iunfold isMvccPlain at Hmv
    icases Hmv with ⟨%s, %Hk, #Hs, #Hloc2, #Hperm, -, #Hfree, #HcL0, -⟩
    rw [interface_mkOk_inj] at Hk; obtain ⟨rfl,rfl⟩ := Hk
    ihave %Hss := locIs_agree γ.api st s $$ [Hloc Hloc2]
    · iframe Hloc Hloc2
    subst s
    -- the plain open token's fields' quarter and deposit
    iunfold openRest at Hor
    simp only [Hwq, Bool.false_eq_true, ↓reduceIte]
    icases Hor with ⟨%hcmo, HfsQ, Hwsd, Htk2⟩
    -- the internal `Restore`, at the store's current names (the first log as its `L`)
    iapply (hPlain st ((γ : StoreNames).withPhys p) (storageVal (etcdStorage d')) d'
        γ.bucket Pk' [[], []] R c r L iprop(crevAuth γ.api (1 : Qp).half.half r.crev ∗ ∃ σ, Q σ)
        hkH dqh PreH QH PostH XH YH D M Z hlok hon hcm' hM)
      $$ [HbkT HcrT Himg Hrr Hreg Hsr Hrts Hctx HLo HF Hcb Hright Hwo Hcur' HfsQ Hwsd] [Hfinish Htk2]
    · have hpk' : ((γ : StoreNames).withPhys p).kb = some d := hpk
      ihave #HpF : crevPermAt (GF := GF) ((γ : StoreNames).withPhys p) r.finRev $$ []
      · iapply crevPermAt_of _ (fun _ => iprop(True))
        isplitl
        · iapply (crevPermIs_cperm (γ : StoreNames) ((γ : StoreNames).withPhys p) rfl
            (fun _ => iprop(True)))
          iexact Hperm
        · iintro !>; itrivial
      ihave #HpC : crevPermAt (GF := GF) ((γ : StoreNames).withPhys p) r.crev $$ []
      · iapply crevPermAt_of _ (fun _ => iprop(True))
        isplitl
        · iapply (crevPermIs_cperm (γ : StoreNames) ((γ : StoreNames).withPhys p) rfl
            (fun _ => iprop(True)))
          iexact Hperm
        · iintro !>; itrivial
      rw [isStore_withPhys]
      iframe Hpkg Hrc HpF HpC Hs Himg HndO Hrr Hreg Hsr Hwts' Hrts Hctx Hcb Hwo
      simp only [StoreNames.withPhys_api, StoreNames.withPhys_leases, StoreNames.withPhys_watchQ,
        Hwq, Bool.false_eq_true, ↓reduceIte]
      isplitr
      · ipureintro; exact ⟨d, hpk', by rw [hcm', hcm]⟩
      isplitl [Hright]
      · unfold restoreRightM
        simp only [hpk', kbCmpM, hcm, ↓reduceIte]
        iexact Hright
      isplitl [HfsQ]
      · iunfold fieldShare at HfsQ; iunfold fieldShare
        icases HfsQ with ⟨%p0, %o0, Hf⟩
        iexists p0, o0
        simp only [StoreNames.withPhys_withPhys]
        iexact Hf
      isplitl [Hwsd]
      · iunfold wsDep at Hwsd; iunfold wsDep; simp only [StoreNames.withPhys_wsd]; iexact Hwsd
      isplitl [Hcur']
      · iunfold writerFrag; iexists o'; iexact Hcur'
      isplitr
      · rw [idxCert_withPhys]; iexact HcL0
      isplitr
      · itrivial
      isplitr
      · iunfold certOk; iright; iright; iunfold certFree at Hfree
        simp only [StoreNames.withPhys_cok]; iexact Hfree
      isplitl [HbkT]
      · iintro %q %hq; simp only [StoreNames.withPhys_withPhys]; iapply HbkT $$ %q %hq
      isplitl [HcrT]
      · iintro %q %hq; simp only [StoreNames.withPhys_withPhys]; iapply HcrT $$ %q %hq
      isplitl [HLo]
      · iunfold mvccLeases at HLo; iexact HLo
      isplitr
      · ipureintro; exact Hlok
      iexact HF
    -- the post: the open token and the backend share at the new names, the old storage's shares
    inext
    simp only [StoreNames.withPhys_withPhys, StoreNames.withPhys_api, StoreNames.withPhys_leases]
    iintro ⟨%p'', %hp'', Hcl, HfsQ, Hwsd, Hfrag, Hwo', #Hhp', #Hreg', -, -, HrB, Hjob, Hold, Hnew,
      HLo, HF, -, ⟨Hcra', %σ0, HQ⟩, -⟩
    iapply Hfinish $$ %p'' %hp'' [HfsQ Hwsd Htk2 Hcl Hfrag Hwo' HrB Hjob Hold Hnew HLo HF Hcra' HQ]
    iframe Hcl Hfrag Hwo' Hhp' Hreg' HrB Hjob Hold Hnew HLo HF Hcra'
    isplitl [HfsQ Hwsd Htk2]
    · iunfold openRest
      simp only [Hwq, Bool.false_eq_true, ↓reduceIte]
      iframe Htk2
      isplitr; · ipureintro; exact hcmo
      isplitl [HfsQ]
      · iunfold fieldShare at HfsQ; iunfold fieldShare
        icases HfsQ with ⟨%p0, %o0, Hf⟩
        iexists p0, o0; iExactEq Hf; rfl
      iunfold wsDep at Hwsd; iunfold wsDep; iExactEq Hwsd; rfl
    iexists σ0; iexact HQ
  iunfold isMvccWatchable at Hmv
  icases Hmv with ⟨%s, %s2, %γw, %Hk, #Hws, -, -, #Hloc2, #Hperm, #Hfree⟩
  obtain ⟨Hk, hγ⟩ := Hk
  rw [interface_mkOk_inj] at Hk; obtain ⟨rfl,rfl⟩ := Hk
  ihave %Hss := locIs_agree γ.api st s2 $$ [Hloc Hloc2]
  · iframe Hloc Hloc2
  subst s2
  -- the internal `Restore`, at the store's current names
  have hγw : isWatchableStore (GF := GF) s st { γw with st := (γ : StoreNames).withPhys p } =
      isWatchableStore s st γw := by rw [← hγ]; rfl
  ihave #Hws' : isWatchableStore (GF := GF) s st { γw with st := (γ : StoreNames).withPhys p } $$ []
  · rw [hγw]; iexact Hws
  iapply (hWatch s st { γw with st := (γ : StoreNames).withPhys p } (storageVal (etcdStorage d')) d'
      γ.bucket Pk' R c r L iprop(crevAuth γ.api (1 : Qp).half.half r.crev ∗ ∃ σ, Q σ)
      hkH dqh PreH QH PostH XH YH D M Z hlok hon hcm' hM)
    $$ [HbkT HcrT Himg Hrr Hreg Hsr Hrts Hctx HLo HF Hcb Hright Hwo Hcur'] [Hfinish Hor]
  · simp only []
    have hpk' : ((γ : StoreNames).withPhys p).kb = some d := hpk
    ihave #HpF : crevPermAt (GF := GF) ((γ : StoreNames).withPhys p) r.finRev $$ []
    · iapply crevPermAt_of _ (fun _ => iprop(True))
      isplitl
      · iapply (crevPermIs_cperm (γ : StoreNames) ((γ : StoreNames).withPhys p) rfl
          (fun _ => iprop(True)))
        iexact Hperm
      · iintro !>; itrivial
    ihave #HpC : crevPermAt (GF := GF) ((γ : StoreNames).withPhys p) r.crev $$ []
    · iapply crevPermAt_of _ (fun _ => iprop(True))
      isplitl
      · iapply (crevPermIs_cperm (γ : StoreNames) ((γ : StoreNames).withPhys p) rfl
          (fun _ => iprop(True)))
        iexact Hperm
      · iintro !>; itrivial
    iframe Hpkg Hrc HpF HpC Hws' Himg HndO Hrr Hreg Hsr Hwts' Hrts Hctx Hcb Hwo
    simp only [StoreNames.withPhys_api, StoreNames.withPhys_leases]
    isplitr
    · ipureintro; exact ⟨d, hpk', by rw [hcm', hcm]⟩
    isplitl [Hright]
    · unfold restoreRightM
      simp only [hpk', kbCmpM, hcm, ↓reduceIte]
      iexact Hright
    isplitl [Hcur']
    · iunfold writerFrag; iexists o'; iexact Hcur'
    isplitr
    · iunfold certOk; iright; iright; iunfold certFree at Hfree
      simp only [StoreNames.withPhys_cok]; iexact Hfree
    isplitl [HbkT]
    · iintro %q %hq; simp only [StoreNames.withPhys_withPhys]; iapply HbkT $$ %q %hq
    isplitl [HcrT]
    · iintro %q %hq; simp only [StoreNames.withPhys_withPhys]; iapply HcrT $$ %q %hq
    isplitl [HLo]
    · iunfold mvccLeases at HLo; iexact HLo
    isplitr
    · ipureintro; exact Hlok
    iexact HF
  -- the post: the open token and the backend share at the new names, the old storage's shares
  inext
  simp only [StoreNames.withPhys_withPhys, StoreNames.withPhys_api, StoreNames.withPhys_leases]
  iintro ⟨%p'', %hp'', Hcl, Hfrag, Hwo', #Hhp', #Hreg', HrB, Hjob, Hold, Hnew, HLo, HF, Hcra',
    %σ0, HQ⟩
  iapply Hfinish $$ %p'' %hp'' [Hor Hcl Hfrag Hwo' HrB Hjob Hold Hnew HLo HF Hcra' HQ]
  iframe Hor Hcl Hfrag Hwo' Hhp' Hreg' HrB Hjob Hold Hnew HLo HF Hcra'
  iexists σ0; iexact HQ

end Perennial.EtcdGrove.mvcc.api
