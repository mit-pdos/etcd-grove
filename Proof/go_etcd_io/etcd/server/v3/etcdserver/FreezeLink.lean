/- I-L. The active writer's certificate during a stored-index window. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CindexBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.HooksBackend

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.etcd.server.v3.storage backend
section hook
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
variable [cindex_sem : go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]
/- (T10 session 10) Generic over the apply protocol's image row `Rw` (`consInv γA Rw`). -/
variable {Rw : TRow GF}

/-- I-L. The frozen physical writer certifies the saved data at the same index and keeps
that certificate when OnPreCommitUnsafe appends its optional confState put. -/
def srvFreezeCert (γ : ApplyNames) (P : BParams) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) : IProp GF :=
  iprop(□ (∀ (qo : Option Qp) (s : ApplyState) (S : Data) (mm : MetaCI),
    ⌜metaIs S mm ∧ mm.1 = ciEff γ s.k⌝ -∗ freezeYOpt γ qo s -∗ Pr (rbData P S) ={⊤}=∗
      freezeYOpt γ qo s ∗ Pr (rbData P S) ∗ □ Hk S) ∗
    □ (∀ (st1 st' : BSess), ⌜hookLastStep st1 st'⌝ -∗ □ Hk st1.S -∗ □ Hk st'.S))

instance srvFreezeCert_persistent (γ : ApplyNames) (P : BParams) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) : Persistent (srvFreezeCert γ P Pr Hk) := by
  unfold srvFreezeCert; infer_instance

/-- I-L. (ledger "Amendment D1 held family, layer 2"; codex-1 #92 7714455571) **The held-lock conversion** during a
stored-index window: the lock `Pk` becomes the held lock `Pkh`, keeping the window. The identity at `Pkh = Pk`
(`srvHeldConv_refl`); at the selected writer it is proved at the writer's actual link (codex-1's). -/
def srvHeldConv (γ : ApplyNames) (Pk Pkh : IProp GF) : IProp GF :=
  iprop(□ (∀ (qo : Option Qp) (s : ApplyState), freezeYOpt γ qo s ∗ Pk ={⊤}=∗ freezeYOpt γ qo s ∗ Pkh))

instance srvHeldConv_persistent (γ : ApplyNames) (Pk Pkh : IProp GF) : Persistent (srvHeldConv γ Pk Pkh) := by
  unfold srvHeldConv; infer_instance

theorem srvHeldConv_refl (γ : ApplyNames) (Pk : IProp GF) : ⊢ srvHeldConv γ Pk Pk := by
  iunfold srvHeldConv
  iintro !> %qo %s ⟨HY, HP⟩
  imodintro
  iframe HY HP

/-- I-L. Retain the hook's actual certificate predicate, abstracted with the operations
required to serve a stored-index window. -/
def srvHookLock (γ : ApplyNames) (γB : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    -- (ledger "Amendment D1 held family") the backend's held-lock predicate (default the lock's), with (layer 2) the
    -- window's conversion from the lock to it (`srvHeldConv`)
    (Pkh : IProp GF := Pk) : IProp GF :=
  iprop(∃ Hk : Data → IProp GF, isBackendS γB P W Pk Pkh iprop(True) b Pr Hk ∗ srvFreezeCert γ P Pr Hk ∗
    srvHeldConv γ Pk Pkh)

instance srvHookLock_persistent (γ : ApplyNames) (γB : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF) (Pkh : IProp GF) : Persistent (srvHookLock γ γB P W Pk b Pr Pkh) := by
  unfold srvHookLock; infer_instance

/-- I-L. The trivial hook certificate (`Hk := True`) at any `Pr`. -/
theorem srvFreezeCert_triv (γ : ApplyNames) (P : BParams) (Pr : GMap GoString BktData → IProp GF) :
    ⊢ srvFreezeCert γ P Pr (fun _ => iprop(True)) := by
  iunfold srvFreezeCert
  isplitr
  · iintro !> %qo %s %S %m %_ HY HP
    imodintro
    iframe HY HP
    imodintro; itrivial
  iintro !> %st1 %st' %_ #H
  iexact H

/-- I-L. The hook lock at any installed `Pr` whose hook certificate is trivial (`Hk := True`; D67 lead 18, G1,
codex-1 #92 7680836469: generic over `Pr`, the default `True` the old statement). -/
theorem srvHookLock_plain (γ : ApplyNames) (γB : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isBackendS γB P W Pk Pk iprop(True) b Pr ⊢ srvHookLock γ γB P W Pk b Pr := by
  iintro #Hb
  iunfold srvHookLock
  iexists (fun _ => iprop(True))
  iframe Hb
  isplitr
  · iunfold srvFreezeCert
    isplitr
    · iintro !> %qo %s %S %m %_ HY HP
      imodintro
      iframe HY HP
      imodintro; itrivial
    iintro !> %st1 %st' %_ #H
    iexact H
  iapply srvHeldConv_refl

/-- I-L. The hook lock at the installed `Pr` and the hook's actual certificate `Hk` (D67 lead 18, G1, codex-1 #92
7680836469). -/
theorem srvHookLock_cert (γ : ApplyNames) (γB : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    isBackendS γB P W Pk Pk iprop(True) b Pr Hk ∗ srvFreezeCert γ P Pr Hk ⊢ srvHookLock γ γB P W Pk b Pr := by
  iintro ⟨#Hb, #Hc⟩
  iunfold srvHookLock
  iexists Hk
  iframe Hb Hc
  iapply srvHeldConv_refl

/-- I-L. (ledger "Amendment D1 held family, layer 2") The hook lock at a held lock `Pkh`, with the window's
conversion to it. -/
theorem srvHookLock_certH (γ : ApplyNames) (γB : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (Pkh : IProp GF) :
    isBackendS γB P W Pk Pkh iprop(True) b Pr Hk ∗ srvFreezeCert γ P Pr Hk ∗ srvHeldConv γ Pk Pkh ⊢
      srvHookLock γ γB P W Pk b Pr Pkh := by
  iintro ⟨#Hb, #Hc, #Hv⟩
  iunfold srvHookLock
  iexists Hk
  iframe Hb Hc Hv

theorem srvHookLock_backend (γ : ApplyNames) (γB : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) (Pkh : IProp GF := Pk) :
    srvHookLock γ γB P W Pk b Pr Pkh ⊢ isBackend γB P W Pk b Pr := by
  iintro #Hb
  iunfold srvHookLock at Hb
  icases Hb with ⟨%Hk, #Hb, -⟩
  iapply isBackendS_isBackend γB P W Pk Pkh iprop(True) b Pr $$ Hb

/-- I-L. During the stored-index window at arbitrary fraction `q` of `γ.cur`, the frozen link
certifies the same raw map at the exact frozen index. It remains frozen after this read. -/
theorem freeze_certQ (γ : ApplyNames) (q : Qp) (s : ApplyState) (Lk : TLink GF)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF)
    (v : GMap GoString BktData) :
    inv applyN (consInv γ Rw Lk) ∗ lkCertW γ Lk Pr Hc ∗ freezeYQ γ q s ∗ Pr v ⊢
      |={⊤}=> freezeYQ γ q s ∗ Pr v ∗ □ Hc v (ciEff γ s.k) := by
  iintro ⟨#Hinv, #HW, HY, HP⟩
  iunfold lkCertW at HW
  ihave HW := HW $$ %v HP
  iunfold commitLkW at HW
  iunfold freezeYQ at HY
  icases HY with ⟨Hsq, Hmq, Htok, Hcu⟩
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  icases consInv_openQ (Lk := Lk) γ q $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  · iunfold consInvAt at Hi
    icases Hi with ⟨-, -, -, -, -, -, -, -, Hfzt, -, -⟩
    iexfalso
    iapply token_exclusive $$ Htok Hfzt
  iunfold consFrozen at Hfz
  icases Hfz with ⟨Hk, Hs, Hsq0, Hm, Hw, %Hf, Hhc, %Hwm⟩
  obtain ⟨hmi, hw1, hw0, hps, Hok⟩ := Hf
  icombine Hsq Hsq0 gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  subst hmi
  imod HW $$ %s %(ciEff γ s.k) %hps %Hok %hw1 HL with ⟨HL, HP, #Hc⟩
  imod Hclose $$ [HL Hci Hr Hk Hs Hsq0 Hm Hw Hhc] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s s (ciEff γ s.k) w (Int.le_refl _) s.eff s.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir HL
    iright
    iunfold consFrozen
    iframe Hk Hm Hw Hhc
    isplitl [Hs]
    · iexact Hs
    isplitl [Hsq0]
    · iexact Hsq0
    ipureintro; exact ⟨⟨rfl, hw1, hw0, hps, Hok⟩, Hwm⟩
  imodintro
  iframe HP Hc
  iunfold freezeYQ
  iframe

theorem freeze_certOpt (γ : ApplyNames) (qo : Option Qp) (s : ApplyState) (Lk : TLink GF)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF)
    (v : GMap GoString BktData) :
    inv applyN (consInv γ Rw Lk) ∗ lkCertW γ Lk Pr Hc ∗ freezeYOpt γ qo s ∗ Pr v ⊢
      |={⊤}=> freezeYOpt γ qo s ∗ Pr v ∗ □ Hc v (ciEff γ s.k) := by
  rw [freezeYOpt_eq_Q]
  exact freeze_certQ (Rw := Rw) γ (qo.getD (1 : Qp).half) s Lk Pr Hc v

/-- I-L. During the stored-index window, the frozen link certifies the same raw map at
the exact frozen index. It remains frozen after this read. -/
theorem freeze_cert (γ : ApplyNames) (s : ApplyState) (Lk : TLink GF)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF)
    (v : GMap GoString BktData) :
    inv applyN (consInv γ Rw Lk) ∗ lkCertW γ Lk Pr Hc ∗ freezeY γ s ∗ Pr v ⊢
      |={⊤}=> freezeY γ s ∗ Pr v ∗ □ Hc v (ciEff γ s.k) :=
  freeze_certOpt (Rw := Rw) γ none s Lk Pr Hc v

/-- I-L. Capture the running link and the save certificate at the moment the backend
is installed. The caller retains just the hook's operation, independent of the link's name. -/
theorem srvFreezeCert_of (γ : ApplyNames) (Lk : TLink GF) (P : BParams)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF)
    (Hk : Data → IProp GF) :
    inv applyN (consInv γ Rw Lk) ∗ lkCertW γ Lk Pr Hc ∗
      □ (∀ (S : Data) (mm : MetaCI), ⌜metaIs S mm⌝ -∗ □ Hc (rbData P S) mm.1 -∗ □ Hk S) ∗
      □ (∀ (st1 st' : BSess), ⌜hookLastStep st1 st'⌝ -∗ □ Hk st1.S -∗ □ Hk st'.S) ⊢
      srvFreezeCert γ P Pr Hk := by
  iintro ⟨#Hinv, #Hlc, #Hhs, #Hlast⟩
  iunfold srvFreezeCert
  iframe Hlast
  iintro !> %qo %s %S %mm %hm HY HP
  imod freeze_certOpt γ qo s Lk Pr Hc (rbData P S) $$ [$Hinv $Hlc $HY $HP] with ⟨HY, HP, #HC⟩
  imodintro
  iframe HY HP
  iapply Hhs $$ %S %mm %hm.1 [HC]
  rw [hm.2]; iexact HC

variable (cl : Cluster)

/-- I-L. The actual save on the commit request keeps the locked raw map and certifies it
before the caller releases the batch lock. -/
theorem ci_saveFreezeReq (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (hH : storage.hooksParams P) (s : ApplyState) (hps : s.pending = false) (Lk : TLink GF := TLink.triv)
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hs : Data → IProp GF)
    (qo : Option Qp := none)
    -- (I-L; option (b), applyAll's callees, 2026-12-14) the index's pair predicate and its projection to `srvCIP`
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP cl)
    (hCP : ∀ greg gdn k tm rt, CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt := by
      intros; iintro H; iexact H) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      srvFreezeCert γA P Pr Hs ⊢
      storage.saveReq γ P (batchLockInv γA (metaTMR cl γA.ph γ P (iprop(True)) Q)) b t
        ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩ (applyThreadOpt γA qo s) (freezeYOpt γA qo s) Pr Hs := by
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hcap⟩
  unfold storage.saveReq
  iintro !> %st %stop %m %u %Φ !> ⟨Hl, Hbl, Hst, HPr, %Hpre, Hpay⟩ HΦ
  iapply wp_fupd
  iapply (ci_hook_freeze_run (Lk := Lk) (Q := Q) (hQ := hQ) (Rw := Rw) cl hSave hPut hUR hID hName hSafe γA ci γ P W Pk b t hP st s hps (Pb := Pr) (qo := qo) (CIP := CIP) (hCP := hCP))
    $$ [] [Hl Hbl Hst]
  · iframe #
  · iframe Hl Hbl Hst; ipureintro; exact Hpre
  iintro !> ⟨%st', %ui, %ut, %ur, Hl, Hbl, HY, %Hr⟩
  have hrb : rbData P st'.S = rbData P st.S := Hr.1.2.2.2.1
  ihave HPr : Pr (rbData P st'.S) $$ [HPr]
  · rw [hrb]; iexact HPr
  iunfold batchLockInv at Hbl
  icases Hbl with ⟨%mm, Hmt, HTM, Htok, Hreg, Hterm⟩
  ihave HY : freezeYQ γA (qo.getD (1 : Qp).half) s $$ [HY]
  · rw [← freezeYOpt_eq_Q]; iexact HY
  iunfold freezeYQ at HY
  icases HY with ⟨Hst, Hmt4, Hfzt, Hcur⟩
  icombine Hmt Hmt4 gives %Heq
  obtain ⟨_, hmm⟩ := Heq
  icases metaTMR_agree (Q := Q) cl γA.ph γ hP b st' mm $$ [$Hl $HTM] with ⟨Hl, Hk, %Hm, Hck, #Hr, HIr⟩
  iunfold srvFreezeCert at Hcap
  icases Hcap with ⟨#Hcap, -⟩
  imod Hcap $$ %qo %s %st'.S %mm %(And.intro Hm hmm) [Hst Hmt4 Hfzt Hcur] HPr with ⟨HY, HPr, #HHs⟩
  · rw [freezeYOpt_eq_Q]; iunfold freezeYQ; iframe
  imodintro
  iapply HΦ
  iexists st'
  iframe Hl HPr HHs Hpay
  isplitl [Hmt Hk Hck HIr Htok Hreg Hterm]
  · iunfold batchLockInv
    iexists mm
    iframe Hmt Htok Hreg Hterm
    rw [metaTMR_unfold]
    iframe HIr
    iexists st'.S
    unfold metaCk
    iframe Hk Hck Hr
    ipureintro; exact Hm
  iframe HY
  ipureintro; exact hookSaveStep_of_run hH Hr

end hook
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage backend storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
/-- I-L. Lift the certified save through the optional confState write. -/
theorem hooksReq_backendHooksR
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t bh : Loc) (ix : GoInterfaceOk) (lg : Loc)
    (hH : hooksParams P) (X Y : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (Hs Hk : Data → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackendHooks bh ix lg ∗ isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗
      saveReq γ P Pk b t ix X Y Pr Hs ∗
      □ (∀ (st1 st' : BSess), ⌜hookLastStep st1 st'⌝ -∗ □ Hs st1.S -∗ □ Hk st'.S) ⊢
      -- (D11 (b) layer 2) the hooks hand the lock's resource back whole: held `Pk`, give-back `True`
      hooksReq γ P Pk Pk iprop(True) b t (hooksIface bh) X Y Pr Hk := by
  iintro ⟨#Hspkg, #Hbpkg, #Hsch, #Hh, #Hb, #Ht, #Hsv, #Hlast⟩
  unfold hooksReq
  iexists ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty, #bh⟩
  isplitr
  · ipureintro; exact ⟨rfl, Or.inl (by unfold go_etcd_io.etcd.server.v3.storage.BackendHooks.ty; rfl)⟩
  iintro !> %st %stop %m %u %Φ !> ⟨Hl, HPk, HX, HPr, %Hpre, Hpay⟩ HΦ
  iapply (hOn γ P W Pk Pr Pr Hs b t bh ix lg st X Y stop m u hH) $$ [Hl HPk HX HPr Hpay]
  · iframe Hspkg Hbpkg Hsch Hh Hsv Hb Ht Hl HPk HX HPr Hpay
    ipureintro; exact Hpre
  iintro !> ⟨%st', Hl, HPk, HY, HPr, ⟨%st1, #HHs, %Hst1⟩, Hpay, %Hst⟩
  ihave #HHk := Hlast $$ %st1 %st' %Hst1 HHs
  iapply HΦ
  iexists st'
  iframe Hl HPk HY HPr HHk Hpay
  ipureintro; exact Hst

end proof

end EtcdGrove
end Perennial
