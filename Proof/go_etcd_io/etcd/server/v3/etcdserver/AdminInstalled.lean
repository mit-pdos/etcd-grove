module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyNormalOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AdminEntryCall

@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [go_etcd_io.raft.v3.Assumptions]

/-- Keep the backend identity so the session and hook use the same batch. -/
theorem srvAuthApplyResB_installed (s : Loc) (E : apply.AEnv GF) (γa : auth.AuthNames)
    (st : auth.AuthState) (hM : E.authMode = .on γa) :
    srvAuthApplyResB (GF := GF) s E st ⊢ ∃ (stl : Loc) (d : mvcc.KBReal) (T : auth.AuthBkNames)
      (hs : List auth.AuthState), ⌜E.BkTie = srvBkTie d⌝ ∗
      srvAuthStoreAddr s ↦□ auth.authIface stl ∗ roLendsAuthBe E.RO stl d.be ∗
      authInstallPre stl γa T d E.RD E.adminGate ∗
      auth.authOwnFu γa hs ∗ auth.tieRes stl (.on γa) hs ∗ ⌜hs.getLast? = some st⌝ ∗
      auth.authWHeld γa T ∗ auth.tpAdmin stl (.on γa) ∗
      (∀ (hs' : List auth.AuthState) (st' : auth.AuthState), auth.authOwnFu γa hs' -∗
        auth.tieRes stl (.on γa) hs' -∗ ⌜hs'.getLast? = some st'⌝ -∗ auth.authWHeld γa T -∗
        auth.tpAdmin stl (.on γa) -∗ srvAuthApplyResB s E st') := by
  iintro HR
  iunfold srvAuthApplyResB at HR
  icases HR with ⟨%stl, %d, %Pk, %HtP, #Hf, HB, #Hlens, #Hro⟩
  obtain ⟨hkb, HPk⟩ := HtP
  have hB : ∀ st', authApplyResB (GF := GF) E.authMode stl st' d Pk E.f E.RD E.adminGate =
      authApplyResB (GF := GF) (.on γa) stl st' d Pk E.f E.RD E.adminGate := by intro; rw [hM]
  irevert HB
  rw [hB]
  unfold authApplyResB
  iintro ⟨%hs, %P0, %f0, %T, %be, Ho, HX, #Hw, HT, #Hlife, Hpt, Htp, %Hl, #Hwa, #Hsteps, #Hins,
    HRD⟩
  iexists stl, d, T, hs
  iframe Hf Hro Hins Ho HX HT Htp
  isplitr
  · ipureintro; exact hkb
  isplitr
  · ipureintro; exact Hl
  iintro %hs' %st' Ho' HX' %Hl' HT' Htp'
  iunfold srvAuthApplyResB
  iexists stl, d, Pk
  isplitr
  · ipureintro; exact ⟨hkb, HPk⟩
  iframe Hf Hlens Hro
  rw [hB]
  unfold authApplyResB
  iexists hs', P0, f0, T, be
  iframe Ho' HX' Hw HT' Hlife Hpt Htp' Hwa Hsteps Hins HRD
  ipureintro; exact Hl'

/-- The check and the selected method use the same store and backend names. -/
theorem srvUberBase_call
    (hD : apply.uberApplier.dispatch.callSpec (GF := GF) (hG := hG))
    (hApplyL : apply.authApplierV3.Apply.specL (GF := GF) (hG := hG))
    (hApply : apply.applierV3backend.Apply.spec (GF := GF) (hG := hG))
    (s : Loc) (ua : GoInterface) (E : apply.AEnv GF) (Ch : apply.KChan GF)
    (γa : auth.AuthNames) (stl : Loc)
    (T : auth.AuthBkNames) (hM : E.authMode = .on γa) (W : IProp GF) (G : Prop) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      srvUberBase s ua E Ch ∗ srvAuthStoreAddr s ↦□ auth.authIface stl ⊢
      apply.uberCallC ua E Ch W
        (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes stl (.on γa) h))
        (auth.latestResC stl (.on γa) T) G ∗
      ∃ (p : Loc) (opts : ApplierOptions),
        ⌜ua = interface.mkOk (go.GoType.PointerType uberApplier.ty) #p ∧ opts.AuthStore' = auth.authIface stl⌝ ∗
        apply.uberIs E Ch p opts := by
  iintro ⟨#Hpkg, #Hb, #Hf⟩
  iunfold srvUberBase at Hb
  icases Hb with ⟨%au, %le, #Hauf, #Hlef, #Hub, -, %stl', %Hau, -, #HL, -⟩
  subst Hau
  icombine Hf Hauf gives %Hst
  have Hst' := apply.mkOk_ptr_inj _ _ _ Hst
  subst Hst'
  have hL : authStoreLatestM (GF := GF) E.authMode (auth.authIface stl) E.RD stl =
      iprop(□ ∀ γc : auth.AuthBkNames, apply.isAuthStoreL (auth.authIface stl) E.RD E.authMode
        (auth.latestResC stl (.on γa) γc)) := by
    rw [hM]; rfl
  isplitr
  · iapply apply.uberCallC_of_base (apply.uberApplier.Apply.wp_proofCallL hD) hApplyL hApply ua E
      (auth.authIface stl) le W _ _ (G := G)
    iframe Hpkg Hub
    isimp only [hL] at HL
    iapply HL $$ %T
  iunfold apply.uberBaseAuth at Hub
  icases Hub with ⟨%p, %opts, %hp, #Hu⟩
  iexists p, opts
  iframe Hu
  ipureintro; exact ⟨hp.1, hp.2.1⟩

/-- The permission check, writer and returned KV state share the same
lessor window. The remaining resources do not depend on that window. -/
theorem adminEntryCall_win (h : adminEntryCall.spec (GF := GF) (hG := hG)) :
  ∀ (AG : Prop) (lg e : Loc) (m : EntryModel) (ua w : GoInterface) (v3 : Bool) (E : apply.AEnv GF) (wn : Option lease.LWin) (Ch : apply.KChan GF)
    (Pre Post : IProp GF) (x : apply.ApplyKV) (rq : apply.IRRModel) (id : w64) (RD : IProp GF)
    (K G : Option GName → w64 → IProp GF) (ot : Option GName) (γa : auth.AuthNames)
    (stl bel : Loc) (T : auth.AuthBkNames) (Pk Wb : IProp GF) (st : auth.AuthState) (rs : apply.RestM)
    (hs : List auth.AuthState),
    E.authMode = .on γa → apply.noSideEffect rq = false →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        Perennial.EtcdGrove.apply.uberCallC ua { E with win := wn } Ch (adminWC stl bel γa Pk E.f T Wb)
          (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes stl (.on γa) h))
          (auth.latestResC stl (.on γa) T) AG ∗
        waitOk w RD K G ∗ RD ∗ K ot id ∗ zapLoggerOk lg ∗ entryAt e m ∗
        (∃ p : Loc, ⌜ua = interface.mkOk
            (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier.ty) #p⌝ ∗
          apply.uberOwn { E with win := wn } Ch p x.chain ∗
          apply.adminReady { E with win := wn } p rq v3 x.log Pre Post (adminWC stl bel γa Pk E.f T Wb) γa hs
            (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes stl (.on γa) h)) AG ∗
          apply.cmpOwn { E with win := wn } x.crev Ch.loan) ∗ apply.applyTok E ∗
        ⌜apply.irrDecode m.data = some rq ∧ apply.irrId rq = some id ∧ apply.adminKindOk rq ∧
          apply.dispatchOk E.authOn rq ∧ receiptBound GF ≤ 2 ^ 48 ∧
          (apply.needAdminPermission rq = true → AG)⌝ ∗
        ⌜x.chain = apply.baseChain E.authOn⌝ ∗
        (auth.authOwnFu γa hs ∗ auth.tieRes stl (.on γa) hs ∗ ⌜hs.getLast? = some st⌝) ∗
        auth.authWHeld γa T ∗ auth.tpAdmin stl (.on γa) ∗
        roLendsAuthBe E.RO stl bel ∗ E.RO rs ∗ ⧗ 1 ∗ apply.adminWTs E ∗
        (if v3 then apply.adminExtraG E γa rq hs Pre else iprop(True)) }}
      (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.Apply))
        (Val #lg)) (Val #e)) (Val #ua)) (Val #w)) (Val #v3))
    {{ (ar : Loc) (id' : w64), RET (PairV #ar #id'); RD ∗ apply.applyTok E ∗ apply.bkRTOf E ∗
        apply.resultErrOk ar ∗ apply.resTrace ar ∗ ⌜id' = id⌝ ∗
        ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut), apply.applyKV { E with win := wn } Ch ua x' ∗
          ⌜apply.applyStep rq v3 x x' out ∧ x'.log = x.log ∧ x'.chain = x.chain⌝ ∗
          apply.applyResultIs rq v3 x.log ar out ∗ (⌜out.waived = false⌝ ∨ G ot id) ∗
          apply.adminRejErr ar out ∗
          (if v3 then iprop(⌜ar = null⌝ ∨ ∃ err : GoInterface,
              structFieldRef go_etcd_io.etcd.server.v3.etcdserver.apply.Result go!"Err" ar ↦□ err ∗
              notNoSpaceErr err)
           else iprop(True)) ∗
          E.RO rs ∗ auth.authWHeld γa T ∗ auth.tpAdmin stl (.on γa) ∗
          ∃ (hs' : List auth.AuthState) (st' : auth.AuthState),
            auth.authOwnFu γa hs' ∗ auth.tieRes stl (.on γa) hs' ∗
            ⌜hs'.getLast? = some st' ∧ (if v3 then adminStateR rq st st' else st' = st)⌝ ∗
            apply.cPost v3 Pre Post (st' = st) ∗
            (if v3 then adminTieAr ar rq st st' out else iprop(True)) ∗
          (if v3 then adminAuthnAr γa ar rq out else iprop(True)) }} :=
  fun AG lg e m ua w v3 E wn Ch Pre Post x rq id RD K G ot γa stl bel T Pk Wb st rs hs hM hn =>
    h AG lg e m ua w v3 { E with win := wn } Ch Pre Post x rq id RD K G ot γa stl bel T Pk Wb st rs hs hM hn

end Perennial.EtcdGrove
