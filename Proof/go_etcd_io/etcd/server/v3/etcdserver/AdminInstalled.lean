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
  · iapply apply.uberCallC_of_base (apply.uberApplier.Apply.wp_callL hD) hApplyL hApply ua E
      (auth.authIface stl) le W _ _ (G := G)
    iframe Hpkg Hub
    isimp only [hL] at HL
    iapply HL $$ %T
  iunfold apply.uberBaseAuth at Hub
  icases Hub with ⟨%p, %opts, %hp, #Hu⟩
  iexists p, opts
  iframe Hu
  ipureintro; exact ⟨hp.1, hp.2.1⟩

end Perennial.EtcdGrove
