module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyRec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.GrantDispatchLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.GrantInstallLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.GrantEntry

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

theorem apply.uberApplier.Apply.wp_proofGrant
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hASO : txn.ApplySecObserve.spec (GF := GF) (hG := hG))
    (hWER : txn.WarnOfExpensiveRequest.spec (GF := GF) (hG := hG))
    (hWFR : txn.WarnOfFailedRequest.spec (GF := GF) (hG := hG))
    (hWL : apply.warnLend.law (GF := GF) (hG := hG))
    (E : AEnv GF) (Ch : apply.KChan GF) (p : Loc) (opts : ApplierOptions) (x : apply.ApplyKV) (r : Loc)
    (rq : IRRModel) (g : LeaseGrantModel) (skip : Bool) (F : mvcc.Log) (Pre Q Post : IProp GF) (rs : apply.RestM)
    (T U : List w64) (cl : w64) (base : GoInterface)
    (hk : dispatchKind rq = .leaseGrant) (hs : rq.leaseGrant = some g) (hok : apply.rqOk E.lm x.log rq) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      zapLoggerOk opts.Logger' ∗ structFieldRef uberApplier go!"lg" p ↦□ opts.Logger' ∗
      structFieldRef uberApplier go!"warningApplyDuration" p ↦□ opts.WarningApplyDuration' ∗
      structFieldRef uberApplier go!"applyV3base" p ↦□ base ∗ apply.grantCall E (apply.baseChain E.authOn) base ∗
      apply.irrWrapperFullIs r rq skip ∗ apply.uberOwn E Ch p x.chain ∗
      apply.mPreVRest (grantGoes x.chain rq) E x.log Pre Q Post (apply.grantClV (grantGoes x.chain rq) E g T rs Q Post) ∗
      apply.grantPermRq E rq ∗ apply.ltHalf E T ∗ apply.everOwn E U ∗ apply.grantFresh E rq U ∗
      apply.revokeOwn E rq ∗ ⌜skip = true → rq.txn.isSome = true⌝ ∗ apply.applyTok E ∗
      E.FS ∗ apply.ciSplit E Pre ∗ E.RO rs ∗ apply.cmpOwn E x.crev Ch.loan ∗
      apply.claimHalf E cl ∗ apply.lrOwn E ∗ apply.grantPayload E x.chain rq cl T }}
    (App (App (Val (p @!! go.GoType.PointerType uberApplier.ty @!! go!"Apply")) (Val #r)) (Val #true))
  {{ (ar : Loc), RET #ar; apply.claimHalf E (apply.claimNext cl rq true) ∗ apply.lrOwn E ∗ apply.applyTok E ∗ apply.bkRTOf E ∗ E.FS ∗ ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut),
      apply.uberOwn E Ch p x'.chain ∗ apply.kvOwn E x'.log ∗
      apply.cPost true Pre Post (apply.dispatchKind rq ≠ .leasePrimary ∧ apply.applyNoEff rq true x x' T rs out) ∗
      apply.ltHalf E (apply.revokeIdsA rq true out (apply.grantIdsA rq true out T)) ∗
      apply.everOwn E (apply.grantIdsA rq true out U) ∗ apply.revokeOwn E rq ∗
      (∃ t : w64, ⌜apply.grantTTLOk rq t ∧
          ∀ o skip, out = .dispatched o skip → apply.grantTTLMt E.mt rq true o t⌝ ∗ E.RO (apply.revokeRestA T rq true out
        (apply.grantRestA t rq true out (apply.restOut rq true out rs)))) ∗
      ⌜apply.grantOutOkA x.chain rq true T out⌝ ∗ apply.cmpOwn E x'.crev Ch.loan ∗
      ⌜apply.applyStepCl cl rq true x x' out ∧ (out = .rejected ∨ ∃ o, out = .dispatched o skip) ∧
        apply.applyFloorOk rq true F x.log out⌝ ∗
      apply.resTrace ar ∗ apply.grantResA E rq out ar ∗ apply.opAnsRA E rq T rs out ar ∗
      apply.applyResultIs rq true x.log ar out ∗
      apply.applyAuthRes E.authMode x.chain rq true out }} := by
  wp_start as ⟨#HlgN, #Hlg, #Hwad, #Hbf, #Hbase, #Hw, Hown, Hkv, #Hgp, HLt, HEv, #HGf, Hrv, %Hskip,
    Htt, HFS, HSp, HRO, Hco, Hcl, Hlr, Hge⟩
  ihave #Hww := apply.irrWrapperFullIs_weak _ _ _ $$ Hw
  iunfold apply.uberOwn at Hown
  icases Hown with ⟨%a, Ha, #HsW, %HcE, #Hsh⟩
  ihave #Hs := apply.applierSpecW_at _ _ _ $$ HsW
  ihave #Hs' := Hs
  iunfold apply.applierSpec at Hs'
  icases Hs' with ⟨%ai, %Hai, #Ht⟩
  subst Hai
  iunfold apply.applierTriples at Ht
  icases Ht with ⟨-, -, -, -, -, -, -, -, -, -, #HApply, -⟩
  ihave #Hcall : apply.grantCall E x.chain (GoInterface.ok ai) $$ []
  · ihave #Hsh' := Hsh
    iunfold apply.uberShape at Hsh'
    icases Hsh' with ⟨%base', %ns, %cr, %hc, #Hbf', #Has⟩
    icombine Hbf Hbf' gives %hb
    subst hb
    rw [hc]
    iapply apply.grantCall_alarm E ns cr base _ $$ [$Hpkg $Has] Hbase
  wp_auto
  iapply wp_fupd
  wp_apply HApply $$ %r %rq %skip %true
      %(methods (go.GoType.PointerType uberApplier.ty) go!"dispatch" #p)
      %(iprop(structFieldRef uberApplier go!"applyV3" p ↦ (GoInterface.ok ai) ∗
        apply.mPreVRest (grantGoes x.chain rq) E x.log Pre Q Post (apply.grantClV (grantGoes x.chain rq) E g T rs Q Post) ∗ apply.applyTok E ∗ E.FS ∗
        apply.ciSplit E Pre ∗ E.RO rs ∗ apply.cmpOwn E x.crev Ch.loan ∗
        apply.ltHalf E T ∗ apply.everOwn E U ∗ apply.revokeOwn E rq ∗ apply.claimHalf E cl ∗ apply.lrOwn E ∗
        apply.grantPayload E x.chain rq cl T))
      %(fun ar => iprop(apply.claimHalf E (apply.claimNext cl rq true) ∗ apply.lrOwn E ∗ apply.applyTok E ∗ apply.bkRTOf E ∗ E.FS ∗
        apply.cmpOwn E (apply.dispatchCrev x.chain rq true x.crev) Ch.loan ∗ ∃ (a' : GoInterface) (c' : apply.Chain) (o : apply.Outcome),
        structFieldRef uberApplier go!"applyV3" p ↦ a' ∗ apply.grantCall E c' a' ∗
        apply.kvOwn E (o.logAfter x.log) ∗
        apply.ltHalf E (apply.revokeIds rq true o (apply.grantIds rq true o T)) ∗
        apply.everOwn E (apply.grantIds rq true o U) ∗ apply.revokeOwn E rq ∗
        (∃ t : w64, ⌜apply.grantTTLOk rq t ∧ apply.grantTTLMt E.mt rq true o t⌝ ∗ E.RO (apply.revokeRest T rq true o
          (apply.grantRest t rq true o (apply.restAfter rq true rs)))) ∗
        ⌜apply.grantOutOk x.chain rq true T o⌝ ∗
        apply.cPost true Pre Post (apply.dispatchKind rq ≠ .leasePrimary ∧ apply.dispatchNoEff x.chain rq true x.log x.crev T rs o) ∗
        ⌜apply.dispatchStepCl cl x.chain rq true x.log o ∧ apply.chainAfter rq true x.chain c' ∧
          apply.kvFloorOk rq true F x.log o ∧ a' = GoInterface.ok ai ∧ c' = x.chain⌝ ∗
        (∀ _ : true = true, apply.chainClass E.authMode (apply.principalOf rq) x.chain rq o) ∗
        apply.grantRes E rq o ar ∗ apply.opAnsR E rq T rs ar ∗ apply.resTrace ar ∗ apply.dispatchResult rq true x.log skip ar o))
      [Ha Hkv Htt HFS HSp HRO Hco HLt HEv Hrv Hcl Hlr Hge] as %ar Hpost
  · iframe Hww Ha Hkv Htt HFS HSp HRO Hco HLt HEv Hrv Hcl Hlr Hge
    isplitr
    · iunfold apply.rdLend
      iintro !> ⟨Ha, Hkv, HY⟩
      iunfold apply.mPreVRest at Hkv
      icases Hkv with ⟨Hw, Hll, Hrd, Hb⟩
      iframe Hrd
      iintro Hrd
      iframe Ha HY
      iunfold apply.mPreVRest
      iframe
    imodintro
    iintro %Φ' ⟨Hres, Ha, Hkv, Htt, HFS, HSp, HRO, Hco, HLt, HEv, Hrv, Hcl, Hlr, Hge⟩ HΦ'
    iapply (apply.uberApplier.dispatch.wp_proofGrant hIs hASO hWER hWFR hWL E Ch p opts x.chain (.ok ai) r rq g skip x.log F Pre Q Post rs (apply.principalOf rq) x.crev T U cl hk hs hok) $$ [Hres Ha Hkv Htt HFS HSp HRO Hco HLt HEv Hrv Hcl Hlr Hge]
    · iframe #
      iframe Hres Ha Hkv Htt HFS HSp HRO Hco HLt HEv Hrv Hcl Hlr Hge
    inext
    iintro %ar ⟨Hcl, Hlr, Htt, Hrt, Hres, HFS, Hco, HB⟩
    iapply HΦ'
    simp only []
    iframe Hcl Hlr Htt Hrt Hres HFS Hco
    iexact HB
  icases Hpost with (⟨⟨Hcl, Hlr, Htt, Hrt, HFS, Hco, %a', %c', %o, Ha', #Hs'', Hkv, HLt, HEv, Hrv, HRO, %Hgo, HPP, %Hst, #Hcls, Hgr, Hvr, Htr, Hres⟩, #Hadm⟩ | ⟨%Hna, ⟨Ha, Hkv, Htt, HFS, -, HRO, Hco, HLt, HEv, Hrv, Hcl, Hlr, -⟩, Hrej⟩)
  · obtain ⟨-, -, -, ha, hc⟩ := id Hst
    subst ha hc
    ihave HPP := apply.cPost_mono true Pre Post _ _
      (And.imp_right (apply.applyNoEff_of_dispatchNoEff (T := T) (rs := rs) (sk := skip) (x := x) (rq := rq) (v3 := true) (o := o)))
      $$ HPP
    imodintro
    iapply HΦ
    iframe Hcl Hlr Htt Hrt HFS
    iexists ⟨o.logAfter x.log, x.chain, apply.dispatchCrev x.chain rq true x.crev⟩, (.dispatched o skip)
    simp only [apply.applyResultIs, apply.restOut, apply.applyAuthRes, apply.grantIdsA,
      apply.grantRestA, apply.grantResA, apply.grantOutOkA, apply.revokeIdsA, apply.revokeRestA,
      apply.opAnsRA]
    -- (#90 pg59) the record's TTL at the dispatched outcome (`dispatch.spec`'s `grantTTLMt`)
    ihave HRO := apply.exPure_imp
      (P := fun t => apply.grantTTLOk rq t ∧ apply.grantTTLMt E.mt rq true o t)
      (Q := fun t => apply.grantTTLOk rq t ∧
        ∀ o' sk', apply.ApplyOut.dispatched o skip = apply.ApplyOut.dispatched o' sk' → apply.grantTTLMt E.mt rq true o' t)
      (fun t h => ⟨h.1, fun o' sk' he => by cases he; exact h.2⟩) $$ HRO
    iframe Hkv HLt HEv Hrv HPP Hres Htr HRO Hcls Hadm Hco Hgr Hvr %Hgo
    isplitl [Ha']
    · iunfold apply.uberOwn; iexists _; iframe Ha' HsW Hsh
      ipureintro; exact HcE
    ipureintro
    exact ⟨apply.applyStepCl_of_dispatch Hskip Hst.1 Hst.2.1, Or.inr ⟨o, rfl⟩, Hst.2.2.1⟩
  · have hna := ((apply.rqOk_leaseGrant _ _ _ hk).1 hok).2.2.1
    rw [hna] at Hna
    contradiction

theorem apply.Apply.wp_grant
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hASO : txn.ApplySecObserve.spec (GF := GF) (hG := hG))
    (hWER : txn.WarnOfExpensiveRequest.spec (GF := GF) (hG := hG))
    (hWFR : txn.WarnOfFailedRequest.spec (GF := GF) (hG := hG))
    (hWL : apply.warnLend.law (GF := GF) (hG := hG))
    (hA : apply.Apply.spec (GF := GF) (hG := hG)) :
    apply.Apply.specGrant (GF := GF) (hG := hG) := by
  intro lg e m ua w E Ch Pre Q Post x rq g id RD K G ot F rs T U cl hk hs
  wp_start_folded as ⟨#Hfor, #Hwok, HRD, HK, #Hlg, #He, Htoks, HPre, Hkv, %Hprem, #Hgp, HLt, HEv,
    #HGf, Hrv, Htt, HFS, HSp, HRO, Hcl, Hlr, Hge⟩
  obtain ⟨Hdec, Hid, Hrq⟩ := Hprem
  ihave #Hpk : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply $$ []
  · iPkgInit
  iunfold apply.grantFor at Hfor
  icases Hfor with ⟨%p, %opts, %base, %Hua, #HlgN, #Hlg', #Hwad, #Hbf, #Hbase⟩
  iunfold apply.applyKV at Hkv
  icases Hkv with ⟨%p', %Hua', Hown, Hkv, Hco⟩
  subst Hua
  have := apply.mkOk_ptr_inj _ _ _ Hua'
  subst this
  ihave Hkp := apply.grantToks_pack E g T rs Pre Q Post x.log (grantGoes x.chain rq) $$ [$Hkv $Htoks $HPre]
  wp_apply (hA lg e m (interface.mkOk (go.GoType.PointerType uberApplier.ty) #p) w true rq id RD K G ot
      iprop(apply.uberOwn E Ch p x.chain ∗ apply.mPreVRest (grantGoes x.chain rq) E x.log Pre Q Post (apply.grantClV (grantGoes x.chain rq) E g T rs Q Post) ∗ apply.applyTok E ∗ E.FS ∗
        apply.ciSplit E Pre ∗ E.RO rs ∗ apply.cmpOwn E x.crev Ch.loan ∗
        apply.ltHalf E T ∗ apply.everOwn E U ∗ apply.revokeOwn E rq ∗ apply.claimHalf E cl ∗ apply.lrOwn E ∗
        apply.grantPayload E x.chain rq cl T)
      (fun sk ar => iprop(apply.claimHalf E (apply.claimNext cl rq true) ∗ apply.lrOwn E ∗ apply.applyTok E ∗ apply.bkRTOf E ∗ E.FS ∗ ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut),
        apply.uberOwn E Ch p x'.chain ∗ apply.kvOwn E x'.log ∗
        apply.cPost true Pre Post (apply.dispatchKind rq ≠ .leasePrimary ∧ apply.applyNoEff rq true x x' T rs out) ∗
        apply.ltHalf E (apply.revokeIdsA rq true out (apply.grantIdsA rq true out T)) ∗
        apply.everOwn E (apply.grantIdsA rq true out U) ∗ apply.revokeOwn E rq ∗
        (∃ t : w64, ⌜apply.grantTTLOk rq t ∧
            ∀ o skip, out = .dispatched o skip → apply.grantTTLMt E.mt rq true o t⌝ ∗ E.RO (apply.revokeRestA T rq true out
          (apply.grantRestA t rq true out (apply.restOut rq true out rs)))) ∗
        ⌜apply.grantOutOkA x.chain rq true T out⌝ ∗ apply.cmpOwn E x'.crev Ch.loan ∗
        ⌜apply.applyStepCl cl rq true x x' out ∧ (out = .rejected ∨ ∃ o, out = .dispatched o sk) ∧
          apply.applyFloorOk rq true F x.log out⌝ ∗
        apply.resTrace ar ∗ apply.grantResA E rq out ar ∗ apply.opAnsRA E rq T rs out ar ∗
        apply.applyResultIs rq true x.log ar out ∗
        apply.applyAuthRes E.authMode x.chain rq true out)))
      $$ [HRD HK Hown Hkp Htt HFS HSp HRO Hco HLt HEv Hrv Hcl Hlr Hge] as %ar %id' ⟨HRD, %Hid', Hout⟩
  · iframe # HRD HK Hown Hkp Htt HFS HSp HRO Hco HLt HEv Hrv Hcl Hlr Hge
    isplitr
    · ipureintro; exact ⟨Hdec, Hid⟩
    iexists ⟨go.GoType.PointerType uberApplier.ty, #p⟩
    isplitr
    · ipureintro; rfl
    iintro !> %r %sk
    wp_start_folded as ⟨#Hwr, %Hskt, Hown, Hkp, Htt, HFS, HSp, HRO, Hco, HLt, HEv, Hrv, Hcl, Hlr, Hge⟩
    wp_apply (apply.uberApplier.Apply.wp_proofGrant hIs hASO hWER hWFR hWL E Ch p opts x r rq g sk F Pre Q Post rs T U cl base hk hs Hrq)
        $$ [Hown Hkp Htt HFS HSp HRO Hco HLt HEv Hrv Hcl Hlr Hge] as %ar HQ
    · iframe # Hown Hkp Htt HFS HSp HRO Hco HLt HEv Hrv Hcl Hlr Hge
      ipureintro; exact Hskt
    iapply HΦ; iexact HQ
  subst Hid'
  icases Hout with (⟨%sk, ⟨Hcl, Hlr, Htt, Hrt, HFS, %x', %out, Hown, Hkv, HPP, HLt, HEv, Hrv, HRO, %Hgo, Hco, %Hst, Htr, Hgr, Hvr, Hres, #Hauth⟩, Hwv⟩ |
    ⟨%Hnil, HG, Hown, Hkp, Htt, HFS, HSp, HRO, Hco, HLt, HEv, Hrv, Hcl, Hlr, -⟩)
  · ihave ⟨#Hok, Hres⟩ := apply.applyResultIs_resultErrOk rq true x.log ar out $$ Hres
    iapply HΦ
    iframe Hcl Hlr HRD HFS Htt Hrt
    iframe Hok Htr
    isplitr
    · ipureintro; rfl
    iexists x', out
    iframe Hres HRO Hauth HLt HEv Hrv Hgr Hvr %Hgo HPP
    isplitl [Hown Hkv Hco]
    · iunfold apply.applyKV; iexists p; iframe Hown Hkv Hco; ipureintro; rfl
    isplitr
    · ipureintro; exact ⟨Hst.1, Hst.2.2⟩
    icases Hwv with (%Hsk | HG)
    · ileft; ipureintro
      rcases Hst.2.1 with h | ⟨o, h⟩ <;> subst h <;> simp [apply.ApplyOut.waived, Hsk]
    · iright; iexact HG
  · have hns := ((apply.rqOk_leaseGrant _ _ _ hk).1 Hrq).2.2.2.1
    exact absurd Hnil.2 (by rw [hns]; decide)

end proof
end EtcdGrove
end Perennial
