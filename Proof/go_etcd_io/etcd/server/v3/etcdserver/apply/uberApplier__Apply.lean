/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier__Apply
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier__dispatch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas

@[expose] public section

set_option linter.unusedSectionVars false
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

theorem apply.uberApplier.Apply.wp_proof
    (hD : apply.uberApplier.dispatch.spec (GF := GF) (hG := hG)) :
    apply.uberApplier.Apply.spec (GF := GF) (hG := hG) := by
  intro E Ch p opts x r rq skip v3 cc F Pre Q Post rs T U cl
  wp_start as ⟨#Hu, #Hw, Hown, Hkv, #Hcp, %Hok, %Hwin, #Hcpr, #Hgp, HLt, HEv, #HGf, Hrv, %Hskip, #HF, Htt,
    HFS, HSp, %Hrr, %Hcc, HRO, Hco, Hcl, Hlr, Hlw, Hle, Hge⟩
  -- the chain's `Apply` takes the applier's view of the request (`irrWrapperIs`); `dispatch` the full one (`Hw`)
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
  wp_auto
  iapply wp_fupd
  wp_apply HApply $$ %r %rq %skip %v3
      %(methods (go.GoType.PointerType uberApplier.ty) go!"dispatch" #p)
      %(iprop(structFieldRef uberApplier go!"applyV3" p ↦ (GoInterface.ok ai) ∗
        apply.kvOwnPreO cc v3 E Ch x.chain rq x.log T (fun _ => True) rs Pre Q Post cl apply.bkRd ∗ apply.applyTok E ∗ E.FS ∗
        (if v3 then apply.ciSplit E Pre else iprop(True)) ∗ E.RO rs ∗ apply.cmpOwn E x.crev Ch.loan ∗
        apply.ltHalf E T ∗ apply.everOwn E U ∗ apply.revokeOwn E rq ∗ apply.claimHalf E cl ∗ apply.lrOwn E ∗
        apply.lpWT E rq cl v3 ∗ apply.lpEv E rq cl T v3 Post ∗ apply.grantEv E x.chain rq cl T v3))
      %(fun ar => iprop(apply.claimHalf E (apply.claimNext cl rq v3) ∗ apply.lrOwn E ∗ apply.applyTok E ∗ apply.bkRTOf E ∗ E.FS ∗
        apply.cmpOwn E (apply.dispatchCrev x.chain rq v3 x.crev) Ch.loan ∗ ∃ (a' : GoInterface) (c' : apply.Chain) (o : apply.Outcome),
        structFieldRef uberApplier go!"applyV3" p ↦ a' ∗ apply.applierSpec E Ch c' a' ∗
        (⌜a' = GoInterface.ok ai ∧ c' = x.chain⌝ ∨ (apply.applierSpecW E Ch c' a' ∗ apply.uberShape E p c' a')) ∗
        apply.kvOwn E (o.logAfter x.log) ∗
        apply.ltHalf E (apply.revokeIds rq v3 o (apply.grantIds rq v3 o T)) ∗
        apply.everOwn E (apply.grantIds rq v3 o U) ∗ apply.revokeOwn E rq ∗
        (∃ t : w64, ⌜apply.grantTTLOk rq t ∧ apply.grantTTLMt E.mt rq v3 o t⌝ ∗ E.RO (apply.revokeRest T rq v3 o
          (apply.grantRest t rq v3 o (apply.restAfter rq v3 rs)))) ∗
        ⌜apply.grantOutOk x.chain rq v3 T o⌝ ∗
        apply.cPost v3 Pre Post (apply.dispatchKind rq ≠ .leasePrimary ∧ apply.dispatchNoEff x.chain rq v3 x.log x.crev T rs o) ∗
        ⌜apply.dispatchStepCl cl x.chain rq v3 x.log o ∧ apply.chainAfterAt rq v3 rs x.chain c' ∧
          apply.kvFloorOk rq v3 F x.log o⌝ ∗
        (∀ _ : v3 = true, apply.chainClass E.authMode (apply.principalOf rq) x.chain rq o) ∗
        apply.grantRes E rq o ar ∗ apply.opAnsR E rq T rs ar ∗ apply.resTrace ar ∗ apply.dispatchResult rq v3 x.log skip ar o))
      [Ha Hkv Htt HFS HSp HRO Hco HLt HEv Hrv Hcl Hlr Hlw Hle Hge] as %ar Hpost
  · iframe Hww Ha Hkv Htt HFS HSp HRO Hco HLt HEv Hrv Hcl Hlr Hlw Hle Hge
    isplitr
    · iapply apply.rdLend_kvOwnPreO
    imodintro
    iintro %Φ' ⟨Hres, Ha, Hkv, Htt, HFS, HSp, HRO, Hco, HLt, HEv, Hrv, Hcl, Hlr, Hlw, Hle, Hge⟩ HΦ'
    iapply (hD E Ch p opts x.chain (.ok ai) r rq skip v3 cc x.log F Pre Q Post rs (apply.principalOf rq) x.crev T U cl) $$ [Hres Ha Hkv Htt HFS HSp HRO Hco HLt HEv Hrv Hcl Hlr Hlw Hle Hge]
    · iframe #
      iframe Hres Ha Hkv Htt HFS HSp HRO Hco HLt HEv Hrv Hcl Hlr Hlw Hle Hge
      ipureintro; exact ⟨Hok, Hwin, HcE, Hrr, Hcc⟩
    inext
    iintro %ar ⟨Hcl, Hlr, Htt, Hrt, Hres, HFS, Hco, HB⟩
    iapply HΦ'
    simp only []
    iframe Hcl Hlr Htt Hrt Hres HFS Hco
    iexact HB
  icases Hpost with (⟨⟨Hcl, Hlr, Htt, Hrt, HFS, Hco, %a', %c', %o, Ha', #Hs'', #Hdj, Hkv, HLt, HEv, Hrv, HRO, %Hgo, HPP, %Hst, #Hcls, Hgr, Hvr, Htr, Hres⟩, #Hadm⟩ | ⟨%Hna, ⟨Ha, Hkv, Htt, HFS, -, HRO, Hco, HLt, HEv, Hrv, Hcl, Hlr, -⟩, Hrej⟩)
  · ihave Hown : iprop(apply.uberOwn E Ch p c') $$ [Ha']
    · iunfold apply.uberOwn
      icases Hdj with (%Heq | ⟨#HW, #Hsh'⟩)
      · obtain ⟨ha, hc⟩ := Heq
        subst ha hc
        iexists _; iframe Ha' HsW Hsh
        ipureintro; exact HcE
      · iexists a'; iframe Ha' HW Hsh'
        iunfold apply.uberShape at Hsh'
        icases Hsh' with ⟨%b, %ns, %cr, %Hc', -⟩
        ipureintro; rw [Hc']; simp
    ihave HPP := apply.cPost_mono v3 Pre Post _ _
      (And.imp_right (apply.applyNoEff_of_dispatchNoEff (T := T) (rs := rs) (sk := skip) (x := x) (rq := rq) (v3 := v3) (o := o) (c' := c')))
      $$ HPP
    imodintro
    iapply HΦ
    iframe Hcl Hlr Htt Hrt HFS
    iexists ⟨o.logAfter x.log, c', apply.dispatchCrev x.chain rq v3 x.crev⟩, (.dispatched o skip)
    simp only [apply.applyResultIs, apply.restOut, apply.applyAuthRes, apply.grantIdsA,
      apply.grantRestA, apply.grantResA, apply.grantOutOkA, apply.revokeIdsA, apply.revokeRestA,
      apply.opAnsRA]
    -- (#90 pg59) the record's TTL at the dispatched outcome (`dispatch.spec`'s `grantTTLMt`)
    ihave HRO := apply.exPure_imp
      (P := fun t => apply.grantTTLOk rq t ∧ apply.grantTTLMt E.mt rq v3 o t)
      (Q := fun t => apply.grantTTLOk rq t ∧
        ∀ o' sk', apply.ApplyOut.dispatched o skip = apply.ApplyOut.dispatched o' sk' → apply.grantTTLMt E.mt rq v3 o' t)
      (fun t h => ⟨h.1, fun o' sk' he => by cases he; exact h.2⟩) $$ HRO
    iframe Hkv HLt HEv Hrv HPP Hres Htr HRO Hcls Hadm Hco Hgr Hvr %Hgo
    iframe Hown
    ipureintro
    exact ⟨apply.applyStepCl_of_dispatchAt Hskip Hst.1 Hst.2.1, Or.inr ⟨o, rfl⟩, fun _ _ _ => Hst.2.1, Hst.2.2⟩
  · iunfold apply.rejectResultIs at Hrej
    icases Hrej with ⟨%Harn, %v, Hv, %Hvf, #HeI⟩
    ipersist Hv
    ihave ⟨Hkv, Hrt, HPre⟩ := apply.kvOwnPreO_kvOwn cc v3 E _ _ _ x.log _ rs Pre Q Post $$ Hkv
    imodintro
    iapply HΦ
    rw [apply.claimNext_other (apply.not_leasePrimary_admin Hok.1 Hna)]
    iframe Hcl Hlr Htt Hrt HFS
    iexists x, .rejected
    simp only [apply.grantIdsA, apply.grantRestA, apply.grantResA, apply.restOut, apply.revokeIdsA,
      apply.revokeRestA, apply.opAnsRA]
    iframe Hkv HLt HEv Hrv Hco
    isplitl [Ha]
    · iunfold apply.uberOwn; iexists _; iframe Ha HsW Hsh; ipureintro; exact HcE
    isplitl [HPre]
    · iapply (apply.cPost_of_pre _ _ _ _ (And.intro (apply.not_leasePrimary_admin Hok.1 Hna)
        (apply.applyNoEff_rejected (T := T) (rs := rs) ⟨Hna, rfl⟩)))
      iexact HPre
    isplitl [HRO]
    · iexists (apply.grantTTLW rq)
      isplitr
      · ipureintro
        first
          | exact ⟨apply.grantTTLOk_w rq, fun _ _ h => by cases h⟩
          | exact ⟨apply.grantTTLOk_w rq, by simp⟩
          | exact apply.grantTTLOk_w rq
      iexact HRO
    isplitr
    · ipureintro; simp [apply.grantOutOkA]
    isplitr
    · ipureintro
      refine ⟨apply.applyStepCl_of (apply.not_claimSkips_admin Hok.1 Hna) ⟨Hna, rfl⟩, ?_, ?_⟩ <;>
        simp [apply.applyFloorOk]
    isplitl []
    · iapply apply.resTrace_err ar v Hvf.1 $$ Hv
    isplitl []
    · itrivial
    isplitl []
    · itrivial
    isplitr []
    · simp only [apply.applyResultIs]
      iunfold apply.rejectedResultIs
      isplitr
      · ipureintro; exact Harn
      iexists v
      iframe Hv HeI
      ipureintro; exact Hvf
    simp only [apply.applyAuthRes]
    itrivial

end proof

end EtcdGrove
end Perennial
