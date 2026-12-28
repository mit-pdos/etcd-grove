/-
`applierV3Capped.Txn` at the latest-state verdict under the capped layer (`capOut`, `CapOut.lean`). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.CappedKVL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.CappedRefuse
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Packaging
public import Spec.go_etcd_io.etcd.server.v3.storage.BackendQuota__Cost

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

/-- **`applierV3Capped.Txn` in the shape of `applierKVL`'s `Txn` clause at the capped chain**, over the inner
applier's clause: refused exactly when it costs (`Cost`'s exact answer, for a transaction that fits, `rqTxnFits`),
else the inner applier's verdict. -/
theorem apply.applierV3Capped.Txn.wp_proofCapOut
    (hCost : storage.BackendQuota.Cost.spec (GF := GF) (hG := hG)) :
    apply.applierV3Capped.Txn.capOutSpec (GF := GF) (hG := hG) := by
  intro E Ch c ci inner p r skip rq t tw log F Pre Q Post info L tracked hs
  wp_start as ⟨Hc, #Hin, %Hfit, Hpre, #Hrw, %Htw, #HF, HL, Htt⟩
  iunfold apply.cappedIs at Hc
  ipersist Hc
  ihave Hai : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hai with ⟨-, -, #Hev⟩
  icases applyErrVars_noSpace $$ Hev with ⟨%eN, #HeN, #HeI⟩
  wp_auto
  iunfold apply.applierKVL at Hin
  icases Hin with ⟨%bi, %Hbi, -, -, -, #HTxn, -⟩
  subst Hbi
  iunfold apply.txnPreWC at Hpre
  icases Hpre with ⟨%Hk, #Hr, %T, %Hwt, #Hcp, Hm⟩
  icases apply.mPreAt_split_chain _ _ _ _ _ _ _ _ _ _ _ $$ Hm with ⟨Hm, Hres⟩
  wp_apply (hCost _ _ r (.txn tw))
  · simp only [storage.quotaReqOkM]
    iframe Hrw
  iintro %cost %Hcost
  have hmod : rq.txn = some tw.toModel := by rw [← apply.IRRModel.txnW_map, Htw]; rfl
  have hqi : apply.rqTxnFits rq → (0 < sint.Z cost ↔ apply.cappedRejectsRq rq = true) := fun hf => by
    rw [storage.cost_answer_pos_iff (hf tw Htw) Hcost]
    simp [apply.cappedRejectsRq, Hk.2.1, apply.cappedRejects, hmod]
  wp_auto
  wp_if_destruct
  · -- the request costs: `ErrNoSpace`
    have hpos : 0 < sint.Z cost := by first | exact Hif | (simp at Hif; exact Hif) | word
    have hc : apply.rqTxnFits rq → apply.cappedRejectsRq rq = true := fun hf => (hqi hf).1 hpos
    have href : apply.cappedRefuses rq = true := (apply.cappedRefuses_of_fits Hfit).trans (hc Hfit)
    have hst : apply.chainStep apply.backendStep (.capped c) rq log (.rejected .noSpace) := by
      simp only [apply.chainStep, apply.cappedRejects, Hk.2.1, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Or.inl (by first | trivial | rfl), fun hf => ?_⟩
      rw [if_pos (hc hf)]
      try trivial
    ihave Hm := apply.mPreRest_of_at _ _ _ _ _ _ _ _ _ (apply.closeOk_rejected _ _ _ _ _ .noSpace (by decide)
      hst ((apply.capOut_refused rq _ _ href).2 rfl)) $$ Hm
    icases apply.mPreRest_reject _ _ _ _ _ $$ Hm with ⟨Hkv, HPre⟩
    ihave Hkv := apply.kvOwn_rejected E log rq .noSpace (by decide) $$ Hkv
    iapply HΦ
    iframe Htt HL
    isplitl
    rotate_left
    · iapply apply.traceRes_null
    ihave #Hcls : apply.chainClass (GF := GF) E.authMode info (.capped c) rq (.rejected .noSpace) $$ []
    · iapply apply.chainClass_capped_rejected
    ihave #Hlc : apply.chainLeaseClass (GF := GF) E.authMode info (mvcc.leaseItemsOf (mvcc.stateAfter log)) (.capped c) rq (.rejected .noSpace) $$ []
    · iapply apply.chainLeaseClass_capped_rejected
    iunfold apply.kvPostFL
    iexists (.rejected .noSpace)
    isplitr
    · ipureintro
      exact ⟨hst, (fun _ _ h => by cases h), (apply.capOut_refused rq _ _ href).2 rfl⟩
    simp only [apply.txnAnswerIs, apply.txnOutcomeIs, apply.rejErrIs, apply.Outcome.logAfter]
    iframe Hkv Hres Hcls Hlc
    isplitl []
    · isplitl []
      · ipureintro; trivial
      iunfold txn.errVarIs
      iexists eN
      iframe HeN
      ipureintro; rfl
    iright; iframe HPre; ipureintro
    (first | exact ⟨rfl, trivial⟩ | (simp only [apply.Outcome.logAfter]; exact ⟨rfl, trivial⟩) | simp_all [apply.Outcome.logAfter, apply.revokeIds_rejected, apply.grantRest_rejected, apply.revokeRest_rejected])
  · -- the inner applier's `Txn`
    have hnpos : ¬ 0 < sint.Z cost := by first | exact Hif | (simp at Hif; exact Hif) | word
    have hq : apply.rqTxnFits rq → apply.cappedRejectsRq rq = false := fun hf => by
      cases h : apply.cappedRejectsRq rq
      · rfl
      · exact absurd ((hqi hf).2 h) hnpos
    have hnr : apply.cappedRefuses rq = false := (apply.cappedRefuses_of_fits Hfit).trans (hq Hfit)
    rw [apply.capOut_of_not_refuses true rq _ hnr]
    ihave #Hcp := apply.certPreW_capped E c rq log _ (by rw [Hk.2.1]; rfl) hq $$ Hcp
    ihave Hres := apply.chainRes_capped_out c p (.ok bi) info $$ Hc Hres
    ihave Hm := apply.mPreRestAt_capped _ _ _ _ _ _ _ _ _ (by rw [Hk.2.1]; rfl) hq $$ Hm
    wp_apply HTxn $$ %r %skip %rq %t %tw %log %F %Pre %Q %Post %info %hs [Htt HL Hm Hres]
      as %resp %trace %err ⟨Hpost, HL, Htrc, Htt⟩
    · iframe Htt HL Hrw HF
      isplitl
      · iunfold apply.txnPreW
        iframe Hr
        isplitr
        · ipureintro; exact Hk
        iexists T
        iframe Hcp
        isplitr
        · ipureintro; exact ⟨fun h => Hwt.1 ⟨fun _ => hnr, h⟩, Hwt.2⟩
        iapply apply.mPreAt_of_rest
        iframe
      ipureintro; exact Htw
    iapply HΦ
    iframe Htt HL
    isplitr [Htrc]
    rotate_left
    · iexact Htrc
    iunfold apply.kvPostFL at Hpost
    iunfold apply.kvPostFL
    icases Hpost with ⟨%oc, %Hst0, HR, Hkv, Hres, HPP, #Hcls, #Hlc⟩
    obtain ⟨Hst, Hfl, Hx⟩ := Hst0
    ihave #Hcls := apply.chainClass_capped E.authMode info c rq oc $$ Hcls
    ihave #Hlc := apply.chainLeaseClass_capped E.authMode info _ c rq oc $$ Hlc
    iexists oc
    iframe HR Hkv HPP Hcls Hlc
    isplitr
    · ipureintro
      exact ⟨apply.chainStep_capped_inner c rq log oc (by rw [Hk.2.1]; rfl) hq Hst, Hfl, Hx⟩
    iapply apply.chainRes_capped_in c p (.ok bi) info $$ Hc Hres

end proof

end EtcdGrove
end Perennial
