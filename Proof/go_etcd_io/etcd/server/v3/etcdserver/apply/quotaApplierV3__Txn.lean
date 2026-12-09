/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.quotaApplierV3__Txn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Packaging
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WrapLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base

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

theorem apply.quotaApplierV3.Txn.wp_proof :
    apply.quotaApplierV3.Txn.spec (GF := GF) (hG := hG) := by
  intro E Ch c inner p r skip rq t log F Pre Q Post info
  wp_start as ⟨#Hq, #Hin, Hpre, #HF, Htt⟩
  iunfold apply.quotaIs at Hq
  icases Hq with ⟨#Hf, %q, #Hqf, #Hqc⟩
  iunfold apply.isQuota at Hqc
  icases Hqc with ⟨%qi, %Hqi, #HAvail, -⟩
  subst Hqi
  ihave Hai : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hai with ⟨-, -, #Hev⟩
  icases applyErrVars_noSpace $$ Hev with ⟨%eN, #HeN, #HeI⟩
  iunfold apply.applierSpec at Hin
  icases Hin with ⟨%bi, %Hbi, #Ht⟩
  subst Hbi
  iunfold apply.applierTriples at Ht
  icases Ht with ⟨-, -, -, #HTxn, -⟩
  iunfold apply.txnPre at Hpre
  icases Hpre with ⟨%Hk, #Hr, %T, %Hwt, #Hcp, Hm⟩
  ihave #Hcp := apply.certPreT_quota E c rq log T $$ Hcp
  icases apply.mPreAt_split_chain _ _ _ _ _ _ _ _ _ _ _ $$ Hm with ⟨Hm, Hres⟩
  ihave Hm := apply.mPreRestAt_quota _ _ _ _ _ _ _ _ _ $$ Hm
  wp_auto
  wp_apply HAvail $$ %_ %r [] as %ok %Hok
  · iunfold apply.quotaReqOk
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists t; iapply txn.txnRequestIs_weak $$ Hr
  ihave Hres := apply.chainRes_quota_out c p (.ok bi) info $$ Hf Hres
  wp_apply HTxn $$ %r %skip %rq %t %log %F %Pre %Q %Post [Htt Hm Hres] as %resp %trace %err ⟨Hpost, Htrc, Htt⟩
  · iframe Htt
    iunfold apply.txnPre
    iframe #
    isplitr
    · ipureintro; exact Hk
    isplitr
    · ipureintro; exact Hwt
    iapply apply.mPreAt_of_rest
    iframe
  iunfold apply.kvPostF at Hpost
  icases Hpost with ⟨%oc, %Hst0, HR, Hkv, Hres, HPP, #Hcls, #Hlc⟩
  obtain ⟨Hst, Hfl⟩ := Hst0
  ihave Hres := apply.chainRes_quota_in c p (.ok bi) info $$ Hf Hres
  ihave #Hcls := apply.chainClass_quota E.authMode info c rq oc $$ Hcls
  ihave #Hlc := apply.chainLeaseClass_quota E.authMode info _ c rq oc $$ Hlc
  have hq : apply.quotaChecks (dispatchKind rq) = true := by rw [Hk.2.1]; rfl
  rcases err with e | _
  · -- an error: passed on
    wp_auto
    iapply HΦ
    iframe Htt
    isplitr [Htrc]
    rotate_left
    · iexact Htrc
    iunfold apply.kvPostF
    iexists oc
    iframe HR Hkv HPP Hres Hcls Hlc
    ipureintro
    simp only [apply.chainStep]
    exact ⟨Hst, Hfl⟩

  · -- `err == nil`: the inner applied the put
    ihave %Hap := apply.txnAnswerIs_nil log t skip resp oc $$ HR
    obtain ⟨log', rfl⟩ := Hap
    wp_auto
    cases ok
    · cases Hok
    · wp_auto
      iapply HΦ
      iframe Htt
      isplitr [Htrc]
      rotate_left
      · iexact Htrc
      iunfold apply.kvPostF
      iexists (.applied log' false)
      iframe HR Hkv HPP Hres Hcls Hlc
      ipureintro
      simp only [apply.chainStep]
      exact ⟨Hst, Hfl⟩

end proof

end EtcdGrove
end Perennial
