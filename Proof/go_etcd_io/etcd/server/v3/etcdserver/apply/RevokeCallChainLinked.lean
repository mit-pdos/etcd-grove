module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.RevokeCall
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Packaging
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.KVLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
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

/-- LeaseRevoke is promoted through quotaApplierV3. The quota layer
does not run a quota check for deletions. -/
theorem apply.revokeCall_quota (E : apply.AEnv GF) (Ch : apply.KChan GF) (c : apply.Chain)
    (p : Loc) (inner : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.quotaIs p inner ∗ apply.revokeCall E Ch c inner ⊢
    apply.revokeCall E Ch (.quota c) (interface.mkOk (go.GoType.PointerType quotaApplierV3.ty) #p) := by
  iintro ⟨#Hpkg, #Hq, #Hin⟩
  iunfold apply.quotaIs at Hq
  icases Hq with ⟨#Hf, -⟩
  iunfold apply.revokeCall at Hin
  icases Hin with ⟨%bi, %Hbi, #HRev⟩
  subst Hbi
  iunfold apply.revokeCall
  iexists ⟨go.GoType.PointerType quotaApplierV3.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %r %rq %id %log %T %rs %Pre %Q %Post %info !> %Φ ⟨Htt, Hpre⟩ HΦ
  rw [method_unfold (t := go.GoType.PointerType quotaApplierV3.ty) (m := go!"LeaseRevoke")]
  wp_call
  wp_auto
  iunfold apply.revokePreClose at Hpre
  icases Hpre with ⟨%Hk, #Hcp, #Hr, Hw, Hlive, Hard, Hres, Hrr⟩
  ihave #Hcp := apply.certPre_quota _ _ _ _ $$ Hcp
  ihave Hres := apply.chainRes_quota_out c p (.ok bi) info $$ Hf Hres
  iapply HRev $$ %r %rq %id %log %T %rs %Pre %Q %Post %info [Htt Hw Hlive Hard Hres Hrr]
  · iframe Htt
    iunfold apply.revokePreClose
    iframe Hcp Hr Hw Hlive Hard Hres Hrr
    ipureintro; exact Hk
  inext
  iintro %resp %err ⟨Htt, Hpost⟩
  iapply HΦ
  iframe Htt
  iunfold apply.kvPost at Hpost
  iunfold apply.kvPost
  icases Hpost with ⟨%oc, %Hst, HR, Hkv, Hres, HPP, #Hcls, #Hlc⟩
  ihave #Hcls := apply.chainClass_quota E.authMode info c rq oc $$ Hcls
  ihave #Hlc := apply.chainLeaseClass_quota E.authMode info _ c rq oc $$ Hlc
  iexists oc
  iframe HR Hkv HPP Hcls Hlc
  isplitr
  · ipureintro
    simp only [apply.chainStep, apply.quotaMay, apply.quotaChecks, Bool.false_and, Hk.2.1]
    simpa using Hst
  iapply apply.chainRes_quota_in c p (.ok bi) info $$ Hf Hres

end proof
end EtcdGrove
end Perennial
