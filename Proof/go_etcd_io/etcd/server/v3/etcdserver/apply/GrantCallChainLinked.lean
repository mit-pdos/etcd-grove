module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.GrantCall
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WrapLemmas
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

namespace apply

theorem grantPre_reject {CL : mvcc.KBReal → IProp GF} (E : AEnv GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (log : mvcc.Log) (Pre Q Post : IProp GF) :
    mPreV false E c a info log Pre Q Post CL ⊢ kvOwn E log ∗ chainRes c a info ∗ Pre ∗ bkRTOf E := by
  iintro H
  icases mPreV_split false E c a info log Pre Q Post $$ H with
    ⟨%cr, %B, Hw, Hcs, -, Hrt, Htie, Hres, Hkv⟩
  icases bkRTOf_intro E B $$ [$Htie $Hrt] with ⟨Htie, Hrt⟩
  ihave HPre := cPreC_pre _ _ _ _ _ _ _ _ $$ Hcs
  iframe HPre Hres
  isplitr [Hrt]
  · iapply kvOwn_of_split E log B cr
    iframe
  · iexact Hrt

end apply

theorem apply.applierV3Capped.LeaseGrant.wp_proofGrantCallCapped (E : AEnv GF) (c : apply.Chain) (p : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ⊢
    apply.grantCall E (.capped c) (interface.mkOk (go.GoType.PointerType applierV3Capped.ty) #p) := by
  iintro #Hpkg
  iunfold apply.grantCall
  iexists ⟨go.GoType.PointerType applierV3Capped.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %r %rq %g %log %T %rs %U %cl %Pre %Q %Post %info !> %Φ ⟨Htt, Hgp⟩ HΦ
  rw [method_unfold (t := go.GoType.PointerType applierV3Capped.ty) (m := go!"LeaseGrant")]
  wp_call
  iunfold apply.grantPreClose at Hgp
  icases Hgp with ⟨%Hrq, -, -, HltT, HRO, Hpre, -, HU, -, HLE, -⟩
  obtain ⟨-, Hg, Hk⟩ := Hrq
  ihave Hai : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hai with ⟨-, -, #Hev⟩
  icases applyErrVars_noSpace $$ Hev with ⟨%eC, #HeC, #HeI⟩
  isimp only [apply.grantGoes] at Hpre
  icases apply.grantPre_reject _ _ _ _ _ _ _ _ $$ Hpre with ⟨Hkv, Hres, HPre, Hrt⟩
  wp_auto
  iapply HΦ
  iframe Htt
  iexists (Outcome.rejected .noSpace)
  iunfold apply.grantPost
  iframe HeI
  isplitl [Hkv Hres HPre Hrt]
  · iunfold apply.mPostW
    iframe Hrt
    iunfold apply.mPost
    ihave Hres := apply.chainResAny_of _ _ _ $$ Hres
    iframe Hkv Hres
    iright
    iframe HPre; ipureintro; exact ⟨_, rfl⟩
  isplitr
  · iapply apply.grantSide_rejected; iintro %h; cases h
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_⟩
    · simp [apply.chainStep, Hk, apply.cappedRejects]
    · constructor
      · rintro ⟨_, h⟩; cases h
      · intro h; cases h
    · constructor
      · rintro ⟨_, _, h⟩; cases h
      · rintro ⟨h, -⟩; cases h
  rw [apply.grantIds_rejected, apply.grantIds_rejected]
  iframe HltT HU HLE
  isplitl [HRO]
  · iexists g.ttl
    isplitr
    · ipureintro
      exact ⟨apply.grantTTLOk_of rq g _ Hg (Int.le_refl _) (Int.le_max_left _ _), apply.grantTTLMt_rejected _ _ _ _ _⟩
    rw [apply.grantRest_rejected]; iexact HRO
  iunfold apply.grantAnswer
  rw [Hg]
  iexists _
  isplitr
  · ipureintro; rfl
  iright; isplitr
  · ipureintro; nofun
  iunfold apply.grantErrRespIs
  ileft; ipureintro; rfl

theorem apply.applierV3Corrupt.LeaseGrant.wp_proofGrantCallCorrupt (E : AEnv GF) (c : apply.Chain) (p : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ⊢
    apply.grantCall E (.corrupt c) (interface.mkOk (go.GoType.PointerType applierV3Corrupt.ty) #p) := by
  iintro #Hpkg
  iunfold apply.grantCall
  iexists ⟨go.GoType.PointerType applierV3Corrupt.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %r %rq %g %log %T %rs %U %cl %Pre %Q %Post %info !> %Φ ⟨Htt, Hgp⟩ HΦ
  rw [method_unfold (t := go.GoType.PointerType applierV3Corrupt.ty) (m := go!"LeaseGrant")]
  wp_call
  iunfold apply.grantPreClose at Hgp
  icases Hgp with ⟨%Hrq, -, -, HltT, HRO, Hpre, -, HU, -, HLE, -⟩
  obtain ⟨-, Hg, Hk⟩ := Hrq
  ihave Hai : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hai with ⟨-, -, #Hev⟩
  icases applyErrVars_corrupt $$ Hev with ⟨%eC, #HeC, #HeI⟩
  isimp only [apply.grantGoes] at Hpre
  icases apply.grantPre_reject _ _ _ _ _ _ _ _ $$ Hpre with ⟨Hkv, Hres, HPre, Hrt⟩
  wp_auto
  iapply HΦ
  iframe Htt
  iexists (Outcome.rejected .corrupt)
  iunfold apply.grantPost
  iframe HeI
  isplitl [Hkv Hres HPre Hrt]
  · iunfold apply.mPostW
    iframe Hrt
    iunfold apply.mPost
    ihave Hres := apply.chainResAny_of _ _ _ $$ Hres
    iframe Hkv Hres
    iright
    iframe HPre; ipureintro; exact ⟨_, rfl⟩
  isplitr
  · iapply apply.grantSide_rejected; iintro %h; cases h
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_⟩
    · simp [apply.chainStep, Hk, apply.corruptRejects]
    · constructor
      · rintro ⟨_, h⟩; cases h
      · intro h; cases h
    · constructor
      · rintro ⟨_, _, h⟩; cases h
      · rintro ⟨h, -⟩; cases h
  rw [apply.grantIds_rejected, apply.grantIds_rejected]
  iframe HltT HU HLE
  isplitl [HRO]
  · iexists g.ttl
    isplitr
    · ipureintro
      exact ⟨apply.grantTTLOk_of rq g _ Hg (Int.le_refl _) (Int.le_max_left _ _), apply.grantTTLMt_rejected _ _ _ _ _⟩
    rw [apply.grantRest_rejected]; iexact HRO
  iunfold apply.grantAnswer
  rw [Hg]
  iexists _
  isplitr
  · ipureintro; rfl
  iright; isplitr
  · ipureintro; nofun
  iunfold apply.grantErrRespIs
  ileft; ipureintro; rfl

theorem apply.quotaApplierV3.LeaseGrant.wp_proofGrantCallQuota (E : AEnv GF) (c : apply.Chain) (p : Loc) (inner : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.quotaIs p inner ∗ apply.grantCall E c inner ⊢
    apply.grantCall E (.quota c) (interface.mkOk (go.GoType.PointerType quotaApplierV3.ty) #p) := by
  iintro ⟨#Hpkg, #Hq, #Hin⟩
  iunfold apply.grantCall at Hin
  icases Hin with ⟨%bi, %Hbi, #HGrant⟩
  subst Hbi
  iunfold apply.grantCall
  iexists ⟨go.GoType.PointerType quotaApplierV3.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %r %rq %g %log %T %rs %U %cl %Pre %Q %Post %info !> %Φ ⟨Htt, Hgp⟩ HΦ
  rw [method_unfold (t := go.GoType.PointerType quotaApplierV3.ty) (m := go!"LeaseGrant")]
  wp_call
  iunfold apply.grantPreClose at Hgp
  icases Hgp with ⟨%Hrq, #Hr, #Hgr, HltT, HRO, Hpre, #Hsp, HU, HUf, HLE, Hgev⟩
  irevert Hgev
  rw [show apply.grantGoes (.quota c) rq = apply.grantGoes c rq from rfl]
  iintro Hgev
  iunfold apply.quotaIs at Hq
  icases Hq with ⟨#Hf, %q, #Hqf, #Hqc⟩
  iunfold apply.isQuota at Hqc
  icases Hqc with ⟨%qi, %Hqi, #HAvail, -⟩
  subst Hqi
  icases apply.mPreV_split_chain _ _ _ _ _ _ _ _ _ $$ Hpre with ⟨Hm, Hres⟩
  ihave Hai : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hai with ⟨-, -, #Hev⟩
  icases applyErrVars_noSpace $$ Hev with ⟨%eN, #HeN, #HeI⟩
  wp_auto
  wp_apply HAvail $$ %_ %r %.leaseGrant [] as %ok %_
  · iunfold storage.quotaReqOkM
    ipureintro; rfl
  ihave Hres := apply.chainRes_quota_out c p (.ok bi) info $$ Hf Hres
  wp_apply HGrant $$ %r %rq %g %log %T %rs %U %cl %Pre %Q %Post %info [Htt HltT HRO Hm Hres HU HUf HLE Hgev]
    as %resp %err ⟨Htt, %o, Hpost⟩
  · iframe Htt
    iunfold apply.grantPreClose
    iframe HltT HRO Hr Hgr Hsp HU HUf HLE Hgev
    isplitr
    · ipureintro; exact Hrq
    iapply apply.mPreV_of_rest
    iframe
  have hq : apply.quotaMay rq = true := apply.quotaMay_of_kind (by rw [Hrq.2.2]; rfl)
  rcases err with e | _
  · -- an error: passed on
    wp_auto
    iapply HΦ
    iframe Htt
    iexists o
    iapply apply.grantPost_quota E c p (.ok bi) rq g log T rs U cl Pre Post resp _ o $$ Hf Hpost
  · cases ok
    · -- applied, the quota's verdict before it no: `ErrNoSpace` after it
      wp_auto
      iapply HΦ
      iframe Htt
      iapply apply.grantPost_quota_noSpace E c p (.ok bi) rq g log T rs U cl Pre Post resp _ o hq (by nofun) $$ Hf HeI Hpost
    · wp_auto
      iapply HΦ
      iframe Htt
      iexists o
      iapply apply.grantPost_quota E c p (.ok bi) rq g log T rs U cl Pre Post resp _ o $$ Hf Hpost

theorem apply.grantCall_auth (E : AEnv GF) (on : Bool) (c : apply.Chain) (p : Loc) (inner : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      structFieldRef authApplierV3 go!"applierV3" p ↦□ inner ∗ apply.grantCall E c inner ⊢
    apply.grantCall E (.auth on c) (interface.mkOk (go.GoType.PointerType authApplierV3.ty) #p) := by
  iintro ⟨#Hpkg, #applierV3, #Hin⟩
  iunfold apply.grantCall at Hin
  icases Hin with ⟨%bi, %Hbi, #HGrant⟩
  subst Hbi
  iunfold apply.grantCall
  iexists ⟨go.GoType.PointerType authApplierV3.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %r %rq %g %log %T %rs %U %cl %Pre %Q %Post %info !> %Φ ⟨Htt, Hgp⟩ HΦ
  rw [method_unfold (t := go.GoType.PointerType authApplierV3.ty) (m := go!"LeaseGrant")]
  wp_call
  wp_auto
  iunfold apply.grantPreClose at Hgp
  icases Hgp with ⟨%Hrq, #Hr, #Hgr, HltT, HRO, Hm, #Hsp, HU, HUf, HLE, Hgev⟩
  irevert Hgev
  rw [show apply.grantGoes (.auth on c) rq = apply.grantGoes c rq from rfl]
  iintro Hgev
  icases apply.mPreV_split_chain _ _ _ _ _ _ _ _ _ $$ Hm with ⟨Hkv, Hres⟩
  ihave ⟨Hi, Hres⟩ := apply.chainRes_auth_out c p (.ok bi) info $$ applierV3 Hres
  iunfold apply.chainResAny at Hres
  icases Hres with ⟨%info', Hres⟩
  iapply HGrant $$ %r %rq %g %log %T %rs %U %cl %Pre %Q %Post %info' [Htt HltT HRO Hkv Hres HU HUf HLE Hgev]
  · iframe Htt
    iunfold apply.grantPreClose
    iframe HltT HRO Hr Hgr Hsp HU HUf HLE Hgev
    isplitr
    · ipureintro; exact Hrq
    iapply apply.mPreV_of_rest
    iframe
  inext
  iintro %resp %err ⟨Htt, %o, Hpost⟩
  iapply HΦ
  iframe Htt
  iexists o
  iunfold apply.grantPost at Hpost
  icases Hpost with ⟨Hpm, #HeI, HlE, %Hst, Hlt, HRO, HU, Hans, HLE⟩
  iunfold apply.mPostW at Hpm
  icases Hpm with ⟨Hpm, Hrt⟩
  iunfold apply.mPost at Hpm
  icases Hpm with ⟨Hkv, Hres, HPP⟩
  iunfold apply.grantPost
  iframe HeI HlE Hlt HRO HU Hans HLE
  isplitl [Hkv Hres HPP Hi Hrt]
  · iunfold apply.mPostW
    iframe Hrt
    iunfold apply.mPost
    iframe Hkv HPP
    iapply apply.chainResAny_auth_in c p (.ok bi) info $$ applierV3 Hi Hres
  ipureintro
  refine ⟨?_, Hst.2.1, Hst.2.2⟩
  simp only [apply.chainStep]
  split
  · exact Or.inr Hst.1
  · exact Hst.1

end proof
end EtcdGrove
end Perennial
