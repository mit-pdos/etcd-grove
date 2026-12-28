/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.quotaApplierV3__LeaseGrant
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WrapLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Packaging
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

theorem apply.quotaApplierV3.LeaseGrant.wp_proof :
    apply.quotaApplierV3.LeaseGrant.spec (GF := GF) (hG := hG) := by
  intro E Ch c inner p r rq g log T rs U cl Pre Q Post info
  -- `lean`'s proof (the grant triple) with `mPreW`/`mPostW` and `threadTok`
  wp_start as ⟨#Hq, #Hin, Htt, Hgp⟩
  iunfold apply.grantPre at Hgp
  icases Hgp with ⟨%Hrq, #Hr, #Hgr, HltT, HRO, Hpre, #Hsp, HU, HUf, HLE, Hgev⟩
  ihave Hgev := apply.grantEvd_congr E (c := .quota c) (c' := c) rq cl T g rfl $$ Hgev
  iunfold apply.quotaIs at Hq
  icases Hq with ⟨#Hf, %q, #Hqf, #Hqc⟩
  iunfold apply.isQuota at Hqc
  icases Hqc with ⟨%qi, %Hqi, #HAvail, -⟩
  subst Hqi
  iunfold apply.applierSpec at Hin
  icases Hin with ⟨%bi, %Hbi, #Ht⟩
  subst Hbi
  iunfold apply.applierTriples at Ht
  icases Ht with ⟨-, -, -, -, -, #HGrant, -⟩
  icases apply.mPreW_split_chain _ _ _ _ _ _ _ _ $$ Hpre with ⟨Hm, Hres⟩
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
    iunfold apply.grantPre
    iframe HltT HRO Hr Hgr Hsp HU HUf HLE Hgev
    isplitr
    · ipureintro; exact Hrq
    iapply apply.mPreW_of_rest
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

end proof

end EtcdGrove
end Perennial
