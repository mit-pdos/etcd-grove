/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3Capped__LeaseGrant
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas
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

theorem apply.applierV3Capped.LeaseGrant.wp_proof :
    apply.applierV3Capped.LeaseGrant.spec (GF := GF) (hG := hG) := by
  intro E Ch c inner p r rq g log T rs U cl Pre Q Post info
  wp_start as ⟨-, -, Htt, Hgp⟩
  iunfold apply.grantPre at Hgp
  icases Hgp with ⟨%Hrq, -, -, HltT, HRO, Hpre, -, HU, -, HLE, -⟩
  obtain ⟨-, Hg, Hk⟩ := Hrq
  ihave Hai : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hai with ⟨-, -, #Hev⟩
  icases applyErrVars_noSpace $$ Hev with ⟨%eC, #HeC, #HeI⟩
  icases apply.mPreW_reject _ _ _ _ _ _ _ _ $$ Hpre with ⟨Hkv, Hres, HPre, Hrt⟩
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
  · iintro %h; cases h
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_⟩
    · simp [apply.chainStep, Hk, apply.cappedRejects]
    · constructor
      · rintro ⟨_, _, h⟩; cases h
      · intro h; cases h
    · constructor
      · intro h; cases h
      · rintro ⟨h, -⟩; cases h
  rw [apply.grantIds_rejected, apply.grantIds_rejected]
  ihave HltT := apply.ltHalfPre_ltHalf E T $$ HltT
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

end proof

end EtcdGrove
end Perennial
