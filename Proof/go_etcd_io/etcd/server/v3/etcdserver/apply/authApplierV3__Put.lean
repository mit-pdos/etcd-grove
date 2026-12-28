/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.authApplierV3__Put
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.checkPutAuth
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthLemmas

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

theorem apply.authApplierV3.Put.wp_proof
    (hPut : apply.checkPutAuth.spec (GF := GF) (hG := hG)) :
    apply.authApplierV3.Put.spec (GF := GF) (hG := hG) := by
  intro E Ch c inner p r rq o log F Pre Q Post info γh
  wp_start as ⟨#Hauth, #Hinner, Hpre, #HF, Htt⟩
  iunfold apply.authIs at Hauth
  icases Hauth with ⟨#Happ, ⟨%st, #Hasf, #Hst⟩, ⟨%le, #Hlef, #Hle⟩, -⟩
  iunfold apply.putPre at Hpre
  icases Hpre with ⟨%Hk, #Hr, %T, %Hwt, #Hcp, Hm⟩
  ihave #Hcp := apply.certPreT_auth E E.authOn c rq log T $$ Hcp
  icases apply.mPreAt_split_chain _ _ _ _ _ _ _ _ _ _ _ $$ Hm with ⟨Hm, Hres⟩
  ihave ⟨Hard, Hu, Hkv⟩ := apply.mPreRestAt_lend E Ch _ _ log T Pre Q Post $$ Hm
  ihave ⟨Hinfo, Hres⟩ := apply.chainRes_auth_out c p inner info $$ Happ Hres
  ihave #Hin := Hinner
  iunfold apply.applierSpec at Hin
  icases Hin with ⟨%bi, %Hbi, #Ht⟩
  subst Hbi
  iunfold apply.applierTriples at Ht
  icases Ht with ⟨#HI, -⟩
  have hk : apply.authChecks (dispatchKind rq) = true := by rw [Hk.2.1]; rfl
  wp_auto
  ihave #HleA := apply.isApplyLessorAny_of _ _ _ _ _ _ _ $$ Hle
  wp_apply (hPut st le E.γ E.Pk E.f E.BkTie E.RD E.authMode E.RW _ info (DFrac.own 1) r o T
      (mvcc.leaseItemsOf (mvcc.stateAfter log)) E.win) $$ [$Hst $HleA $Hinfo $Hard $Hu $Hr]
    as %err ⟨Hinfo, Hard, Hu, #HeI, %Hoff, #Hcls⟩
  imod apply.authCheckOut_held E γh _ _ $$ [$Htt $HeI] with ⟨Htt, #HeI, -⟩
  ihave Hkv := Hkv $$ Hard Hu
  cases err with
  | ok e' =>
    wp_auto
    iapply HΦ
    iframe Htt
    isplitl
    rotate_left
    · iapply apply.traceRes_null
    ihave Hkv := apply.mPreRest_of_at _ _ _ _ _ _ _ _ _
      (apply.closeOk_rejected _ _ _ _ _ .auth (by decide) (by simp only [apply.chainStep, hk, true_or, ↓reduceIte]; exact Or.inl ⟨Or.inl (by cases h : E.authOn <;> first | rfl | cases Hoff h), trivial⟩)) $$ Hkv
    icases apply.mPreRest_reject_cs _ _ _ _ _ $$ Hkv with ⟨Hkv, %B, Hcs⟩
    iapply apply.auth_reject_kvPostF E E.authOn c p (.ok bi) info rq log F _ _ Pre Q Post hk (Or.inl (by cases h : E.authOn <;> first | rfl | cases Hoff h)) $$ Happ [] Hkv Hinfo
      Hres Hcs
    · simp only [apply.putAnswerIs, apply.putOutcomeIs, apply.rejErrIs]
      isplitr
      · ipureintro; trivial
      · iframe HeI; ipureintro; simp
  | nil =>
  wp_auto
  ihave ⟨#Hcls, #Hlk⟩ := Hcls $$ %rfl
  ihave #Hrc := apply.reqClass_put E.authMode info rq o Hk.1 Hk.2.1 $$ Hcls
  ihave #Hrl := apply.reqLeaseClass_put E.authMode info _ rq o Hk.1 Hk.2.1 $$ Hlk
  iunfold apply.chainResAny at Hres
  icases Hres with ⟨%info', Hres⟩
  ihave Hkv := apply.mPreRestAt_auth _ _ _ _ _ _ _ _ _ _ $$ Hkv
  wp_apply HI $$ %r %rq %o %log %F %Pre %Q %Post %info' %γh [Htt Hkv Hres] as %resp %trace %err ⟨Hpost, Htrc, Htt⟩
  · iframe Htt
    iunfold apply.putPre
    iframe #
    isplitr
    · ipureintro; exact Hk
    isplitr
    · ipureintro; exact Hwt
    iapply apply.mPreAt_of_rest
    iframe
  iapply HΦ
  iframe Htt
  isplitr [Htrc]
  rotate_left
  · iexact Htrc
  iapply apply.auth_pass_kvPostF E E.authOn c p (.ok bi) info info' rq log F _ Pre Post $$ Happ Hpost Hinfo Hrc Hrl

end proof

end EtcdGrove
end Perennial
