/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.authApplierV3__DeleteRange
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas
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

theorem apply.authApplierV3.DeleteRange.wp_proof :
    apply.authApplierV3.DeleteRange.spec (GF := GF) (hG := hG) := by
  intro E Ch c inner p r rq o log F Pre Q Post info γh
  wp_start as ⟨#Hauth, #Hinner, Hpre, #HF, Htt⟩
  iunfold apply.authIs at Hauth
  icases Hauth with ⟨#Happ, ⟨%st, #Hasf, #Hst⟩, -, -⟩
  iunfold apply.deletePre at Hpre
  icases Hpre with ⟨%Hk, #Hcp, #Hr, Hm, %Tw, %Hwt⟩
  ihave #Hcp := apply.certPre_auth E E.authOn c rq log $$ Hcp
  icases apply.mPreK_split_chain _ _ _ _ _ _ _ _ _ _ $$ Hm with ⟨Hm, Hres⟩
  ihave ⟨Hard, Hkv⟩ := apply.mPreRestK_rd E Ch _ _ log Pre Q Post $$ Hm
  ihave ⟨Hinfo, Hres⟩ := apply.chainRes_auth_out c p inner info $$ Happ Hres
  ihave #Hst' := Hst
  iunfold apply.isAuthStore at Hst'
  icases Hst' with ⟨%sti, %Hsti, -, #HRange, #HDel, -⟩
  iunfold apply.permCheck3 at HRange
  iunfold apply.permCheck3 at HDel
  ihave #Hr' := Hr
  iunfold txn.deleteRangeRequestIs at Hr'
  icases Hr' with ⟨%Hrn, %ksl, %esl, %k, %e, %pk, #HK, #Hk, #HE, #He, #HPK, %Ho, %Hkb, %Hend⟩
  ihave %Hel := ownSlice_len _ _ _ $$ He
  have hkey : o.key = k := by rw [Ho]; simp only [txn.deleteOpOf.proj_key]
  have hre : o.base.rangeEnd = txn.rangeEndOf esl e := by rw [Ho]; simp only [txn.deleteOpOf.proj_base]
  have hpk : o.base.prevKV = pk := by rw [Ho]; simp only [txn.deleteOpOf.proj_base]
  subst Hsti
  ihave #Hin := Hinner
  iunfold apply.applierSpec at Hin
  icases Hin with ⟨%bi, %Hbi, #Ht⟩
  subst Hbi
  iunfold apply.applierTriples at Ht
  icases Ht with ⟨-, #HDelI, -⟩
  have hk : apply.authChecks (dispatchKind rq) = true := by rw [Hk.2.1]; rfl
  wp_auto
  wp_apply HDel $$ %_ %info %(DFrac.own 1) %ksl %esl %k %e %DFrac.discard %DFrac.discard [Hinfo Hard]
    as %err ⟨Hinfo, -, -, Hard, %Hoff, #Hpw⟩
  · iframe; iframe #; try (ipureintro; exact Hkb)
  imod apply.authCheckOut_held E γh _ _ $$ [$Htt $Hpw] with ⟨Htt, #HeI, #Hpw⟩
  ihave Hkv := Hkv $$ Hard
  cases err with
  | ok e' =>
    wp_auto
    iapply HΦ
    iframe Htt
    isplitl
    rotate_left
    · iapply apply.traceRes_null
    ihave Hkv := apply.mPreRestK_to_A _ _ _ _ _ _ _ _
      (apply.closeOk_rejected _ _ _ _ _ .auth (by decide) (by simp only [apply.chainStep, hk, true_or, ↓reduceIte]; exact Or.inl ⟨Or.inl (by cases h : E.authOn <;> first | rfl | cases Hoff h), trivial⟩)) $$ Hkv
    icases apply.mPreRest_reject_cs _ _ _ _ _ $$ Hkv with ⟨Hkv, %B, Hcs⟩
    iapply apply.auth_reject_kvPostF E E.authOn c p (.ok bi) info rq log F _ _ Pre Q Post hk (Or.inl (by cases h : E.authOn <;> first | rfl | cases Hoff h)) $$ Happ [] Hkv Hinfo
      Hres Hcs
    · simp only [apply.deleteAnswerIs, apply.deleteOutcomeIs, apply.rejErrIs]
      isplitr
      · ipureintro; trivial
      · iframe HeI; ipureintro; simp
  | nil =>
  wp_auto
  cases pk
  · wp_auto
    ihave #Hdc : apply.deleteClass (GF := GF) E.authMode info o $$ []
    · rw [← hkey]
      iapply (apply.deleteClass_of_verdicts E.authMode info o esl e Hel.1 Hend hre)
      iframe Hpw
      iintro %h; rw [hpk] at h; cases h
    ihave #Hrc := apply.reqClass_deleteRange E.authMode info rq o Hk.1 Hk.2.1 $$ Hdc
    iunfold apply.chainResAny at Hres
    icases Hres with ⟨%info', Hres⟩
    ihave Hkv := apply.mPreRestK_auth _ _ _ _ _ _ _ _ _ $$ Hkv
    wp_apply HDelI $$ %r %rq %o %log %F %Pre %Q %Post %info' %γh [Htt Hkv Hres] as %resp %trace %err ⟨Hpost, Htrc, Htt⟩
    · iframe Htt
      iunfold apply.deletePre
      iframe #
      isplitr
      · ipureintro; exact Hk
      isplitl
      · iapply apply.mPreK_of_rest
        iframe
      iexists Tw; ipureintro; exact Hwt
    iapply HΦ
    iframe Htt
    isplitr [Htrc]
    rotate_left
    · iexact Htrc
    ihave #Hrl : apply.reqLeaseClass (GF := GF) E.authMode info (mvcc.leaseItemsOf (mvcc.stateAfter log)) rq $$ []
    · iapply apply.reqLeaseClass_noLease; simp [Hk.2.1]
    iapply apply.auth_pass_kvPostF E E.authOn c p (.ok bi) info info' rq log F _ Pre Post $$ Happ Hpost Hinfo Hrc Hrl
  wp_auto
  ihave ⟨Hard, Hkv⟩ := apply.mPreRestK_rd E Ch _ _ log Pre Q Post $$ Hkv
  wp_apply HRange $$ %_ %info %(DFrac.own 1) %ksl %esl %k %e %DFrac.discard %DFrac.discard [Hinfo Hard]
    as %err ⟨Hinfo, -, -, Hard, %Hoff, #Hpr⟩
  · iframe; iframe #; try (ipureintro; exact Hkb)
  imod apply.authCheckOut_held E γh _ _ $$ [$Htt $Hpr] with ⟨Htt, #HeI, #Hpr⟩
  ihave Hkv := Hkv $$ Hard
  cases err with
  | ok e' =>
    wp_auto
    iapply HΦ
    iframe Htt
    isplitl
    rotate_left
    · iapply apply.traceRes_null
    ihave Hkv := apply.mPreRestK_to_A _ _ _ _ _ _ _ _
      (apply.closeOk_rejected _ _ _ _ _ .auth (by decide) (by simp only [apply.chainStep, hk, true_or, ↓reduceIte]; exact Or.inl ⟨Or.inl (by cases h : E.authOn <;> first | rfl | cases Hoff h), trivial⟩)) $$ Hkv
    icases apply.mPreRest_reject_cs _ _ _ _ _ $$ Hkv with ⟨Hkv, %B, Hcs⟩
    iapply apply.auth_reject_kvPostF E E.authOn c p (.ok bi) info rq log F _ _ Pre Q Post hk (Or.inl (by cases h : E.authOn <;> first | rfl | cases Hoff h)) $$ Happ [] Hkv Hinfo
      Hres Hcs
    · simp only [apply.deleteAnswerIs, apply.deleteOutcomeIs, apply.rejErrIs]
      isplitr
      · ipureintro; trivial
      · iframe HeI; ipureintro; simp
  | nil =>
  wp_auto
  ihave #Hdc : apply.deleteClass (GF := GF) E.authMode info o $$ []
  · rw [← hkey]
    iapply (apply.deleteClass_of_verdicts E.authMode info o esl e Hel.1 Hend hre)
    iframe Hpw
    iintro %_; iexact Hpr
  ihave #Hrc := apply.reqClass_deleteRange E.authMode info rq o Hk.1 Hk.2.1 $$ Hdc
  iunfold apply.chainResAny at Hres
  icases Hres with ⟨%info', Hres⟩
  ihave Hkv := apply.mPreRestK_auth _ _ _ _ _ _ _ _ _ $$ Hkv
  wp_apply HDelI $$ %r %rq %o %log %F %Pre %Q %Post %info' %γh [Htt Hkv Hres] as %resp %trace %err ⟨Hpost, Htrc, Htt⟩
  · iframe Htt
    iunfold apply.deletePre
    iframe #
    isplitr
    · ipureintro; exact Hk
    isplitl
    · iapply apply.mPreK_of_rest
      iframe
    iexists Tw; ipureintro; exact Hwt
  iapply HΦ
  iframe Htt
  isplitr [Htrc]
  rotate_left
  · iexact Htrc
  ihave #Hrl : apply.reqLeaseClass (GF := GF) E.authMode info (mvcc.leaseItemsOf (mvcc.stateAfter log)) rq $$ []
  · iapply apply.reqLeaseClass_noLease; simp [Hk.2.1]
  iapply apply.auth_pass_kvPostF E E.authOn c p (.ok bi) info info' rq log F _ Pre Post $$ Happ Hpost Hinfo Hrc Hrl

end proof

end EtcdGrove
end Perennial
