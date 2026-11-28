/-
Proof of `Spec/go_etcd_io/etcd/client/v3/kv__GetO.lean`: `kv.Get.wp_proof` without its
`rangeCallOut_persist` step (K8-25). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.kv__GetO
public import Spec.go_etcd_io.etcd.client.v3.kv__Do
public import Proof.go_etcd_io.etcd.client.v3.OpGetRes
public import Spec.go_etcd_io.etcd.client.v3.ContextError
public import Proof.go_etcd_io.etcd.client.v3.KVMembers

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem kv.Get.wp_proofO
    (wp_NewOp : NewOp.spec (GF := GF) (hG := hG))
    (wp_Do : kv.Do.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    kv.Get.specO (GF := GF) (hG := hG) := by
  intro api γ dup ci cd key sl gs R Q
  wp_start as ⟨Hlt, #Hkv, #Hctx, #Hce, #Hopts, HR, #Hsn, %Hnp, #Hrun, %Hsz⟩
  obtain ⟨Hnp, Ht⟩ := Hnp
  wp_auto
  wp_apply (opGet_res wp_NewOp key sl gs R) $$ [$HR] as %opv ⟨#Hat, HR⟩
  · iframe #; ipureintro; exact Hnp
  wp_apply wp_Do api γ dup ci cd opv (opGetModel key gs) Q $$ [Hlt]
    as %r %err ⟨Hlt, Hout⟩
  · iframe #
    iframe Hlt
    isplitl []; rotate_left
    · ipureintro; exact Hsz
    unfold doRunOk
    ileft
    iframe #
    ipureintro; exact Ht
  ihave Hout' : rangeCallOut (rangeStOk (rangeWireOf (opGetModel key gs)) Q) r.get' err
      $$ [Hout]
  · have Heq : doOut (opGetModel key gs) (putStOk γ (putWireOf (opGetModel key gs)) Q)
        (rangeStOk (rangeWireOf (opGetModel key gs)) Q)
        (delStOk (deleteWireOf (opGetModel key gs)) Q) r err =
        rangeCallOut (rangeStOk (rangeWireOf (opGetModel key gs)) Q) r.get' err := by
      unfold doOut; rw [Ht]; simp only [↓reduceIte]
    rw [← Heq]; iexact Hout
  iunfold rangeCallOut at Hout'
  icases Hout' with (⟨%Herr, Hm⟩ | ⟨%Herr, #Hse, #Hcl⟩)
  · subst Herr
    ihave #Hse0 := go_etcd_io.etcd.cache.v3.statusErrOk_nil (GF := GF)
    ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse0
    wp_apply wp_ContextError ci cd GoInterface.nil mC $$ [$Hse0 $HmC] as %err' ⟨%Herr', -, -⟩
    · iframe #; ipureintro; exact fun h => (h rfl).elim
    obtain ⟨H1, -⟩ := Herr'
    rw [H1 rfl]
    iapply HΦ
    iframe Hlt
    iframe HR
    ileft
    isplitl []
    · ipureintro; rfl
    iunfold rangeStOk at Hm
    icases Hm with ⟨%m, Hm, %σ, HQ, %Hs⟩
    iexists m, σ
    iframe Hm HQ
    ipureintro; exact Hs
  · obtain ⟨Hne, Hce', Hnull⟩ := Herr
    ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
    wp_apply wp_ContextError ci cd err mC $$ [$Hse $HmC] as %err' ⟨%Herr', #Hse', #Hclw, -⟩
    · iframe #; ipureintro; exact fun _ => Hce'
    ihave #Hcl' := Hclw $$ Hcl
    iapply HΦ
    iframe Hlt
    iframe HR
    iright
    isplitl []
    · ipureintro; exact ⟨(Herr'.2 Hne).1, Hnull⟩
    unfold kvErr
    iframe #
    ipureintro; exact (Herr'.2 Hne).2

end proof

end EtcdGrove
end Perennial
