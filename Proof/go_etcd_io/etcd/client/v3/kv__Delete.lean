/-
Proof of `Spec/go_etcd_io/etcd/client/v3/kv__Delete.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.kv__DeleteO
public import Spec.go_etcd_io.etcd.client.v3.kv__Do
public import Proof.go_etcd_io.etcd.client.v3.KVDoPlain
public import Spec.go_etcd_io.etcd.client.v3.OpDelete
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

/-- `kv.Delete` for any spec registered for `DeleteRange` (`kv.Delete.specG`): `kv.Do` of
`OpDelete` at the spec, the other two methods' specs unused (`doRunGen`'s delete case). -/
theorem kv.Delete.wp_proofGeneric
    (wp_OpDelete : OpDelete.spec (GF := GF) (hG := hG))
    (wp_Do : kv.Do.specG (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    kv.Delete.specG (GF := GF) (hG := hG) := by
  replace wp_Do := kv.Do.specGP_of wp_Do
  intro api conn addr ci om cd key sl gs Sd Qd
  wp_start as ⟨Hlt, #Hkv, #Hom, #Hctx, #Hce, #Hopts, %Hnp, #Hrpc, Hrun, %Hsz⟩
  obtain ⟨Hnp, Ht⟩ := Hnp
  wp_auto
  wp_apply wp_OpDelete key sl gs $$ [] as %opv #Hat
  · iframe #; ipureintro; exact Hnp
  wp_apply wp_Do api conn addr ci om cd opv (opDeleteModel key gs) (fun _ _ _ _ => iprop(False))
      (fun _ => iprop(True)) (fun _ _ _ _ => iprop(False)) (fun _ => iprop(True)) Sd Qd (fun _ => iprop(True))
      (fun _ => iprop(True)) $$ [Hlt Hrun]
    as %r %err ⟨Hlt, -, Hout⟩
  · iframe #
    iframe Hlt
    isplitl [Hrun]; rotate_left
    · ipureintro; exact Hsz
    unfold doRunGen
    iright
    iright
    iframe # Hrun
    ipureintro; exact Ht
  ihave Hout' : deleteCallOut Qd r.del' err
      $$ [Hout]
  · iapply (doOut_del Ht); iexact Hout
  iunfold deleteCallOut at Hout'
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
    unfold deleteCallOut
    ileft
    iframe Hm
    ipureintro; rfl
  · obtain ⟨Hne, Hce', Hnull⟩ := Herr
    ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
    wp_apply wp_ContextError ci cd err mC $$ [$Hse $HmC] as %err' ⟨%Herr', #Hse', #Hclw, -⟩
    · iframe #; ipureintro; exact fun _ => Hce'
    ihave #Hcl' := Hclw $$ Hcl
    iapply HΦ
    iframe Hlt
    unfold deleteCallOut
    iright
    iframe #
    ipureintro
    exact ⟨(Herr'.2 Hne).1, (Herr'.2 Hne).2, Hnull⟩


/-- `kv.Delete` on a `*kv` of the members (`kv.Delete.specM`, D44): `kv.Delete.wp_proofGeneric` at the
members' plain spec at every metadata (`GrpcSpec.md (kvDeleteSpec ms)`; `kvRegs_rpcDelete`,
`deleteSpec_of`). -/
theorem kv.Delete.wp_members
    (wp_Delete : kv.Delete.specG (GF := GF) (hG := hG)) :
    kv.Delete.specM (GF := GF) (hG := hG) := by
  intro api ms ci cd key sl gs Q F
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hctx, #Hce, #Hopts, %Hnp, #HF, Hrun, %Hsz⟩ HΦ
  ihave #HctxO := ctxOk_outgoingC ci cd $$ Hctx
  iunfold metadata.outgoingCtxOkC at HctxO
  icases HctxO with ⟨%om, #Hom⟩
  obtain ⟨Hnp, Ht⟩ := Hnp
  iunfold isKV at Hkv
  icases Hkv with ⟨#Hobj, #Hregs⟩
  icases (kvObjAt_conn api (ms.map SrvAt.addr)).1 $$ Hobj with ⟨%conn, #Hobj⟩
  iapply (wp_Delete api conn (ms.map SrvAt.addr) ci om cd key sl gs (GrpcSpec.md (kvDeleteSpec ms))
    (delAns ms F (deleteWireOf (opDeleteModel key gs)) Q)) $$ [Hlt Hrun] HΦ
  iframe #
  iframe Hlt
  isplitl []
  · ipureintro; exact ⟨Hnp, Ht⟩
  isplitl []
  · iapply (isGrpcRpcs_md _ _ _).1; iapply (kvRegs_rpcDelete ms) $$ Hregs
  isplitl [Hrun]; rotate_left
  · ipureintro; exact Hsz
  iapply (kvReqPre_wand api (ms.map SrvAt.addr) (floorsAt ms F) _ _
    ((deleteSpec_of ms F (deleteWireOf (opDeleteModel key gs)) Q).trans
      (attemptPre_md conn om (kvDeleteSpec ms) _ _)))
  iframe HF Hrun

/-- **The one proof of `kv.Delete`** (#100): the reply's key-values' `Key` fields owned (`kv.Delete.specO`);
`kv.Delete.spec` is its corollary (`kv.Delete.wp_proof`, below). -/
theorem kv.Delete.wp_proofO
    (wp_OpDelete : OpDelete.spec (GF := GF) (hG := hG))
    (wp_Do : kv.Do.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    kv.Delete.specO (GF := GF) (hG := hG) := by
  replace wp_Do := kv.Do.specP_of wp_Do
  intro api γ wl dup ci cd key sl gs Q
  wp_start as ⟨Hlt, #Hkv, #Hctx, #Hce, #Hopts, %Hnp, Hrun, %Hsz⟩
  obtain ⟨Hnp, Ht, Hw⟩ := Hnp
  wp_auto
  wp_apply wp_OpDelete key sl gs $$ [] as %opv #Hat
  · iframe #; ipureintro; exact Hnp
  wp_apply wp_Do api γ wl dup ci cd opv (opDeleteModel key gs) Q $$ [Hlt Hrun]
    as %r %err ⟨Hlt, -, Hout⟩
  · iframe #
    iframe Hlt
    isplitl [Hrun]; rotate_left
    · ipureintro; exact Hsz
    unfold doRunOk
    iright
    iright
    iframe # Hrun
    ipureintro; exact ⟨Ht, Hw⟩
  ihave Hout' : deleteCallOut (delStOk (deleteWireOf (opDeleteModel key gs)) Q) r.del' err
      $$ [Hout]
  · iapply (doOut_del Ht); iexact Hout
  iunfold deleteCallOut at Hout'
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
    iapply deleteCallOut_st
    unfold deleteCallOut
    ileft
    iframe Hm
    ipureintro; rfl
  · obtain ⟨Hne, Hce', Hnull⟩ := Herr
    ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
    wp_apply wp_ContextError ci cd err mC $$ [$Hse $HmC] as %err' ⟨%Herr', #Hse', #Hclw, -⟩
    · iframe #; ipureintro; exact fun _ => Hce'
    ihave #Hcl' := Hclw $$ Hcl
    iapply HΦ
    iframe Hlt
    iapply deleteCallOut_st
    unfold deleteCallOut
    iright
    iframe #
    ipureintro
    exact ⟨(Herr'.2 Hne).1, (Herr'.2 Hne).2, Hnull⟩

/-- `kv.Delete.spec`: `kv.Delete.wp_proofO` through `kv.Delete.spec_of_specO` (the reply persisted). -/
theorem kv.Delete.wp_proof
    (wp_OpDelete : OpDelete.spec (GF := GF) (hG := hG))
    (wp_Do : kv.Do.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    kv.Delete.spec (GF := GF) (hG := hG) :=
  kv.Delete.spec_of_specO (kv.Delete.wp_proofO wp_OpDelete wp_Do wp_ContextError)

end proof

end EtcdGrove
end Perennial
