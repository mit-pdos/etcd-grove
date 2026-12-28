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

/-- `kv.Delete` for any spec registered for `DeleteRange` (`kv.Delete.specGE`): `kv.Do` of
`OpDelete` at the spec, the other two methods' specs unused (`doRunGen`'s delete case). -/
theorem kv.Delete.wp_proofGenericE
    (wp_OpDelete : OpDelete.spec (GF := GF) (hG := hG))
    (wp_Do : kv.Do.specG (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    kv.Delete.specGE (GF := GF) (hG := hG) := by
  replace wp_Do := kv.Do.specGP_of wp_Do
  intro api conn addr ci om cd key sl gs Sd Qd Ψd
  wp_start as ⟨Hlt, #Hkv, #Hom, #Hctx, #Hce, #Hopts, %Hnp, #Hrpc, Hrun, %Hsz⟩
  obtain ⟨Hnp, Ht⟩ := Hnp
  wp_auto
  wp_apply wp_OpDelete key sl gs $$ [] as %opv #Hat
  · iframe #; ipureintro; exact Hnp
  wp_apply wp_Do api conn addr ci om cd opv (opDeleteModel key gs) (fun _ _ _ _ => iprop(False))
      (fun _ => iprop(True)) (fun _ _ _ _ => iprop(False)) (fun _ => iprop(True)) Sd Qd (fun _ => iprop(True))
      (fun _ => iprop(True)) Ψd $$ [Hlt Hrun]
    as %r %err ⟨Hlt, Heo, Hout⟩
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
    isplitr
    · iintro %h; exact absurd rfl h
    unfold deleteCallOut
    ileft
    iframe Hm
    ipureintro; rfl
  · obtain ⟨Hne, Hce', Hnull⟩ := Herr
    icases Heo with (#Hci | ⟨-, -, Heo⟩)
    · -- `kv.Do`'s error is the context's: `ContextError` at its message keeps it a context error, or
      -- gives it a context message as its description (no handler's; as `kv.Get.wp_generic`)
      iunfold go_etcd_io.etcd.cache.v3.ctxErrIs at Hci
      icases Hci with ⟨%e0, %m0, %H0, #Hm0⟩
      ihave #HmC : go_etcd_io.etcd.cache.v3.descIs (GF := GF) err m0 $$ []
      · rw [H0.1]
        iapply (ctxErr_descIs e0 m0 (H0.1 ▸ Hce') H0.2.2) $$ Hm0
      wp_apply wp_ContextError ci cd err m0 $$ [$Hse $HmC] as %err' ⟨%Herr', #Hse', #Hclw, -, #Hback, -⟩
      · iframe #; ipureintro; exact fun _ => Hce'
      ihave #Hcl' := Hclw $$ Hcl
      iapply HΦ
      iframe Hlt
      isplitr
      · iintro %h
        icases Hback with (%hn | #hctx | #hm)
        · exact absurd ⟨e0, H0.1, H0.2.1, H0.2.2⟩ hn
        · iright
          iexact hctx
        · ileft
          iapply ifcErrOutA_notin
          unfold notHandlerErr go_etcd_io.etcd.cache.v3.notDescIn
          isplitr
          · ipureintro; exact h
          iexists m0
          iframe hm
          ipureintro; exact ctxErrMsg_not_handler H0.2.1
      unfold deleteCallOut
      iright
      iframe #
      ipureintro
      exact ⟨(Herr'.2 Hne).1, (Herr'.2 Hne).2, Hnull⟩
    · -- the description `ContextError` keeps is the attempt's (`ifcErrOutA`'s)
      ihave Heo1 := Heo $$ %(⟨Ht, Hne⟩)
      iunfold ifcErrOutA at Heo1
      icases Heo1 with ⟨%d, #Hd, Heo1⟩
      wp_apply wp_ContextError ci cd err d $$ [$Hse $Hd] as %err' ⟨%Herr', #Hse', #Hclw, #Hd', -⟩
      · iframe #; ipureintro; exact fun _ => Hce'
      ihave #Hcl' := Hclw $$ Hcl
      iapply HΦ
      iframe Hlt
      isplitl [Heo1]
      · iintro %h
        icases Hd' with (Hd' | #hctx)
        · icases Hd' with (%hd | #Hd2)
          · exact absurd hd Hne
          ileft
          iapply (ifcErrOutA_intro _ _ _ _ d) $$ Hd2 Heo1
        · iright
          iexact hctx
      unfold deleteCallOut
      iright
      iframe #
      ipureintro
      exact ⟨(Herr'.2 Hne).1, (Herr'.2 Hne).2, Hnull⟩

/-- `kv.Delete` for any spec registered for `DeleteRange` (`kv.Delete.specG`): `kv.Delete.wp_proofGenericE` at no
error outcome. -/
theorem kv.Delete.wp_proofGeneric
    (wp_OpDelete : OpDelete.spec (GF := GF) (hG := hG))
    (wp_Do : kv.Do.specG (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    kv.Delete.specG (GF := GF) (hG := hG) :=
  kv.Delete.specG_of (kv.Delete.wp_proofGenericE wp_OpDelete wp_Do wp_ContextError)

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
