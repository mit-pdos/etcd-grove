/-
Proof of `Spec/go_etcd_io/etcd/client/v3/kv__Get.lean` and `kv__GetO.lean` (one proof, `kv.Get.wp_proofO`;
`kv.Get.wp_proof` is its corollary). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.kv__Get
public import Spec.go_etcd_io.etcd.client.v3.kv__GetO
public import Spec.go_etcd_io.etcd.client.v3.kv__Do
public import Proof.go_etcd_io.etcd.client.v3.KVDoPlain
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

/-- Preserve the context error message for callers that must classify failed reads. -/
abbrev kv.Get.specGC : Prop :=
  ∀ (api conn : Loc) (addr : List GoString) (ci : GoInterfaceOk)
    (om : GrpcMd) (cd : context.ContextDesc (IProp GF)) (key : GoString) (sl : GoSlice)
    (gs : List (OpFull → OpFull)) (R : IProp GF)
    (Sr : GrpcSpecMd (GF := GF) pbRangeRequest pbRangeResponse) (Qr : RangeRespM → IProp GF)
    (Ψr : GoString → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (kvObjAtC api conn addr ∗
      metadata.outMD ci om ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ optsAtRes sl gs R ∗ R ∗
      sortNamesIf (opGetModel key gs).base.sortSet ∗
      ⌜¬ opGetPanics gs ∧ (opGetModel key gs).t = W64 1⌝ ∗
      isGrpcRpcsMd addr go!"/etcdserverpb.KV/Range" Sr ∗
      □ ▷ attemptPre conn om Sr (rangeWireOf (opGetModel key gs)) Qr Ψr ∗
      ⌜opSizeOk (opGetModel key gs)⌝) }}
    (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Get")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((⌜err ≠ GoInterface.nil ∧ sortValid (opGetModel key gs) = true⌝ -∗
        (ifcErrOutA go!"/etcdserverpb.KV/Range" addr Ψr err ∨
          go_etcd_io.etcd.cache.v3.ctxErrIs err)) ∗
      R ∗ rangeCallOut Qr resp err) }}

/-- `kv.Get` for any spec registered for `Range` (`kv.Get.specGC`): `OpGet`, then `kv.Do` at the
spec, the other two methods' specs unused (`doRunGen`'s range case). -/
theorem kv.Get.wp_proofGenericCtx
    (wp_NewOp : NewOp.spec (GF := GF) (hG := hG))
    (wp_Do : kv.Do.specG (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    kv.Get.specGC (GF := GF) (hG := hG) := by
  replace wp_Do := kv.Do.specGP_of wp_Do
  intro api conn addr ci om cd key sl gs R Sr Qr Ψr
  wp_start as ⟨Hlt, #Hkv, #Hom, #Hctx, #Hce, #Hopts, HR, #Hsn, %Hnp, #Hrpc, #Hrun, %Hsz⟩
  obtain ⟨Hnp, Ht⟩ := Hnp
  wp_auto
  wp_apply (OpGet.wp_proofRes wp_NewOp key sl gs R) $$ [$HR] as %opv ⟨#Hat, HR⟩
  · iframe #; ipureintro; exact Hnp
  wp_apply wp_Do api conn addr ci om cd opv (opGetModel key gs) (fun _ _ _ _ => iprop(False))
      (fun _ => iprop(True)) Sr Qr (fun _ _ _ _ => iprop(False)) (fun _ => iprop(True)) Ψr
      (fun _ => iprop(True)) $$ [Hlt]
    as %r %err ⟨Hlt, Heo, Hout⟩
  · iframe #
    iframe Hlt
    isplitl []; rotate_left
    · ipureintro; exact Hsz
    unfold doRunGen
    ileft
    iframe #
    ipureintro; exact Ht
  ihave Hout' : rangeCallOut Qr r.get' err
      $$ [Hout]
  · iapply (doOut_get Ht); iexact Hout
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
    isplitr
    · iintro %h; exact absurd rfl h.1
    iframe HR
    unfold rangeCallOut
    ileft
    iframe
    ipureintro; rfl
  · obtain ⟨Hne, Hce', Hnull⟩ := Herr
    icases Heo with (#Hci | ⟨Heo, -⟩)
    · -- (incomingof Part B) `kv.Do`'s error is the context's: `ContextError` at its message keeps it a
      -- context error, or gives it a context message as its description (no handler's)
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
        · iright; iexact hctx
        · ileft
          iapply ifcErrOutA_notin
          unfold notHandlerErr go_etcd_io.etcd.cache.v3.notDescIn
          isplitr
          · ipureintro; exact h.1
          iexists m0
          iframe hm
          ipureintro; exact ctxErrMsg_not_handler H0.2.1
      iframe HR
      unfold rangeCallOut
      iright
      iframe #
      ipureintro
      exact ⟨(Herr'.2 Hne).1, (Herr'.2 Hne).2, Hnull⟩
    · -- (errdesc stage 2b) the description `ContextError` keeps is fixed at its call: the attempt's
      -- (`ifcErrOutA`'s), for a valid sort option; any other, for an invalid one
      cases hsv : sortValid (opGetModel key gs)
      · ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
        wp_apply wp_ContextError ci cd err mC $$ [$Hse $HmC] as %err' ⟨%Herr', #Hse', #Hclw, -, -⟩
        · iframe #; ipureintro; exact fun _ => Hce'
        ihave #Hcl' := Hclw $$ Hcl
        iapply HΦ
        iframe Hlt
        isplitr
        · iintro %h; exact absurd h.2 (by simp)
        iframe HR
        unfold rangeCallOut
        iright
        iframe #
        ipureintro
        exact ⟨(Herr'.2 Hne).1, (Herr'.2 Hne).2, Hnull⟩
      ihave Heo1 := Heo $$ %(⟨Ht, Hne, rfl⟩)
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
        · iright; iexact hctx
      iframe HR
      unfold rangeCallOut
      iright
      iframe #
      ipureintro
      exact ⟨(Herr'.2 Hne).1, (Herr'.2 Hne).2, Hnull⟩


/-- `kv.Get` for any spec registered for `Range` (`kv.Get.specG`): `OpGet`, then `kv.Do` at the
spec, the other two methods' specs unused (`doRunGen`'s range case). -/
theorem kv.Get.wp_generic
    (wp_NewOp : NewOp.spec (GF := GF) (hG := hG))
    (wp_Do : kv.Do.specG (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    kv.Get.specG (GF := GF) (hG := hG) := by
  intro api conn addr ci om cd key sl gs R Sr Qr Ψr
  iintro %Φ H HΦ
  iapply (kv.Get.wp_proofGenericCtx wp_NewOp wp_Do wp_ContextError api conn addr ci om cd key sl gs
    R Sr Qr Ψr) $$ H
  inext
  iintro %resp %err ⟨Hlt, Heo, HR, Ho⟩
  iapply HΦ
  iframe Hlt HR Ho
  iintro %he
  ihave H := Heo $$ %he
  icases H with (H | #H)
  · ileft; iexact H
  iright
  iunfold go_etcd_io.etcd.cache.v3.ctxErrIs at H
  icases H with ⟨%e, %m, %h, -⟩
  ipureintro; exact ⟨e, h.1, h.2.2⟩

/-- `kv.Get` on a `*kv` of the members (`kv.Get.specM`, D44): `kv.Get.wp_generic` at the members'
plain spec at every metadata (`GrpcSpec.md (kvRangeSpec ms)`; `kvRegs_rpcRange`, `rangeSpec_of`). -/
theorem kv.Get.wp_members
    (wp_Get : kv.Get.specG (GF := GF) (hG := hG)) :
    kv.Get.specM (GF := GF) (hG := hG) := by
  intro api ms ci cd key sl gs R c F Q
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hctx, #Hce, #Hopts, HR, #Hsn, %Hnp, #Hk, #Hrun, %Hsz⟩ HΦ
  ihave #HctxO := ctxOk_outgoingC ci cd $$ Hctx
  iunfold metadata.outgoingCtxOkC at HctxO
  icases HctxO with ⟨%om, #Hom⟩
  iunfold isKV at Hkv
  icases Hkv with ⟨#Hobj, #Hregs⟩
  icases (kvObjAt_conn api (ms.map SrvAt.addr)).1 $$ Hobj with ⟨%conn, #Hobj⟩
  iapply (wp_Get api conn (ms.map SrvAt.addr) ci om cd key sl gs R (kvRangeSpecE ms)
    (rangeAns ms c F (rangeWireOf (opGetModel key gs)) Q)
    (rangeErrΨ ms c F (rangeWireOf (opGetModel key gs)) Q)) $$ [Hlt HR]
  · iframe #
    iframe Hlt HR
    isplitl []
    · ipureintro; exact Hnp
    isplitl []
    · iapply (kvRegs_rpcRangeE ms) $$ Hregs
    isplitl []; rotate_left
    · ipureintro; exact Hsz
    imodintro
    inext
    unfold attemptPre
    iintro %md -
    iapply (rangeSpecE_of ms c F (rangeWireOf (opGetModel key gs)) Q md)
    iframe Hk Hrun
  inext
  iintro %resp %err ⟨Hlt, Heo, HR, Hout⟩
  iapply HΦ
  iframe Hlt
  iframe HR Hout
  iintro %hs
  unfold rangeErrOut
  iintro %h #Hnr
  ihave Heo' := Heo $$ %(And.intro h hs)
  icases Heo' with (Heo' | %hctx)
  · ileft
    ihave Heo' := ifcErrOutA_out $$ Heo'
    iapply (rangeErrΨ_of_ifc ms c F _ Q err) $$ Hnr
    iexact Heo'
  · iright; ipureintro; exact hctx

/-- **The one proof of `kv.Get`** (K8-25, K8-58): the reply's message owned (`kv.Get.specO`, what `kv.Do.spec`
gives); `kv.Get.spec` is its corollary (`kv.Get.spec_of_specO`, below). -/
theorem kv.Get.wp_proofO
    (wp_NewOp : NewOp.spec (GF := GF) (hG := hG))
    (wp_Do : kv.Do.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    kv.Get.specO (GF := GF) (hG := hG) := by
  replace wp_Do := kv.Do.specP_of wp_Do
  intro api γ wl dup ci cd key sl gs R Q
  wp_start as ⟨Hlt, #HkvW, #Hctx, #Hce, #Hopts, HR, #Hsn, %Hnp, #Hrun, %Hsz⟩
  obtain ⟨Hnp, Ht⟩ := Hnp
  wp_auto
  wp_apply (OpGet.wp_proofRes wp_NewOp key sl gs R) $$ [$HR] as %opv ⟨#Hat, HR⟩
  · iframe #; ipureintro; exact Hnp
  wp_apply wp_Do api γ wl dup ci cd opv (opGetModel key gs) Q $$ [Hlt]
    as %r %err ⟨Hlt, -, Hout⟩
  · iframe #
    iframe Hlt
    isplitl []; rotate_left
    · ipureintro; exact Hsz
    unfold doRunOk
    ileft
    iframe #
    ipureintro; exact Ht
  ihave Hout' : rangeCallOut (rangeStOk γ (rangeWireOf (opGetModel key gs)) Q) r.get' err
      $$ [Hout]
  · iapply (doOut_get Ht); iexact Hout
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

/-- `kv.Get.spec`: `kv.Get.wp_proofO` through `kv.Get.spec_of_specO` (the reply's message persisted). -/
theorem kv.Get.wp_proof
    (wp_NewOp : NewOp.spec (GF := GF) (hG := hG))
    (wp_Do : kv.Do.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    kv.Get.spec (GF := GF) (hG := hG) :=
  kv.Get.spec_of_specO (kv.Get.wp_proofO wp_NewOp wp_Do wp_ContextError)

end proof

end EtcdGrove
end Perennial
