/-
Proof of `Spec/go_etcd_io/etcd/client/v3/kv__Put.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.kv__PutO
public import Spec.go_etcd_io.etcd.client.v3.kv__Do
public import Proof.go_etcd_io.etcd.client.v3.KVDoPlain
public import Spec.go_etcd_io.etcd.client.v3.OpPut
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

/-- `kv.Put` for any spec registered for `Put` (`kv.Put.specG`): `kv.Do` of `OpPut` at the spec,
the other two methods' specs unused (`doRunGen`'s put case). -/
theorem kv.Put.wp_proofGeneric
    (wp_OpPut : OpPut.spec (GF := GF) (hG := hG))
    (wp_Do : kv.Do.specG (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    kv.Put.specG (GF := GF) (hG := hG) := by
  replace wp_Do := kv.Do.specGP_of wp_Do
  intro api conn addr ci om cd key val sl gs Sp Qp Ψp
  wp_start as ⟨Hlt, #Hkv, #Hom, #Hctx, #Hce, #Hopts, %Hnp, #Hrpc, Hrun, %Hsz⟩
  obtain ⟨Hnp, Ht⟩ := Hnp
  wp_auto
  wp_apply wp_OpPut key val sl gs $$ [] as %opv #Hat
  · iframe #; ipureintro; exact Hnp
  wp_apply wp_Do api conn addr ci om cd opv (opPutModel key val gs) Sp Qp (fun _ _ _ _ => iprop(False))
      (fun _ => iprop(True)) (fun _ _ _ _ => iprop(False)) (fun _ => iprop(True)) (fun _ => iprop(True))
      Ψp (fun _ => iprop(True)) $$ [Hlt Hrun]
    as %r %err ⟨Hlt, Heo, Hout⟩
  · iframe #
    iframe Hlt
    isplitl [Hrun]; rotate_left
    · ipureintro; exact Hsz
    unfold doRunGen
    iright
    ileft
    iframe # Hrun
    ipureintro; exact Ht
  ihave Hout' : putCallOut Qp r.put' err $$ [Hout]
  · iapply (doOut_put Ht); iexact Hout
  iunfold putCallOut at Hout'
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
    unfold putCallOut
    ileft
    iframe
    ipureintro; rfl
  · obtain ⟨Hne, Hce', Hnull⟩ := Herr
    icases Heo with (#Hci | ⟨-, Heo, -⟩)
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
      unfold putCallOut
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
      unfold putCallOut
      iright
      iframe #
      ipureintro
      exact ⟨(Herr'.2 Hne).1, (Herr'.2 Hne).2, Hnull⟩


/-- `kv.Put` on a `*kv` of the members (`kv.Put.specM`, D44): `kv.Put.wp_proofGeneric` at the members'
plain spec at every metadata (`GrpcSpec.md (kvPutSpec ms)`), registered by `isKV`'s registrations
(`kvRegs_rpcPut`) and met by the caller's side (`putSpec_of`). -/
theorem kv.Put.wp_members
    (wp_Put : kv.Put.specG (GF := GF) (hG := hG)) :
    kv.Put.specM (GF := GF) (hG := hG) := by
  intro api ms ci cd key val sl gs Q F
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hctx, #Hce, #Hopts, %Hnp, #HF, Hrun, %Hsz⟩ HΦ
  ihave #HctxO := ctxOk_outgoingC ci cd $$ Hctx
  iunfold metadata.outgoingCtxOkC at HctxO
  icases HctxO with ⟨%om, #Hom⟩
  obtain ⟨Hnp, Ht, Hl⟩ := Hnp
  iunfold isKV at Hkv
  icases Hkv with ⟨#Hobj, #Hregs⟩
  icases (kvObjAt_conn api (ms.map SrvAt.addr)).1 $$ Hobj with ⟨%conn, #Hobj⟩
  iapply (wp_Put api conn (ms.map SrvAt.addr) ci om cd key val sl gs (GrpcSpec.md (kvPutSpec ms))
    (putAns ms F (putWireOf (opPutModel key val gs)) Q) (fun _ => iprop(True))) $$ [Hlt Hrun]
  · iframe #
    iframe Hlt
    isplitl []
    · ipureintro; exact ⟨Hnp, Ht⟩
    isplitl []
    · iapply (isGrpcRpcs_md _ _ _).1; iapply (kvRegs_rpcPut ms) $$ Hregs
    isplitl [Hrun]; rotate_left
    · ipureintro; exact Hsz
    iapply (kvReqPre_wand api (ms.map SrvAt.addr) (floorsAt ms F) _ _
      ((putSpec_of ms F (putWireOf (opPutModel key val gs)) Q Hl).trans
        (attemptPre_md conn om (kvPutSpec ms) _ _)))
    iframe HF Hrun
  inext
  iintro %resp %err ⟨Hlt, -, Hout⟩
  iapply HΦ
  iframe Hlt Hout

/-- **The one proof of `kv.Put`** (#100): the reply's key-values' `Key` fields owned (`kv.Put.specO`);
`kv.Put.spec` is its corollary (`kv.Put.wp_proof`, below). -/
theorem kv.Put.wp_proofO
    (wp_OpPut : OpPut.spec (GF := GF) (hG := hG))
    (wp_Do : kv.Do.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    kv.Put.specO (GF := GF) (hG := hG) := by
  replace wp_Do := kv.Do.specP_of wp_Do
  intro api γ wl dup ci cd key val sl gs Q
  wp_start as ⟨Hlt, #Hkv, #Hctx, #Hce, #Hopts, %Hnp, Hrun, %Hsz⟩
  obtain ⟨Hnp, Ht, Hl, Hw⟩ := Hnp
  wp_auto
  wp_apply wp_OpPut key val sl gs $$ [] as %opv #Hat
  · iframe #; ipureintro; exact Hnp
  wp_apply wp_Do api γ wl dup ci cd opv (opPutModel key val gs) Q $$ [Hlt Hrun]
    as %r %err ⟨Hlt, Heo, Hout⟩
  · iframe #
    iframe Hlt
    isplitl [Hrun]; rotate_left
    · ipureintro; exact Hsz
    unfold doRunOk
    iright
    ileft
    iframe # Hrun
    ipureintro; exact ⟨Ht, Hl, Hw⟩
  ihave Hout' : putCallOut (putStOk γ (putWireOf (opPutModel key val gs)) Q) r.put' err $$ [Hout]
  · iapply (doOut_put Ht); iexact Hout
  iunfold putCallOut at Hout'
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
    ileft
    isplitr
    · ipureintro; rfl
    icases Hm with ⟨%m, Hm, Hs⟩
    iunfold putStOk at Hs
    icases Hs with ⟨%σ, HQ, %Hs, #Hrv⟩
    iexists m, σ
    iframe Hm HQ Hrv
    ipureintro; exact Hs
  · obtain ⟨Hne, Hce', Hnull⟩ := Herr
    -- (kvscw, #84) the error's description, with the refusal outcome `kv.Do` gives at it (none if the
    -- error is the context's, whose description is no handler's, or if the client may resend)
    ihave ⟨%d, #Hd, W⟩ : iprop(∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗
        (⌜dup = false⌝ -∗
          ⌜d ≠ go_etcd_io.etcd.cache.v3.dupKeyDesc ∧ d ≠ go_etcd_io.etcd.cache.v3.tooManyOpsDesc⌝ ∗
          (⌜d = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ -∗
          ∃ σ : KVState, Q σ ∗ ⌜putRefusedAt (putWireOf (opPutModel key val gs)) σ⌝))) $$ [Heo]
    · icases Heo with (#Hci | Heo)
      · ihave ⟨%m, #Hm, %hm⟩ := ctxErrIs_descOut err Hce' $$ Hci
        iexists m
        iframe Hm
        iintro -
        isplitr
        · ipureintro
          constructor <;> (intro he; subst he)
          · exact hm dupKeyDesc_mem_handlerDescs
          · exact hm tooManyOpsDesc_mem_handlerDescs
        iintro %he
        subst he
        exact absurd keyNotFoundDesc_mem_handlerDescs hm
      · cases dup
        · ihave ⟨%d, #Hd, W⟩ := Heo $$ %(⟨Ht, rfl, Hne⟩)
          iexists d
          iframe Hd
          iintro -
          iexact W
        · ihave ⟨%d, #Hd⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
          iexists d
          iframe Hd
          iintro %h
          simp at h
    wp_apply wp_ContextError ci cd err d $$ [$Hse $Hd] as %err' ⟨%Herr', #Hse', #Hclw, #Hd', -⟩
    · iframe #; ipureintro; exact fun _ => Hce'
    ihave #Hcl' := Hclw $$ Hcl
    iapply HΦ
    iframe Hlt
    iright
    isplitr
    · ipureintro; exact ⟨(Herr'.2 Hne).1, Hnull⟩
    isplitr
    · unfold kvErr
      iframe #
      ipureintro; exact (Herr'.2 Hne).2
    iintro %hdup
    icases Hd' with (Hd' | #hctx)
    · icases Hd' with (%hn | #Hd2)
      · exact absurd hn Hne
      iexists d
      iframe Hd2
      iapply W $$ %hdup
    · ihave ⟨%m, #Hm, %hm⟩ := ctxErrIs_descOut err' (Herr'.2 Hne).2 $$ hctx
      iexists m
      iframe Hm
      isplitr
      · ipureintro
        constructor <;> (intro he; subst he)
        · exact hm dupKeyDesc_mem_handlerDescs
        · exact hm tooManyOpsDesc_mem_handlerDescs
      iintro %he
      subst he
      exact absurd keyNotFoundDesc_mem_handlerDescs hm

/-- `kv.Put.spec`: `kv.Put.wp_proofO` through `kv.Put.spec_of_specO` (the reply persisted). -/
theorem kv.Put.wp_proof
    (wp_OpPut : OpPut.spec (GF := GF) (hG := hG))
    (wp_Do : kv.Do.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    kv.Put.spec (GF := GF) (hG := hG) :=
  kv.Put.spec_of_specO (kv.Put.wp_proofO wp_OpPut wp_Do wp_ContextError)

end proof

end EtcdGrove
end Perennial
