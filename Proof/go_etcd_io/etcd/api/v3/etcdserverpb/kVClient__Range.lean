/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/kVClient__Range.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVRest
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.kVClient__Range
public import Spec.google_golang_org.grpc.StaticMethod
public import Spec.google_golang_org.grpc.ClientConn__Invoke
public import Proof.go_etcd_io.etcd.client.v3.EtcdInvoke

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem kVClient.Range.wp_proof
    (wp_StaticMethod : grpc.StaticMethod.spec (GF := GF) (hG := hG))
    (wp_Invoke : grpc.ClientConn.Invoke.spec (GF := GF) (hG := hG))
    (wp_rcInvoke : routingClientConn.Invoke.spec (GF := GF) (hG := hG)) :
    kVClient.Range.spec (GF := GF) (hG := hG) := by
  intro kc conn addr Spec Q ctx om cd inp req k e opts vs Ψe
  wp_start as ⟨Hlt, #Hstub, #Hconn, #Hrpc, #Hom, #Hpre, #Hctx, Hin, #Hk, #He, #Hopts, #Hok, %Hsz⟩
  wp_auto
  wp_apply wp_StaticMethod as %sm ⟨#Hsm, %Hsms⟩
  wp_apply wp_slice_literal (V := GoInterface) [sm]
  isplitr
  · ipureintro; rfl
  iintro %sl_ptr ⟨Hsl, Hcap⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hsl $Hcap $Hopts] as %copts ⟨Hco, Hcocap, -⟩
  iunfold kvStubAt at Hstub
  icases Hstub with ⟨%rc, #Hstub, #Hra⟩
  wp_auto
  ipersist Hco
  ihave #Hs1 := callOptsOk_singleton sm $$ Hsm
  ihave #Hok2 := callOptsOk_app [sm] vs $$ [Hs1 Hok]
  · iframe #
  ihave Hsend : pbRangeRequest (GF := GF) |>.send inp (rangeReqOp req k e) $$ [Hin]
  · simp only [pbRangeRequest]
    iexists req, k, e
    iframe
    iframe #
    ipureintro; exact ⟨rfl, Hsz.1⟩
  ihave Hblank : pbRangeResponse (GF := GF) |>.blank «$r0_ptr» $$ [«$r0»]
  · simp only [pbRangeResponse]
    iexact «$r0»
  have hI := routedConn_InvokeMdE wp_rcInvoke wp_Invoke rc conn addr go!"/etcdserverpb.KV/Range" pbRangeRequestT pbRangeResponseT pbRangeRequestT_reg pbRangeResponseT_reg Spec (rangeReqOp req k e) Q Ψe ctx om cd inp «$r0_ptr» copts
    ([sm] ++ vs)
  simp only [pbRangeRequestT, pbRangeResponseT] at hI
  rw [show (pbRangeRequest (GF := GF)).ty = etcdserverpb.RangeRequest.ty from rfl,
    show (pbRangeResponse (GF := GF)).ty = etcdserverpb.RangeResponse.ty from rfl] at hI
  ihave Hpre' := reqPre_box conn _ addr ([sm] ++ vs) _ $$ Hpre
  wp_apply hI $$ [Hlt Hsend Hblank Hpre'] as %err ⟨Hlt, Hin', Hres⟩
  · iframe #
    iframe
    try (ipureintro; first | exact Hsz.2 | exact Hsz | exact (by decide : wireSlack < grpcMsgMax))
  icases Hin' with ⟨%req', %k', %e', Hin', -⟩
  icases Hres with (⟨%Herr, %m', Hm, Ho, Hq⟩ | ⟨%Herr, #Hse, #Hcl, Heo⟩)
  · subst Herr
    wp_auto
    iapply HΦ
    iframe Hlt
    iframe
    isplitl
    · unfold rangeCallOut
      ileft
      isplitl []
      · ipureintro; rfl
      iexists m'
      unfold rangeRespMsgO
      iframe
    · iintro %h; exact absurd rfl h
  · obtain ⟨Hne, Hce⟩ := Herr
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
      wp_auto
      iapply HΦ
      iframe Hlt
      isplitl [Hin']
      · iframe
      isplitr [Heo]
      · unfold rangeCallOut
        iright
        iframe #
        ipureintro
        exact ⟨Hne, Hce, rfl⟩
      · iintro -; iexact Heo

end proof

end EtcdGrove
end Perennial
