/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/kVClient__Put.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVReplies

public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVRest
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.kVClient__Put
public import Spec.google_golang_org.grpc.StaticMethod
public import Spec.google_golang_org.grpc.ClientConn__Invoke
public import Proof.go_etcd_io.etcd.client.v3.EtcdInvoke
public import Proof.go_etcd_io.etcd.client.v3.KVIface
public import Proof.go_etcd_io.etcd.client.v3.KVIfaceU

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

theorem kVClient.Put.wp_proofFor (fwd : Bool)
    (wp_StaticMethod : grpc.StaticMethod.spec (GF := GF) (hG := hG))
    (wp_Invoke : grpc.ClientConn.Invoke.spec (GF := GF) (hG := hG))
    (hReq : grpcReqOk (pbPutRequestT (GF := GF))) (hRep : grpcRepOk (pbPutResponseT (GF := GF))) :
    kVClient.Put.specFor (GF := GF) (hG := hG) fwd := by
  intro kc conn addr Spec Q ctx om cd inp req k v opts vs Ψe
  wp_start as ⟨Hlt, #Hstub, #Hconn, #Hrpc, #Hom, Hpre, #Hctx, Hin, #Hk, #Hv, #Hopts, #Hok, %Hsz⟩
  wp_auto
  wp_apply wp_StaticMethod as %sm ⟨#Hsm, %Hsms⟩
  wp_apply wp_slice_literal (V := GoInterface) [sm]
  isplitr
  · ipureintro; rfl
  iintro %sl_ptr ⟨Hsl, Hcap⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hsl $Hcap $Hopts] as %copts ⟨Hco, Hcocap, -⟩
  iunfold kvStubAt at Hstub
  wp_auto
  ipersist Hco
  ihave #Hs1 := callOptsOk_singleton sm $$ Hsm
  ihave #Hok2 := callOptsOk_app [sm] vs $$ [Hs1 Hok]
  · iframe #
  imod pbPutRequestU_send_intro (GF := GF) inp req k v Hsz.1 Hsz.2 $$ [Hin] with Hsend
  · iframe Hin Hk Hv
  ihave Hblank := pbPutResponse_blank_intro (GF := GF) «$r0_ptr» $$ «$r0»
  have hI := etcdConn_InvokeMdO wp_Invoke conn addr go!"/etcdserverpb.KV/Put" pbPutRequestT pbPutResponseT hReq hRep Spec (putReqOp req k v) Q Ψe ctx om cd inp «$r0_ptr» copts
    ([sm] ++ vs)
  simp only [pbPutRequestT, pbPutResponseT] at hI
  rw [show (pbPutRequestU (GF := GF)).ty = etcdserverpb.PutRequest.ty from rfl,
    show (pbPutResponse (GF := GF)).ty = etcdserverpb.PutResponse.ty from rfl] at hI
  ihave Hpre := reqPre_scalar_app conn _ addr [sm] vs _ Hsms $$ Hpre
  wp_apply +noauto hI $$ [Hlt Hsend Hblank Hpre]
  · iframe #
    iframe
    ipureintro; exact Hsz.2
  iintro %err ⟨Hlt, Hin', Hres⟩
  ihave Hin' := pbPutRequestU_send_own inp _ $$ Hin'
  icases Hres with (⟨%Herr, %m', Hm, Ho, Hq⟩ | ⟨%Herr, #Hse, #Hcl, Heo⟩)
  · subst Herr
    imod pbPutResponse_recv_for (GF := GF) fwd «$r0_ptr» m' $$ [Hm Ho] with Hm
    · iframe
    wp_auto
    iapply HΦ
    iframe Hlt
    iframe
    isplitl
    · unfold putCallOutFor
      ileft
      isplitl []
      · ipureintro; rfl
      iexists m'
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
      · unfold putCallOutFor
        iright
        iframe #
        ipureintro
        exact ⟨Hne, Hce, rfl⟩
      · iintro -; iexact Heo

theorem kVClient.Put.wp_proof
    (wp_StaticMethod : grpc.StaticMethod.spec (GF := GF) (hG := hG))
    (wp_Invoke : grpc.ClientConn.Invoke.spec (GF := GF) (hG := hG))
    (hReq : grpcReqOk (pbPutRequestT (GF := GF))) (hRep : grpcRepOk (pbPutResponseT (GF := GF))) :
    kVClient.Put.spec (GF := GF) (hG := hG) :=
  kVClient.Put.wp_proofFor false wp_StaticMethod wp_Invoke hReq hRep

end proof

end EtcdGrove
end Perennial
