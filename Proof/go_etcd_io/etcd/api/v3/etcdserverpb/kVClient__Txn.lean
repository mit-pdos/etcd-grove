/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/kVClient__Txn.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVReplies

public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVRest
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.kVClient__Txn
public import Spec.google_golang_org.grpc.StaticMethod
public import Spec.google_golang_org.grpc.ClientConn__Invoke
public import Proof.go_etcd_io.etcd.client.v3.EtcdInvoke
public import Proof.go_etcd_io.etcd.client.v3.TxnIface
public import Proof.go_etcd_io.etcd.client.v3.TxnIfaceU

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

theorem kVClient.Txn.wp_proofFor (fwd : Bool)
    (wp_StaticMethod : grpc.StaticMethod.spec (GF := GF) (hG := hG))
    (wp_Invoke : grpc.ClientConn.Invoke.spec (GF := GF) (hG := hG))
    (hReq : grpcReqOk (pbTxnRequestT (GF := GF))) (hRep : grpcRepOk (pbTxnResponseT (GF := GF))) :
    kVClient.Txn.specFor (GF := GF) (hG := hG) fwd := by
  intro kc conn addr Spec Q ctx om cd inp req t opts vs Ψe
  wp_start as ⟨Hlt, #Hstub, #Hconn, #Hrpc, #Hom, Hpre, #Hctx, Hin, #Ht, #Hopts, #Hok, %Hsz⟩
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
  imod (pbTxnRequestU_send_intro (GF := GF) inp req t Hsz.1 Hsz.2.1 Hsz.2.2) $$ [Hin Ht] with Hsend
  · iframe Hin Ht
  ihave Hblank : pbTxnResponse (GF := GF) |>.blank «$r0_ptr» $$ [«$r0»]
  · simp only [pbTxnResponse]
    iexact «$r0»
  have hI := etcdConn_InvokeMdE wp_Invoke conn addr go!"/etcdserverpb.KV/Txn" pbTxnRequestT pbTxnResponseT hReq hRep Spec t Q Ψe ctx om cd inp «$r0_ptr» copts
    ([sm] ++ vs)
  rw [show (pbTxnRequestT (GF := GF)).ty = etcdserverpb.TxnRequest.ty from rfl,
    show (pbTxnResponseT (GF := GF)).ty = etcdserverpb.TxnResponse.ty from rfl] at hI
  ihave Hpre := reqPre_scalar_app conn _ addr [sm] vs _ Hsms $$ Hpre
  wp_apply hI $$ [Hlt Hsend Hblank Hpre] as %err ⟨Hlt, Hin', Hres⟩
  · iframe #
    iframe
    isplitl []
    · change Iris.ProofMode.Entails' _ (isGrpcRpcsMd (Req := pbTxnRequestU) (Rep := pbTxnResponse) addr _ Spec)
      iexact Hrpc
    try (ipureintro; first | exact Hsz.2.1 | exact Hsz | exact (by decide : wireSlack < grpcMsgMax))
  rw [← pbTxnRequestU_send]
  ihave Hin' := pbTxnRequestU_send_own inp _ $$ Hin'
  icases Hres with (⟨%Herr, %m', Hm, Ho, Hq⟩ | ⟨%Herr, #Hse, #Hcl, Heo⟩)
  · subst Herr
    imod pbTxnResponse_recv_for (GF := GF) fwd «$r0_ptr» m' $$ [Hm Ho] with Hm
    · simp only [pbTxnResponse]
      isplitl [Hm]
      · iexact Hm
      iexact Ho
    wp_auto
    iapply HΦ
    iframe Hlt
    iframe
    isplitl
    · unfold txnCallOutFor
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
      · unfold txnCallOutFor
        iright
        iframe #
        ipureintro
        exact ⟨Hne, Hce, rfl⟩
      · iintro -; iexact Heo

theorem kVClient.Txn.wp_proof
    (wp_StaticMethod : grpc.StaticMethod.spec (GF := GF) (hG := hG))
    (wp_Invoke : grpc.ClientConn.Invoke.spec (GF := GF) (hG := hG))
    (hReq : grpcReqOk (pbTxnRequestT (GF := GF))) (hRep : grpcRepOk (pbTxnResponseT (GF := GF))) :
    kVClient.Txn.spec (GF := GF) (hG := hG) :=
  kVClient.Txn.wp_proofFor false wp_StaticMethod wp_Invoke hReq hRep

end proof

end EtcdGrove
end Perennial
