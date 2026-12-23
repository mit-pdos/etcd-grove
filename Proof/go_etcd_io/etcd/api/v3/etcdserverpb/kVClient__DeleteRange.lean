/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/kVClient__DeleteRange.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVReplies

public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVRest
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.kVClient__DeleteRange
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

theorem kVClient.DeleteRange.wp_proofFor (fwd : Bool)
    (wp_StaticMethod : grpc.StaticMethod.spec (GF := GF) (hG := hG))
    (wp_Invoke : grpc.ClientConn.Invoke.spec (GF := GF) (hG := hG)) :
    kVClient.DeleteRange.specFor (GF := GF) (hG := hG) fwd := by
  intro kc conn addr Spec Q ctx om cd inp req k e opts vs
  wp_start as ⟨Hlt, #Hstub, #Hconn, #Hrpc, #Hom, Hpre, #Hctx, Hin, #Hk, #He, #Hopts, #Hok, %Hsz⟩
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
  imod pbDeleteRangeRequestU_send_intro (GF := GF) inp req k e Hsz.1 Hsz.2 $$ [Hin] with Hsend
  · iframe Hin Hk He
  ihave Hblank := pbDeleteRangeResponse_blank_intro (GF := GF) «$r0_ptr» $$ «$r0»
  have hI := etcdConn_InvokeMd wp_Invoke conn addr go!"/etcdserverpb.KV/DeleteRange" pbDeleteRangeRequestT pbDeleteRangeResponseT pbDeleteRangeRequestT_reg pbDeleteRangeResponseT_reg Spec (deleteReqOp req k e) Q ctx om cd inp «$r0_ptr» copts
    ([sm] ++ vs)
  simp only [pbDeleteRangeRequestT, pbDeleteRangeResponseT] at hI
  rw [show (pbDeleteRangeRequestU (GF := GF)).ty = etcdserverpb.DeleteRangeRequest.ty from rfl,
    show (pbDeleteRangeResponse (GF := GF)).ty = etcdserverpb.DeleteRangeResponse.ty from rfl] at hI
  ihave Hpre := reqPre_scalar_app conn _ addr [sm] vs _ Hsms $$ Hpre
  wp_apply +noauto hI $$ [Hlt Hsend Hblank Hpre]
  · iframe #
    iframe
    ipureintro; exact Hsz.2
  iintro %err ⟨Hlt, Hin', Hres⟩
  ihave Hin' := pbDeleteRangeRequestU_send_own inp _ $$ Hin'
  icases Hres with (⟨%Herr, %m', Hm, Ho, Hq⟩ | ⟨%Herr, #Hse⟩)
  · subst Herr
    imod pbDeleteRangeResponse_recv_for (GF := GF) fwd «$r0_ptr» m' $$ [Hm Ho] with Hm
    · iframe
    wp_auto
    iapply HΦ
    iframe Hlt
    iframe
    unfold deleteCallOutFor
    ileft
    isplitl []
    · ipureintro; rfl
    iexists m'
    iframe
  · obtain ⟨Hne, Hce⟩ := Herr
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
      wp_auto
      iapply HΦ
      iframe Hlt
      iframe
      unfold deleteCallOutFor
      iright
      iframe #
      ipureintro
      exact ⟨Hne, Hce, rfl⟩

theorem kVClient.DeleteRange.wp_proof
    (wp_StaticMethod : grpc.StaticMethod.spec (GF := GF) (hG := hG))
    (wp_Invoke : grpc.ClientConn.Invoke.spec (GF := GF) (hG := hG)) :
    kVClient.DeleteRange.spec (GF := GF) (hG := hG) :=
  kVClient.DeleteRange.wp_proofFor false wp_StaticMethod wp_Invoke

end proof

end EtcdGrove
end Perennial
