/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/kVClient__Compact.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVReplies

public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVRest
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.kVClient__Compact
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

theorem kVClient.Compact.wp_proofFor (fwd : Bool)
    (wp_StaticMethod : grpc.StaticMethod.spec (GF := GF) (hG := hG))
    (wp_Invoke : grpc.ClientConn.Invoke.spec (GF := GF) (hG := hG))
    (hReq : grpcReqOk (pbCompactionRequestT (GF := GF))) (hRep : grpcRepOk (pbCompactionResponseT (GF := GF))) :
    kVClient.Compact.specFor (GF := GF) (hG := hG) fwd := by
  intro kc conn addr Spec Q ctx om cd inp req opts vs Ψe
  wp_start as ⟨Hlt, #Hstub, #Hconn, #Hrpc, #Hom, Hpre, #Hctx, Hin, #Hopts, #Hok, %Hsz⟩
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
  imod pbCompactionRequestU_send_intro (GF := GF) inp req Hsz $$ Hin with Hsend
  ihave Hblank := pbCompactionResponse_blank_intro (GF := GF) «$r0_ptr» $$ «$r0»
  have hI := etcdConn_InvokeMdO wp_Invoke conn addr go!"/etcdserverpb.KV/Compact" pbCompactionRequestT pbCompactionResponseT hReq hRep Spec ⟨req.Revision', req.Physical'⟩ Q Ψe ctx om cd inp «$r0_ptr» copts
    ([sm] ++ vs)
  simp only [pbCompactionRequestT, pbCompactionResponseT] at hI
  rw [show (pbCompactionRequestU (GF := GF)).ty = etcdserverpb.CompactionRequest.ty from rfl,
    show (pbCompactionResponse (GF := GF)).ty = etcdserverpb.CompactionResponse.ty from rfl] at hI
  ihave Hpre := reqPre_scalar_app conn _ addr [sm] vs _ Hsms $$ Hpre
  wp_apply +noauto hI $$ [Hlt Hsend Hblank Hpre]
  · iframe #
    iframe
    ipureintro; rw [pbCompactionRequestU_wireLen]; decide
  iintro %err ⟨Hlt, Hin', Hres⟩
  ihave Hin' := pbCompactionRequestU_send_own inp _ $$ Hin'
  icases Hres with (⟨%Herr, %m', Hm, Ho, Hq⟩ | ⟨%Herr, #Hse, #Hcl, Heo⟩)
  · subst Herr
    imod pbCompactionResponse_recv_for (GF := GF) fwd «$r0_ptr» m' $$ [Hm Ho] with Hm
    · iframe
    wp_auto
    iapply HΦ
    iframe Hlt
    iframe
    isplitl
    · unfold compactCallOutFor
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
      · unfold compactCallOutFor
        iright
        iframe #
        ipureintro
        exact ⟨Hne, Hce, rfl⟩
      · iintro -; iexact Heo

theorem kVClient.Compact.wp_proof
    (wp_StaticMethod : grpc.StaticMethod.spec (GF := GF) (hG := hG))
    (wp_Invoke : grpc.ClientConn.Invoke.spec (GF := GF) (hG := hG))
    (hReq : grpcReqOk (pbCompactionRequestT (GF := GF))) (hRep : grpcRepOk (pbCompactionResponseT (GF := GF))) :
    kVClient.Compact.spec (GF := GF) (hG := hG) :=
  kVClient.Compact.wp_proofFor false wp_StaticMethod wp_Invoke hReq hRep

end proof

end EtcdGrove
end Perennial
