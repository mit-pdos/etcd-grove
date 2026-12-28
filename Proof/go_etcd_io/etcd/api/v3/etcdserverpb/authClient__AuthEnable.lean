/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/authClient__AuthEnable.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuth
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.authClient__AuthEnable
public import Spec.google_golang_org.grpc.StaticMethod
public import Spec.google_golang_org.grpc.ClientConn__Invoke
public import Proof.go_etcd_io.etcd.client.v3.EtcdInvoke
public import Proof.go_etcd_io.etcd.client.v3.AuthIface
public import Proof.go_etcd_io.etcd.client.v3.InvRefund
public import Proof.go_etcd_io.etcd.client.v3.AuthIfaceU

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

theorem etcdserverpb.authClient.AuthEnable.wp_proof
    (wp_StaticMethod : grpc.StaticMethod.spec (GF := GF) (hG := hG))
    (wp_Invoke : grpc.ClientConn.Invoke.spec (GF := GF) (hG := hG))
    (hReq : grpcReqOk (pbAuthEnableRequestT (GF := GF))) (hRep : grpcRepOk (pbAuthEnableResponseT (GF := GF))) :
    etcdserverpb.authClient.AuthEnable.spec (GF := GF) (hG := hG) := by
  intro ac conn addr Spec Q ctx om cd inp m opts vs
  wp_start as ⟨Hlt, #Hstub, #Hconn, #Hrpc, #Hom, Hpre, #Hctx, Hsend, #Hopts, #Hok⟩
  wp_auto
  wp_apply wp_StaticMethod as %sm ⟨#Hsm, %Hsms⟩
  wp_apply wp_slice_literal (V := GoInterface) [sm]
  isplitr
  · ipureintro; rfl
  iintro %sl_ptr ⟨Hsl, Hcap⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hsl $Hcap $Hopts] as %copts ⟨Hco, Hcocap, -⟩
  iunfold authStubAt at Hstub
  wp_auto
  ipersist Hco
  ihave #Hs1 := callOptsOk_singleton sm $$ Hsm
  ihave #Hok2 := callOptsOk_app [sm] vs $$ [Hs1 Hok]
  · iframe #
  ihave Hblank := pbAuthEnableResponse_blank_intro (GF := GF) «$r0_ptr» $$ «$r0»
  have hI := etcdConn_InvokeMdA wp_Invoke conn addr go!"/etcdserverpb.Auth/AuthEnable" pbAuthEnableRequestT pbAuthEnableResponseT hReq hRep Spec m Q ctx om cd inp «$r0_ptr» copts
    ([sm] ++ vs)
  simp only [pbAuthEnableRequestT, pbAuthEnableResponseT] at hI
  rw [show (pbAuthEnableRequestU (GF := GF)).ty = etcdserverpb.AuthEnableRequest.ty from rfl,
    show (pbAuthEnableResponse (GF := GF)).ty = etcdserverpb.AuthEnableResponse.ty from rfl] at hI
  ihave Hpre' := adminReqPre_scalar_app (GF := GF) [sm] vs _ Hsms $$ Hpre
  wp_apply +noauto hI $$ [Hlt Hsend Hblank Hpre']
  · iframe #
    iframe
    ipureintro; exact (pbAuthEnableRequestU_wireLen (GF := GF) _) ▸ (by decide : wireSlack < grpcMsgMax)
  iintro %err ⟨Hlt, Hin', Hres⟩
  icases Hres with (⟨%Herr, %m', -, -, Hq⟩ | ⟨%Herr, #Hse⟩)
  · subst Herr
    wp_auto
    iapply HΦ
    iframe Hlt
    isplitl [Hin']
    · iexact Hin'
    unfold authCallOut
    ileft
    iframe
    ipureintro; rfl
  · obtain ⟨Hne, Hce⟩ := Herr
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
      wp_auto
      iapply HΦ
      iframe Hlt
      isplitl [Hin']
      · iexact Hin'
      unfold authCallOut
      iright
      iframe #
      ipureintro
      exact ⟨Hne, Hce, rfl⟩

end proof

end EtcdGrove
end Perennial
