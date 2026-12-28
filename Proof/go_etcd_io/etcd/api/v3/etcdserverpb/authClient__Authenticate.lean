/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/authClient__Authenticate.lean` (the auth plan's
C1). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuth
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.authClient__Authenticate
public import Spec.google_golang_org.grpc.StaticMethod
public import Spec.google_golang_org.grpc.ClientConn__Invoke
public import Proof.go_etcd_io.etcd.client.v3.EtcdInvoke
public import Proof.go_etcd_io.etcd.client.v3.AuthIface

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

theorem etcdserverpb.authClient.Authenticate.wp_proof
    (wp_StaticMethod : grpc.StaticMethod.spec (GF := GF) (hG := hG))
    (wp_Invoke : grpc.ClientConn.Invoke.spec (GF := GF) (hG := hG))
    (hReq : grpcReqOk (pbAuthenticateRequestT (GF := GF))) (hRep : grpcRepOk (pbAuthenticateResponseT (GF := GF))) :
    etcdserverpb.authClient.Authenticate.spec (GF := GF) (hG := hG) := by
  intro ac conn addr Spec Q Ψe ctx cd inp m opts vs
  wp_start as ⟨Hlt, #Hstub, #Hconn, #Hrpc, #Hpre, #Hctx, Hsend, #Hopts, #Hok, %Hsz⟩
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
  ihave Hblank := pbAuthenticateResponse_blank_intro (GF := GF) «$r0_ptr» $$ «$r0»
  ihave #HctxO := ctxOk_outgoingC ctx cd $$ Hctx
  iunfold metadata.outgoingCtxOkC at HctxO
  icases HctxO with ⟨%om, #Hom⟩
  have hI := etcdConn_InvokeMdO wp_Invoke conn addr go!"/etcdserverpb.Auth/Authenticate" pbAuthenticateRequestT pbAuthenticateResponseT hReq hRep Spec m Q Ψe ctx om cd inp «$r0_ptr» copts
    ([sm] ++ vs)
  simp only [pbAuthenticateRequestT, pbAuthenticateResponseT] at hI
  rw [show (pbAuthenticateRequestU (GF := GF)).ty = etcdserverpb.AuthenticateRequest.ty from rfl,
    show (pbAuthenticateResponse (GF := GF)).ty = etcdserverpb.AuthenticateResponse.ty from rfl] at hI
  ihave Hpre' : reqPre (GF := GF) conn go!"/etcdserverpb.Auth/Authenticate" addr ([sm] ++ vs)
      (attemptPre conn om Spec m Q Ψe) $$ []
  · iapply reqPre_box
    unfold attemptPre
    iintro !> !> %md -
    iapply Hpre
  iunfold authnMethod at Hrpc
  wp_apply +noauto hI $$ [Hlt Hsend Hblank Hpre']
  · iframe #
    iframe
    ipureintro; exact Hsz
  iintro %err ⟨Hlt, Hin', Hres⟩
  icases Hres with (⟨%Herr, %t, Hrecv, -, Hq⟩ | ⟨%Herr, #Hse, #Hcl, Ho⟩)
  · subst Herr
    wp_auto
    iapply HΦ
    iframe Hlt
    isplitl [Hin']
    · iexact Hin'
    unfold authnCallOutE
    ileft
    isplitr
    · ipureintro; rfl
    iexists t
    iframe Hq
    iexact Hrecv
  · obtain ⟨Hne, Hce⟩ := Herr
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
      wp_auto
      iapply HΦ
      iframe Hlt
      isplitl [Hin']
      · iexact Hin'
      unfold authnCallOutE
      iright
      iframe #
      isplitr
      · ipureintro
        exact ⟨Hne, Hce, rfl⟩
      iapply ifcErrOutA_direct $$ Ho


end proof

end EtcdGrove
end Perennial
