/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/authClient__UserList.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuthQuery
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.authClient__UserList
public import Spec.google_golang_org.grpc.StaticMethod
public import Spec.google_golang_org.grpc.ClientConn__Invoke
public import Proof.go_etcd_io.etcd.client.v3.EtcdInvoke
public import Proof.go_etcd_io.etcd.client.v3.AuthIfaceQuery
public import Proof.go_etcd_io.etcd.client.v3.InvRefund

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

theorem etcdserverpb.authClient.UserList.wp_proof
    (wp_StaticMethod : grpc.StaticMethod.spec (GF := GF) (hG := hG))
    (wp_Invoke : grpc.ClientConn.Invoke.spec (GF := GF) (hG := hG))
    (hReq : grpcReqOk (pbAuthUserListRequestT (GF := GF))) (hRep : grpcRepOk (pbAuthUserListResponseT (GF := GF))) :
    etcdserverpb.authClient.UserList.spec (GF := GF) (hG := hG) := by
  intro ac conn addr Spec Q ctx om cd inp m opts vs
  wp_start as ⟨Hlt, #Hstub, #Hconn, #Hrpc, #Hom, #Hpre, #Hctx, Hsend, #Hopts, #Hok, %Hsz⟩
  wp_auto
  wp_apply wp_StaticMethod as %sm ⟨#Hsm, -⟩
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
  ihave Hblank := pbAuthUserListResponse_blank_intro (GF := GF) «$r0_ptr» $$ «$r0»
  have hI := etcdConn_InvokeMdA wp_Invoke conn addr go!"/etcdserverpb.Auth/UserList" pbAuthUserListRequestT pbAuthUserListResponseT hReq hRep Spec m Q ctx om cd inp «$r0_ptr» copts
    ([sm] ++ vs)
  simp only [pbAuthUserListRequestT, pbAuthUserListResponseT] at hI
  rw [show (pbAuthUserListRequest (GF := GF)).ty = etcdserverpb.AuthUserListRequest.ty from rfl,
    show (pbAuthUserListResponse (GF := GF)).ty = etcdserverpb.AuthUserListResponse.ty from rfl] at hI
  ihave Hpre' := adminReqPre_box (GF := GF) ([sm] ++ vs) _ $$ Hpre
  wp_apply +noauto hI $$ [Hlt Hsend Hblank Hpre']
  · iframe #
    iframe
    ipureintro; exact Hsz
  iintro %err ⟨Hlt, Hin', Hres⟩
  icases Hres with (⟨%Herr, %m', #Hrecv, -, Hq⟩ | ⟨%Herr, #Hse⟩)
  · subst Herr
    wp_auto
    iapply HΦ
    iframe Hlt
    isplitl [Hin']
    · iexact Hin'
    unfold authReadOut
    ileft
    isplitr
    · ipureintro; rfl
    iexists m'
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
      unfold authReadOut
      iright
      iframe #
      ipureintro
      exact ⟨Hne, Hce, rfl⟩

end proof

end EtcdGrove
end Perennial
