/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/leaseClient__LeaseRevoke.lean` (item 1, the client
lease). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.PerTypeLease
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.leaseClient__LeaseRevoke
public import Spec.google_golang_org.grpc.StaticMethod
public import Spec.google_golang_org.grpc.ClientConn__Invoke
public import Proof.go_etcd_io.etcd.client.v3.EtcdInvoke
public import Proof.go_etcd_io.etcd.client.v3.LeaseIface
public import Proof.go_etcd_io.etcd.client.v3.LeaseIfaceU

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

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

theorem leaseClient.LeaseRevoke.wp_proof
    (wp_StaticMethod : grpc.StaticMethod.spec (GF := GF) (hG := hG))
    (wp_Invoke : grpc.ClientConn.Invoke.spec (GF := GF) (hG := hG))
    (hReq : grpcReqOk (pbLeaseRevokeRequestT (GF := GF))) (hRep : grpcRepOk (pbLeaseRevokeResponseT (GF := GF))) :
    leaseClient.LeaseRevoke.spec (GF := GF) (hG := hG) := by
  intro lc conn addr Spec Q ctx om cd inp req opts vs
  wp_start as ⟨Hlt, #Hstub, #Hconn, #Hrpc, #Hom, #Hpre, #Hctx, Hin, #Hopts, #Hok, %Hsz⟩
  wp_auto
  wp_apply wp_StaticMethod as %sm ⟨#Hsm, %Hsms⟩
  wp_apply wp_slice_literal (V := GoInterface) [sm]
  isplitr
  · ipureintro; rfl
  iintro %sl_ptr ⟨Hsl, Hcap⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hsl $Hcap $Hopts] as %copts ⟨Hco, Hcocap, -⟩
  iunfold leaseStubAt at Hstub
  wp_auto
  ipersist Hco
  ihave #Hs1 := callOptsOk_singleton sm $$ Hsm
  ihave #Hok2 := callOptsOk_app [sm] vs $$ [Hs1 Hok]
  · iframe #
  imod pbLeaseRevokeRequestU_send_intro (GF := GF) inp req Hsz $$ Hin with Hsend
  ihave Hblank := pbLeaseRevokeResponse_blank_intro (GF := GF) «$r0_ptr» $$ «$r0»
  have hI := etcdConn_InvokeMd wp_Invoke conn addr go!"/etcdserverpb.Lease/LeaseRevoke" pbLeaseRevokeRequestT
    pbLeaseRevokeResponseT hReq hRep Spec req.ID' Q ctx om cd inp «$r0_ptr» copts ([sm] ++ vs)
  simp only [pbLeaseRevokeRequestT, pbLeaseRevokeResponseT] at hI
  rw [show (pbLeaseRevokeRequestU (GF := GF)).ty = etcdserverpb.LeaseRevokeRequest.ty from rfl,
    show (pbLeaseRevokeResponse (GF := GF)).ty = etcdserverpb.LeaseRevokeResponse.ty from rfl] at hI
  ihave Hpre' := reqPre_box conn _ addr ([sm] ++ vs) _ $$ Hpre
  wp_apply +noauto hI $$ [Hlt Hsend Hblank Hpre']
  · iframe #
    iframe
    ipureintro; exact (pbLeaseRevokeRequestU_wireLen (GF := GF) _) ▸ (by decide : wireSlack < grpcMsgMax)
  iintro %err ⟨Hlt, Hin', Hres⟩
  ihave Hin' := pbLeaseRevokeRequestU_send_own inp _ $$ Hin'
  icases Hres with (⟨%Herr, %m', Hm, Ho, Hq⟩ | ⟨%Herr, #Hse, -⟩)
  · subst Herr
    imod pbLeaseRevokeResponse_recv_view (GF := GF) «$r0_ptr» m' $$ [Hm Ho] with Hm
    · iframe
    wp_auto
    iapply HΦ
    iframe Hlt
    iframe
    unfold leaseRevokeCallOut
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
      unfold leaseRevokeCallOut
      iright
      iframe #
      ipureintro
      exact ⟨Hne, Hce, rfl⟩

end proof

end EtcdGrove
end Perennial
