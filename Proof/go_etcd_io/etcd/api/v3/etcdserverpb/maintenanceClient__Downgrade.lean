/- The generated Maintenance.Downgrade stub prefixes StaticMethod and invokes
its registered gRPC method on the supplied connection. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMsgSat
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.maintenanceClient__Downgrade
public import Spec.google_golang_org.grpc.StaticMethod
public import Spec.google_golang_org.grpc.ClientConn__Invoke
public import Proof.go_etcd_io.etcd.client.v3.EtcdInvoke

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb etcd_dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem maintenanceClient.Downgrade.wp_proof
    (hreq : grpcReqModelOf GF etcdserverpb.DowngradeRequest.ty = some (pbDowngradeRequestT (GF := GF)))
    (hrep : grpcRepModelOf GF etcdserverpb.DowngradeResponse.ty = some (pbDowngradeResponseT (GF := GF)))
    (wp_StaticMethod : grpc.StaticMethod.spec (GF := GF) (hG := hG))
    (wp_Invoke : grpc.ClientConn.Invoke.spec (GF := GF) (hG := hG)) :
    maintenanceClient.Downgrade.spec (GF := GF) (hG := hG) := by
  intro mc conn addr Spec Q ctx om cd inp req opts vs
  wp_start as ⟨Hlt, #Hstub, #Hconn, #Hrpc, #Hom, #Hpre, #Hctx, Hin, #Hopts, #Hok, %Hsz⟩
  wp_auto
  wp_apply wp_StaticMethod as %sm ⟨#Hsm, %Hsms⟩
  wp_apply wp_slice_literal (V := GoInterface) [sm]
  isplitr
  · ipureintro; rfl
  iintro %sl_ptr ⟨Hsl, Hcap⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hsl $Hcap $Hopts] as %copts ⟨Hco, Hcocap, -⟩
  iunfold maintenanceStubAt at Hstub
  wp_auto
  ipersist Hco
  ihave #Hs1 := callOptsOk_singleton sm $$ Hsm
  ihave #Hok2 := callOptsOk_app [sm] vs $$ [Hs1 Hok]
  · iframe #
  ihave Hsend : (pbDowngradeRequest (GF := GF)).send inp ⟨req.Action', req.Version', []⟩ $$ [Hin]
  · simp only [pbDowngradeRequest]
    iexists req
    iframe Hin
    ipureintro; simp [Hsz.1]
  ihave Hblank : (pbDowngradeResponse (GF := GF)).blank «$r0_ptr» $$ [«$r0»]
  · iExactEq «$r0»; rfl
  have hI := etcdConn_InvokeMd wp_Invoke conn addr go!"/etcdserverpb.Maintenance/Downgrade"
    pbDowngradeRequestT pbDowngradeResponseT hreq hrep Spec ⟨req.Action', req.Version', []⟩
    Q ctx om cd inp «$r0_ptr» copts ([sm] ++ vs)
  simp only [pbDowngradeRequestT, pbDowngradeResponseT] at hI
  rw [show (pbDowngradeRequest (GF := GF)).ty = etcdserverpb.DowngradeRequest.ty from rfl,
    show (pbDowngradeResponse (GF := GF)).ty = etcdserverpb.DowngradeResponse.ty from rfl] at hI
  ihave Hpre' := reqPre_box conn _ addr ([sm] ++ vs) _ $$ Hpre
  wp_apply +noauto hI $$ [Hlt Hsend Hblank Hpre']
  · iframe #
    iframe
    ipureintro; exact Hsz.2
  iintro %err ⟨Hlt, Hin', Hres⟩
  simp only [pbDowngradeRequest] at *
  icases Hin' with ⟨%req', Hin', -⟩
  icases Hres with (⟨%Herr, %m', Hm, -, Hq⟩ | ⟨%Herr, #Hse, -⟩)
  · subst Herr
    wp_auto
    iapply HΦ
    iframe Hlt
    isplitl [Hin']
    · iexists req'; iexact Hin'
    unfold downgradeCallOut
    ileft
    isplitl []
    · ipureintro; rfl
    iexists m'
    iframe Hq
    iExactEq Hm; rfl
  · obtain ⟨Hne, Hce⟩ := Herr
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
      wp_auto
      iapply HΦ
      iframe Hlt
      isplitl [Hin']
      · iexists req'; iexact Hin'
      unfold downgradeCallOut
      iright
      iframe Hse
      ipureintro
      exact ⟨Hne, Hce, rfl⟩

end proof

end EtcdGrove
end Perennial
