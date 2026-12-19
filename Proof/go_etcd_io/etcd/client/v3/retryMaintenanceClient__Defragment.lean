module

public import Spec.go_etcd_io.etcd.client.v3.retryMaintenanceClient__Defragment
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.maintenanceClient__Defragment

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

theorem retryMaintenanceClient.Defragment.wp_proof
    (wp_stub : maintenanceClient.Defragment.spec (GF := GF) (hG := hG)) :
    retryMaintenanceClient.Defragment.spec (GF := GF) (hG := hG) := by
  intro rmc conn addr Spec Q ctx om cd inp req opts vs
  wp_start as ⟨Hlt, #Hrmc, #Hconn, #Hrpc, #Hom, #Hpre, #Hctx, Hin, #Hopts, #Hok, %Hsz⟩
  iunfold retryMaintenanceAt at Hrmc
  icases Hrmc with ⟨%mc, #Hmc, #Hcc⟩
  ihave #Hstub : maintenanceStubAt mc conn $$ []
  · iunfold maintenanceStubAt; iexact Hcc
  wp_auto
  wp_apply wp_stub mc conn addr Spec Q ctx om cd inp req opts vs $$ [Hlt Hin] as %resp %err Hres
  · iframe #
    iframe
    try (ipureintro; exact Hsz)
  iapply HΦ
  iexact Hres

end proof

end EtcdGrove
end Perennial
