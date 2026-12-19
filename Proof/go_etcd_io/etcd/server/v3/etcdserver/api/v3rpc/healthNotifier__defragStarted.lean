module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.healthNotifier__defragStarted
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.healthNotifier__stopServe

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem v3rpc.healthNotifier.defragStarted.wp_proof
    (hServe : v3rpc.healthNotifier.stopServe.spec (GF := GF) (hG := hG)) :
    v3rpc.healthNotifier.defragStarted.spec (GF := GF) (hG := hG) := by
  intro hc hs lg b
  wp_start as ⟨#Hhs, #Hh, #Hlg, #Hlgn, #Hb⟩
  cases b <;> wp_auto
  · iapply HΦ; itrivial
  wp_apply (hServe hc hs lg _)
  · iframe #
  iapply HΦ
  itrivial

end proof
end EtcdGrove
end Perennial
