/-
Proof of `Spec/go_etcd_io/etcd/server/v3/proxy/grpcproxy/adapter/MaintenanceServerToMaintenanceClient.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.adapter.MaintenanceServerToMaintenanceClient

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.proxy.grpcproxy Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.proxy.grpcproxy.adapter.Assumptions]

theorem adapter.MaintenanceServerToMaintenanceClient.wp_proof : adapter.MaintenanceServerToMaintenanceClient.spec (GF := GF) (hG := hG) := by
  intro srv
  wp_start as -
  iapply wp_fupd
  wp_auto
  wp_alloc p as Hp
  wp_auto
  iStructNamedPrefix Hp "f"
  ipersist fmts
  imodintro
  iapply HΦ
  iexists p
  iframe #
  ipureintro; rfl

end proof

end EtcdGrove
end Perennial
