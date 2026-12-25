/-
Proof of `Spec/go_etcd_io/etcd/client/v3/NewMaintenanceFromMaintenanceClient.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.NewMaintenanceFromMaintenanceClient
public import Spec.go_etcd_io.etcd.client.v3.Client__GetLogger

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

theorem NewMaintenanceFromMaintenanceClient.wp_proof
    (wp_GetLogger : Client.GetLogger.spec (GF := GF) (hG := hG)) :
    NewMaintenanceFromMaintenanceClient.spec (GF := GF) (hG := hG) := by
  intro remote c sl
  wp_start as ⟨%Hc, #Hco, #Hlg⟩
  wp_auto
  irename : (remote_ptr ↦ remote : IProp GF) => Hrem
  ipersist Hrem
  wp_func_lits
  wp_auto
  iStructNamed «$r0»
  ipersist remote
  ipersist dial
  simp only [decide_eq_false Hc]
  iapply wp_fupd
  wp_auto
  wp_apply wp_GetLogger c $$ [] as %lg #Hlg0
  · iframe #
  ipersist callOpts
  ipersist lg
  imodintro
  iapply HΦ
  iexists _
  isplitl []
  · ipureintro; rfl
  unfold maintenanceOver
  iexists _, lg
  iframe #
  iintro !> %ep %Ψ HΨ
  wp_auto
  iapply HΨ
  iintro !> %Ψ' HΨ'
  wp_auto
  iexact HΨ'

end proof

end EtcdGrove
end Perennial
