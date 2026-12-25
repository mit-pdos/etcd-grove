/-
Proof of `Spec/go_etcd_io/etcd/client/v3/NewClusterFromClusterClient.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.NewClusterFromClusterClient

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

theorem NewClusterFromClusterClient.wp_proof : NewClusterFromClusterClient.spec (GF := GF) (hG := hG) := by
  intro remote c sl
  wp_start as ⟨%Hc, #Hco⟩
  wp_auto
  iStructNamed «$r0»
  ipersist remote
  simp only [decide_eq_false Hc]
  iapply wp_fupd
  wp_auto
  ipersist callOpts
  imodintro
  iapply HΦ
  iexists _
  isplitl []
  · ipureintro; rfl
  unfold clusterOver
  iframe #

end proof

end EtcdGrove
end Perennial
