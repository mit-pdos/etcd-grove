/-
Proof of `Spec/go_etcd_io/etcd/client/v3/naming/endpoints/NewManager.lean` (#102 item 7, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.NewManager

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace naming

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.client.v3.naming go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.endpoints.Assumptions]

theorem NewManager.wp_proof : NewManager.spec (GF := GF) (hG := hG) := by
  intro cl target hcl ht
  wp_start as -
  iapply wp_fupd
  wp_auto
  simp only [decide_eq_false hcl]
  wp_auto
  simp only [decide_eq_false ht]
  wp_auto
  iStructNamed «$r0»
  ipersist client
  ipersist target
  imodintro
  iapply HΦ
  iunfold isEM
  iframe #

end proof

end naming
end EtcdGrove
end Perennial
