/-
Proof of `Spec/go_etcd_io/etcd/client/v3/naming/endpoints/NewAddUpdateOpts.lean` (#102 item 7, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.NewAddUpdateOpts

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

theorem NewAddUpdateOpts.wp_proof : NewAddUpdateOpts.spec (GF := GF) (hG := hG) := by
  intro key addr osl gs
  wp_start as #Hopts
  iapply wp_fupd
  wp_auto
  ipersist «$r0»
  imodintro
  iapply HΦ
  iapply (isUp_intro _ _ osl
    { Update' := { Op' := W8 0, Key' := key, Endpoint' := { Addr' := addr, Metadata' := GoInterface.nil } }, Opts' := osl } rfl)
  iframe #

end proof

end naming
end EtcdGrove
end Perennial
