/-
Proof of `Spec/go_etcd_io/etcd/server/v3/config/ServerConfig__LeasePromoteExtensionOrDefault.lean`
(lease timing S5 stage B, #90, 2026-12-06). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__LeasePromoteExtensionOrDefault

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem config.ServerConfig.LeasePromoteExtensionOrDefault.wp_proof :
    config.ServerConfig.LeasePromoteExtensionOrDefault.spec (GF := GF) (hG := hG) := by
  intro c x
  wp_start as #Hx
  (try wp_auto)
  wp_if_destruct
  · (try wp_auto)
    unfold config.leaseD
    rw [if_pos (by word)]
    iapply HΦ
    itrivial
  · simp only [go_etcd_io.etcd.server.v3.config.DefaultLeasePromoteExtension]
    (try wp_auto)
    unfold config.leaseD
    rw [if_neg (by word)]
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial
