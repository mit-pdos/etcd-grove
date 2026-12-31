/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/version/NewManager.lean` (#102 item 10, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.NewManager

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.version.Assumptions]

theorem version.NewManager.wp_proof :
    version.NewManager.spec (GF := GF) (hG := hG) := by
  intro lg sv
  wp_start as -
  iapply wp_fupd
  wp_auto
  ipersist «$r0»
  imodintro
  iapply HΦ
  iunfold version.isManager
  iexists lg
  iframe «$r0»

end proof

end EtcdGrove
end Perennial
