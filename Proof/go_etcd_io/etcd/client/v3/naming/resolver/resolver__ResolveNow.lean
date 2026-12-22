/-
Proof of `Spec/go_etcd_io/etcd/client/v3/naming/resolver/resolver__ResolveNow.lean` (#102 item 7, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.naming.resolver.resolver__ResolveNow

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace naming

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.client.v3.naming go_etcd_io.etcd.api.v3
  go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.resolver.Assumptions]

theorem resolver.ResolveNow.wp_proof : resolver.ResolveNow.spec (GF := GF) (hG := hG) := by
  intro r o
  wp_start as -
  wp_auto
  iapply HΦ
  itrivial

end proof

end naming
end EtcdGrove
end Perennial
