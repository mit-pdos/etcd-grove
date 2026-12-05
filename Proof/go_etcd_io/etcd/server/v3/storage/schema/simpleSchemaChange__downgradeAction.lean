/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/simpleSchemaChange__downgradeAction.lean` (b1-schema, 2026-12-04). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.simpleSchemaChange__downgradeAction

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.storage.schema

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

theorem schema.simpleSchemaChange.downgradeAction.wp_proof :
    schema.simpleSchemaChange.downgradeAction.spec (GF := GF) (hG := hG) := by
  intro c
  wp_start
  (try wp_auto)
  iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
