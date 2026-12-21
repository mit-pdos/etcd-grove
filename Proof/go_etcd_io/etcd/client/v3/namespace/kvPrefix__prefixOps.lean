/-
Proof of `Spec/go_etcd_io/etcd/client/v3/namespace/kvPrefix__prefixOps.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__prefixOps
public import Proof.go_etcd_io.etcd.client.v3.namespace.PfxOpsLoop

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.«namespace».Assumptions]

attribute [-instance] pure_wp_slice_for_range

theorem kvPrefix.prefixOps.wp_proof (wp_prefixOp : kvPrefix.prefixOp.spec (GF := GF) (hG := hG)) :
    kvPrefix.prefixOps.spec (GF := GF) (hG := hG) := by
  intro kv q sl ts
  exact prefixOps_wp_of (OpT.psizeL ts + 1) (fun kv q op t _ => wp_prefixOp kv q op t) kv q sl ts
    (Nat.lt_succ_self _)

end proof

end EtcdGrove
end Perennial
