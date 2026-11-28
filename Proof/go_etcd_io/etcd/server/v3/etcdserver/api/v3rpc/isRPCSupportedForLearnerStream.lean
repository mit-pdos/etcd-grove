/-
Proof of the spec of the same name (pr-nocrash etcd#22675). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.isRPCSupportedForLearnerStream

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem v3rpc.isRPCSupportedForLearnerStream.wp_proof :
    v3rpc.isRPCSupportedForLearnerStream.spec (GF := GF) (hG := hG) := by
  intro m
  wp_start as -
  wp_auto
  all_goals (try wp_if_destruct)
  all_goals (try wp_auto)
  all_goals (try wp_if_destruct)
  all_goals (try wp_auto)
  all_goals (try wp_if_destruct)
  all_goals (try wp_auto)
  all_goals (iapply HΦ; itrivial)

end proof

end EtcdGrove
end Perennial
