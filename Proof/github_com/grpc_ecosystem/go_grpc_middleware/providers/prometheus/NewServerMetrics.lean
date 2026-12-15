/-
Trust boundary: grpc-prometheus's `NewServerMetrics` (etcd-grove#94 N5: an `opaque` body, the axiom `implOk` over it, `ImplOk.lean`; see `Spec/github_com/grpc_ecosystem/go_grpc_middleware/providers/prometheus/NewServerMetrics.lean`).
-/
module

public import Proof.github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.ImplOk
public import Spec.github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.NewServerMetrics

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.Assumptions]

/-- `grpc_prometheus.NewServerMetrics.spec` from its trust-boundary axiom `grpc_prometheus.NewServerMetrics.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N5, 2026-12-15; until then this was the axiom). -/
theorem grpc_prometheus.NewServerMetrics.wp_proof : grpc_prometheus.NewServerMetrics.spec (GF := GF) (hG := hG) := by
  unfold grpc_prometheus.NewServerMetrics.spec
  simp only [func_unfold]
  exact grpc_prometheus.NewServerMetrics.implOk

end proof

end EtcdGrove
end Perennial
