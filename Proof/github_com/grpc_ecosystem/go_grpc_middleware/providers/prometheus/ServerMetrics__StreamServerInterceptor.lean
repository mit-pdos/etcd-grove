/-
Trust boundary: grpc-prometheus's `ServerMetrics.StreamServerInterceptor` (etcd-grove#94 N5: an `opaque` body, the axiom `implOk` over it, `ImplOk.lean`; see `Spec/github_com/grpc_ecosystem/go_grpc_middleware/providers/prometheus/ServerMetrics__StreamServerInterceptor.lean`).
-/
module

public import Proof.github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.ImplOkWitness
public import Spec.github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.ServerMetrics__StreamServerInterceptor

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

/-- `grpc_prometheus.ServerMetrics.StreamServerInterceptor.spec` from its trust-boundary axiom `grpc_prometheus.ServerMetrics.StreamServerInterceptor.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N5, 2026-12-15; until then this was the axiom). -/
theorem grpc_prometheus.ServerMetrics.StreamServerInterceptor.wp_proof [_root_.Perennial.context.Assumptions] : grpc_prometheus.ServerMetrics.StreamServerInterceptor.spec (GF := GF) (hG := hG) := by
  intro m
  wp_start as Hpre
  wp_apply (grpc_prometheus.ServerMetrics.StreamServerInterceptor.implOk m) $$ [$Hpre]
  iexact HΦ

end proof

end EtcdGrove
end Perennial
