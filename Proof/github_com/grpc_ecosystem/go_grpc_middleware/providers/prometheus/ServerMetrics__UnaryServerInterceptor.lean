/-
Trust boundary: grpc-prometheus's `ServerMetrics.UnaryServerInterceptor` (etcd-grove#94 N5: an `opaque` body, the axiom `implOk` over it, `ImplOk.lean`; see `Spec/github_com/grpc_ecosystem/go_grpc_middleware/providers/prometheus/ServerMetrics__UnaryServerInterceptor.lean`).
-/
module

public import Proof.github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.ImplOk
public import Spec.github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.ServerMetrics__UnaryServerInterceptor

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

/-- `grpc_prometheus.ServerMetrics.UnaryServerInterceptor.spec` from its trust-boundary axiom `grpc_prometheus.ServerMetrics.UnaryServerInterceptor.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N5, 2026-12-15; until then this was the axiom), its pass-through contract
(`srvInterceptorPass`, etcd-grove#94 pinE 2026-12-16) giving the spec's two (`srvInterceptorPass_ok`/`_nr`). -/
theorem grpc_prometheus.ServerMetrics.UnaryServerInterceptor.wp_proof : grpc_prometheus.ServerMetrics.UnaryServerInterceptor.spec (GF := GF) (hG := hG) := by
  intro m
  wp_start as Hpre
  wp_apply (grpc_prometheus.ServerMetrics.UnaryServerInterceptor.implOk m) $$ [$Hpre] as %ic ⟨#Hp, %Hid⟩
  iapply HΦ
  isplitr
  · imodintro
    iintro %Q
    iapply srvInterceptorPass_ok $$ Hp
  isplitr
  · imodintro
    iintro %Q
    iapply srvInterceptorPass_nr $$ Hp
  ipureintro; exact Hid

end proof

end EtcdGrove
end Perennial
