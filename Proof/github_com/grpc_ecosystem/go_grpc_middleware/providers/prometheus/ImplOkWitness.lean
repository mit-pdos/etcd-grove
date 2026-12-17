/-
**Witnesses of grpc-prometheus's `implOk` axioms** (etcd-grove#94 N5, 2026-12-15): `X.implSpec` of a concrete
model body, proved in every semantics instance with Lean's three axioms only, so that reading the opaque
`X.impl` as the model turns the axiom into a theorem (coordinator-E 7742304004, 7742502006).
- `InitializeMetrics`: the model returns at once; the post gives back the server being built, as the real
  method does (`GetServiceInfo` only reads it; `preRegisterMethod` touches only the metrics' vectors).
- `StreamServerInterceptor`: the model returns the interceptor `func(srv, ss, info, handler) { return
  handler(srv, ss) }`, the real one without its counting (`interceptors.StreamServerInterceptor` hands the
  handler a `monitoredServerStream` over `ss`, which the spec's `cd'` allows; here `ss` itself, `cd' = cd`).
`NewServerMetrics` and `UnaryServerInterceptor` have none (`notes/axiom-review/pinN5-grpc-prometheus.md`):
their posts name opaque predicates (`promSrvMetrics`, `□` of an `opaque`; `promUnaryIc`, an `opaque` `Prop`) that no
model can produce. (etcd-grove#94 pinS mw, 2026-12-16) The two witnesses rested on the `axiom` predicates their
statements name, `promSrvMetrics` and `grpcProtoCodec` (through `grpcSrvNew`), so the pin gate rejected them;
both are now `opaque`-based (`InvGrpcProm.lean`, `InvGrpcServer.lean`) and the witnesses rest on Lean's three
axioms only.
-/
module

public import Proof.github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `InitializeMetrics`' model: it returns. -/
theorem grpc_prometheus.ServerMetrics.InitializeMetrics.implOk_witness :
    grpc_prometheus.ServerMetrics.InitializeMetrics.implSpec (GF := GF) (hG := hG)
      (λ: "m", λ: "server", #() : val) := by
  intro m gs ics sics svcs regs sregs
  wp_start as ⟨_, Hs⟩
  iapply HΦ
  iexact Hs

/-- The stream interceptor of `StreamServerInterceptor`'s model: `func(srv, ss, info, handler) error {
return handler(srv, ss) }`. -/
def grpc_prometheus.streamIcModel : GoFunc :=
  func.mk BAnon "srv"
    (Lam "ss" (Lam "info" (Lam "handler" (App (App (Var "handler") (Var "srv")) (Var "ss")))))

/-- `StreamServerInterceptor`'s model: it returns `streamIcModel`. -/
theorem grpc_prometheus.ServerMetrics.StreamServerInterceptor.implOk_witness :
    grpc_prometheus.ServerMetrics.StreamServerInterceptor.implSpec (GF := GF) (hG := hG)
      (λ: "m", λ: "opts", #grpc_prometheus.streamIcModel : val) := by
  intro m
  wp_start as _
  iapply HΦ
  unfold srvStreamInterceptorOk
  imodintro
  iintro %Req %Rep %_ %_ %Up %Dn %γ %ci %cd %srv %st %info %h %Ψ - Hst - Hk
  unfold streamInterceptorCall grpc_prometheus.streamIcModel
  wp_pures
  icases Hk with ⟨Hk, -⟩
  iapply wp_wand $$ [Hk Hst]
  · iapply Hk $$ Hst
  iintro %v ⟨%err, %hv, -, H⟩
  iapply H
  itrivial

end witnesses

end EtcdGrove
end Perennial
