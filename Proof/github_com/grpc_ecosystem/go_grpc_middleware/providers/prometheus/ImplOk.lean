/-
**grpc-prometheus's names-only functions and methods over `opaque` bodies** (etcd-grove#94 N5, 2026-12-15;
coordinator-E's batch plan 7742304004 and option (a) 7742572960). Each function the proofs call but goose
does not translate, whose axiom named the table entry (`X.wp_proof`), is goose `trusted`
(`Code/github_com/grpc_ecosystem/go_grpc_middleware/providers/prometheus.toml`): its body is an
`opaque X.impl` (`TrustedCode/github_com/grpc_ecosystem/go_grpc_middleware/providers/prometheus.lean`), the
same in every semantics instance, to which the package's `Assumptions` pin the entry (`FuncUnfold`,
`MethodUnfold (ptr ServerMetrics)`). `X.implSpec impl` is `X.spec` with the body `impl` in place of the entry,
the axiom `X.implOk` is `X.implSpec X.impl`, and `X.wp_proof : X.spec` (the files `<X>.lean`) is a theorem from
it. Witnesses: `ImplOkWitness.lean` (`InitializeMetrics`, `StreamServerInterceptor`); the others need a shared
model (`notes/axiom-review/pinN5-grpc-prometheus.md`).
-/
module

public import Spec.github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.NewServerMetrics
public import Spec.github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.ServerMetrics__InitializeMetrics
public import Spec.github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.ServerMetrics__StreamServerInterceptor
public import Spec.github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.ServerMetrics__UnaryServerInterceptor

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section stmts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `grpc_prometheus.NewServerMetrics.spec` of the body `impl` in place of the table entry (etcd-grove#94 N5). -/
abbrev grpc_prometheus.NewServerMetrics.implSpec (impl : val) : Prop :=
  ∀ (sl : GoSlice) (os : List GoFunc),
  {{ (sl ↦*□ os ∗ [∗list] o ∈ os, promSrvMetricsOpt o : IProp GF) }}
    (App (Val impl) (Val #sl))
  {{ (m : Loc), RET #m; ⌜m ≠ null⌝ ∗ promSrvMetrics m ∗
      ∃ (ps : List Loc) (ds : List github_com.prometheus.client_golang.prometheus.Desc),
        prometheus.describes
          (interface.mk (go.GoType.PointerType github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.ServerMetrics.ty) #m)
          ps ∗
        ([∗list] p;d ∈ ps;ds, p ↦□ d) ∗ ⌜grpc_prometheus.srvDescsOk (!os.isEmpty) ds⌝ }}

/-- `grpc_prometheus.ServerMetrics.InitializeMetrics.spec` of the body `impl` in place of the table entry (etcd-grove#94 N5). -/
abbrev grpc_prometheus.ServerMetrics.InitializeMetrics.implSpec (impl : val) : Prop :=
  ∀ (m gs : Loc) (ics sics : List GoFunc) (svcs : List GoString)
    (regs sregs : List (GoString × GoFunc × GoInterface)),
  {{ promSrvMetrics (GF := GF) m ∗ grpcSrvNew gs ics sics svcs regs sregs }}
    (App (App (Val impl) (Val #m))
      (Val #(interface.mkOk (go.GoType.PointerType google_golang_org.grpc.Server.ty) #gs : GoInterface)))
  {{ RET #(); grpcSrvNew gs ics sics svcs regs sregs }}

/-- `grpc_prometheus.ServerMetrics.StreamServerInterceptor.spec` of the body `impl` in place of the table entry (etcd-grove#94 N5). -/
abbrev grpc_prometheus.ServerMetrics.StreamServerInterceptor.implSpec (impl : val) : Prop :=
  ∀ (m : Loc),
  {{ promSrvMetrics (GF := GF) m }}
    (App (App (Val impl) (Val #m)) (Val #slice.nil))
  {{ (ic : GoFunc), RET #ic; srvStreamInterceptorOk ic iprop(True) }}

/-- `grpc_prometheus.ServerMetrics.UnaryServerInterceptor.spec` of the body `impl` in place of the table entry
(etcd-grove#94 N5), with the returned interceptor's contract `srvInterceptorPass` (etcd-grove#94 pinE, ruling (4a),
2026-12-16: until then `srvInterceptorOk` and `srvInterceptorNR`, whose early-error branch claimed `srvErrOk` of an
error the interceptor never makes; the spec's two contracts follow, `srvInterceptorPass_ok`/`_nr`). -/
abbrev grpc_prometheus.ServerMetrics.UnaryServerInterceptor.implSpec (impl : val) : Prop :=
  ∀ (m : Loc),
  {{ promSrvMetrics (GF := GF) m }}
    (App (App (Val impl) (Val #m)) (Val #slice.nil))
  {{ (ic : GoFunc), RET #ic; (□ ∀ Q : GoInterface → IProp GF, srvInterceptorPass ic iprop(True) Q) ∗
      ⌜promUnaryIc ic⌝ }}

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The trust boundary of `NewServerMetrics` (until etcd-grove#94 N5 the axiom `grpc_prometheus.NewServerMetrics.wp_proof`, over the table entry);
see its spec's docstring (`Spec/github_com/grpc_ecosystem/go_grpc_middleware/providers/prometheus/NewServerMetrics.lean`) and the
former axiom's (`NewServerMetrics.lean`): it applies the options to a configuration and allocates the counters and histograms. -/
axiom grpc_prometheus.NewServerMetrics.implOk [_root_.Perennial.github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.Assumptions] :
    grpc_prometheus.NewServerMetrics.implSpec (GF := GF) (hG := hG)
      github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.NewServerMetrics.impl

include sem in
/-- The trust boundary of `(*ServerMetrics).InitializeMetrics` (until etcd-grove#94 N5 the axiom
`grpc_prometheus.ServerMetrics.InitializeMetrics.wp_proof`, over the table entry): it calls `gs.GetServiceInfo()`
(which reads the server's registered services, taking no lock and changing nothing) and initializes, for each method,
the metrics' label values (counters at zero). -/
axiom grpc_prometheus.ServerMetrics.InitializeMetrics.implOk [_root_.Perennial.github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.Assumptions] [_root_.Perennial.context.Assumptions]
    [_root_.Perennial.google_golang_org.grpc.Assumptions] :
    grpc_prometheus.ServerMetrics.InitializeMetrics.implSpec (GF := GF) (hG := hG)
      github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.ServerMetrics.InitializeMetrics.impl

include sem in
/-- The trust boundary of `(*ServerMetrics).StreamServerInterceptor` (until etcd-grove#94 N5 the axiom
`grpc_prometheus.ServerMetrics.StreamServerInterceptor.wp_proof`, over the table entry): the interceptor records the
stream's start, calls `handler(srv, ss')` once, `ss'` the stream wrapped in a counting `monitoredServerStream` (its
`RecvMsg`/`SendMsg` are the stream's, counted; its context the stream's), records the end and returns the handler's
error unchanged.
(2026-12-28, K-a2) The stream's message models are `StreamMsg.CodecOk`'s, whose third alternative ties a model's bytes to one marshal's
calls in their order (its docstring). The interceptor marshals nothing: `monitoredServerStream.SendMsg` passes the message to the stream's
`SendMsg`, so that assumption is grpc's stream's (`grpc.Server.Serve.wp_proof`). -/
axiom grpc_prometheus.ServerMetrics.StreamServerInterceptor.implOk [_root_.Perennial.github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.Assumptions] [_root_.Perennial.context.Assumptions] :
    grpc_prometheus.ServerMetrics.StreamServerInterceptor.implSpec (GF := GF) (hG := hG)
      github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.ServerMetrics.StreamServerInterceptor.impl

/-- The trust boundary of `(*ServerMetrics).UnaryServerInterceptor` (until etcd-grove#94 N5 the axiom
`grpc_prometheus.ServerMetrics.UnaryServerInterceptor.wp_proof`, over the table entry; G1d): the interceptor
(`interceptors.UnaryServerInterceptor` over the metrics' reporter) records the call's start, calls
`handler(ctx, req)` once with the same context and request, records its end and returns the handler's result
unchanged, never refusing a call on its own (review `/shared/tmp/etcd-grove-d4/hserve/g1d/REVIEW.md`, Go test
`examples/axiomcx/promutf8`). Go (go-grpc-middleware v2.3.4 `interceptors/server.go:16-28`: `resp, err :=
handler(newCtx, req)` and `return resp, err`, no other return; providers/prometheus v1.1.0 `reporter.go:84-86,130`:
`newCtx` is `ctx`): hence `srvInterceptorPass`, no error of its own. The reporter's `PostCall(err, …)` reads the
handler's error (`reporter.go:26`, `FromError`, `options.go:14-21`: `status.FromError(err)`, else
`status.FromContextError(err)`, which call `err`'s methods), under the `srvErrOk err` the handler's call gives
(etcd-grove#94 pinE, 2026-12-16). -/
axiom grpc_prometheus.ServerMetrics.UnaryServerInterceptor.implOk [_root_.Perennial.github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.Assumptions] :
    grpc_prometheus.ServerMetrics.UnaryServerInterceptor.implSpec (GF := GF) (hG := hG)
      github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.ServerMetrics.UnaryServerInterceptor.impl

end axioms

end EtcdGrove
end Perennial
