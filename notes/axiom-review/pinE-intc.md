# #94 pinE, helper intc: grpc-prometheus's unary interceptor as a pass-through (2026-12-16, zeldovich-proving-2)

Coordinator-E's ruling (4a) (#94 7777268758): restate, where small, an axiom that passes on a caller's error so that
it claims nothing of an error of its own. Branch `p2-pinE-intc/2026-12-16`. Measured with
`/shared/tmp/ps2/pinE/pinone.sh` after building the module.

## `grpc_prometheus.ServerMetrics.UnaryServerInterceptor.implOk`: `.Is`, `.Unwrap` and the typed `EtcdError` rows cleared; `.Error` stays (caller-supplied)

**Change.** `Proof/google_golang_org/grpc/InvGrpcProm.lean` gains `srvInterceptorPass ic R Q`: `srvInterceptorOk`
(`InvGrpcBase.lean`) without its early-error branch. The interceptor calls the handler once, on the same context and
request, and returns its result. The handler's call gives `srvErrOk err`, as before. The theorems
`srvInterceptorPass_ok` and `srvInterceptorPass_nr` derive `srvInterceptorOk` and `srvInterceptorNR` from it.
`implSpec` (`Proof/github_com/grpc_ecosystem/go_grpc_middleware/providers/prometheus/ImplOk.lean`) now posts
`(□ ∀ Q, srvInterceptorPass ic True Q) ∗ ⌜promUnaryIc ic⌝` instead of the two contracts. `…UnaryServerInterceptor.wp_proof`
proves the unchanged `.spec` from it through the two theorems, so no caller changes (v3rpc's `Server`, the `Link`s).
The new post is weaker than the old one: it is the old post's handler branch alone.

**Go evidence.** etcd pins providers/prometheus v1.1.0 and go-grpc-middleware/v2 v2.3.4 (`server/go.mod:14-15`).
- providers/prometheus `server_metrics.go:150-155`: `UnaryServerInterceptor(opts...)` is
  `interceptors.UnaryServerInterceptor(&reportable{…})`.
- v2 `interceptors/server.go:16-28`: the closure's only return is `return resp, err`, after
  `resp, err := handler(newCtx, req)`. It has no error of its own.
- providers/prometheus `reporter.go:84-86,92,130`: `newCtx` is `ctx`, unchanged.
- `reporter.go:24-27` and `options.go:14-21`: `PostCall(err, …)` calls `FromError(err)`, which is
  `status.FromError(err)`, else `status.FromContextError(err)`. These call `err`'s `GRPCStatus`, `Unwrap`, `Is` and
  `Error`, so the interceptor does depend on the handler's error. That dependency stays on the handler's side, as the
  `srvErrOk err` of its call's post.

**Why not an `E` parameter (as `io.MultiReader`).** `E` would have to give what `FromError` needs, which is `srvErrOk`,
and it would sit in the same position (the handler's post, negative). An `E` without that requirement is false: a
handler error whose `Error` panics makes the real interceptor panic.

**Rows** (pinone, before: `/shared/tmp/ps2/pinE/t1/paths.txt`). Cleared: `.Is`, `.Unwrap`,
`T:rpctypes.EtcdError.Error` and `T:rpctypes.EtcdError.Is`, which are now only in the precondition. `.Error` stays,
along `srvInterceptorPass > srvErrOk > statusErrOk > grpcErrMethodsOk > descIs > errorMsgIs`. `grpcErrMethodsOk`'s `Is`
contract takes the error's own `descIs e m` as a premise. Calling `err.Is`, which `FromContextError` does, the
interceptor must supply that premise, and it can only get it from the handler's `statusErrOk`. The claim is therefore
caller-supplied (family (4b)). It would clear only if `grpcErrMethodsOk` itself changed, so that the error's producer
gives its own description instead of the caller asking for it. That is a vocabulary change for the lead.

**Built**: full `lake build` on the VM.
