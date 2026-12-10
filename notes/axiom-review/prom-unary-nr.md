<!-- Fresh non-author review of G1d (etcd-grove-d4 hServe helper g1d, 2026-12-10); copied from the review's report. Its Go test is examples/axiomcx/promutf8's TestTransparent and TestInvalidUTF8FullMethod (landed with prom-utf8). -->

# G1d review: `grpc_prometheus.ServerMetrics.UnaryServerInterceptor.wp_proof` gaining `□ ∀ Q, srvInterceptorNR ic True Q`

Reviewer: fresh non-author (etcd-grove-d4 hServe helper, G1d), 2026-12-10, `axiom` skill method.
Lean read at /shared/etcd-grove-wt/hserve-kvnr (`465d2763bc`). Go read at the versions etcd builds:
providers/prometheus v1.1.0, go-grpc-middleware/v2 v2.3.4 (and v2.1.0), client_golang v1.24.1, grpc v1.84.0
(`.lake/go-src/etcd/server/go.mod:14,15,18,41`), go1.27.3.

## Verdict

**The proposed NR conjunct is NOT REFUTED relative to the existing Ok conjunct: it claims nothing the Go code
does not do beyond what `srvInterceptorOk` already claims.** The closure always calls the handler, once, with
the context it received, and returns the handler's `(resp, err)` unchanged. So NR's extra fact on the
"error without calling the handler" branch is never needed.

**However, the existing axiom (Ok conjunct, so NR with it) has a missing premise, found in this review:** the
interceptor panics *before* the handler when `info.FullMethod` is not valid UTF-8, and `srvInfoIs info` admits
any `FullMethod` string. Go evidence below (a test that panics). Since `srvInterceptorNR_ok : NR ⊢ Ok`
(InvGrpcBase.lean:890), NR inherits this gap. It does not add it. I did not build a Lean counterexample
(no build on tundra, and getting `grpcRunCtx ci` outside grpc's server run takes real work: see "Reachability").
So the formal status is **Go gap confirmed, Lean proof not attempted**. It is not "refuted" by the skill's bar.
It does not affect etcd's own call (every `FullMethod` there is a generated constant).

## Q1: return paths. Is any error not the handler's? Any return or panic before the handler?

- v2.3.4 `interceptors/server.go:16-28`: `newReport(NewServerCallMeta(...))`, then
  `reporter, newCtx := reportable.ServerReporter(ctx, r.callMeta)`, then `PostMsgReceive`, then
  `resp, err := handler(newCtx, req)`, then `PostMsgSend`, then `PostCall`, then `return resp, err`. There is
  one `return`, and it returns the handler's values. v2.1.0 `server.go` has the same closure, byte for byte.
  The only differences between the versions in `callmeta.go`/`reporter.go` are a blank line and the
  `var (...)` grouping of `AllCodes`.
- `NewServerCallMeta` / `splitFullMethodName` (`callmeta.go`): `TrimPrefix` plus `Index`, and the slicing is
  guarded. No panic.
- Panics in `ServerReporter` before the handler: `reporter.go` (providers v1.1.0) `reporter()` calls
  `incrementWithExemplar(serverStartedCounter, typ, service, method)`, which calls `CounterVec.WithLabelValues`.
  `WithLabelValues` panics (client_golang v1.24.1 `counter.go:283-288`) on any error from `validateLabelValues`
  (`labels.go:166-184`):
  - wrong cardinality: not reachable. `promSrvMetrics` comes only from `NewServerMetrics`, whose options are
    `promSrvMetricsOpt` (histogram only, no context labels), and the interceptor spec passes `slice.nil` opts
    (no `labelsFn`). So there are 3 labels for started/received/sent and 4 for handled, as the vectors expect.
  - **a label value that is not valid UTF-8: reachable through `service`/`method`, which are substrings of
    `info.FullMethod`.** `srvInfoIs` (InvGrpcBase.lean:642) is `∃ fm, FullMethod ↦□ fm`, with no constraint on
    `fm`. This is the gap above.
- Exemplars: `r.exemplar` is nil (no `exemplarFn`). `counter.updateExemplar` and `histogram.updateExemplar`
  return early on nil (`counter.go:173-176`, `histogram.go:1157-1160`). `Add(1)` is never negative. The type
  assertions `.(ExemplarAdder)`/`.(ExemplarObserver)` hold for client_golang's counter and histogram.

Test (`cx/cx_test.go`, output `cx/test.log`):
```
=== RUN   TestTransparent
    cx_test.go:39: transparent for all errors tried; handler called once with the same ctx
--- PASS: TestTransparent (0.00s)
=== RUN   TestInvalidUTF8FullMethod
    cx_test.go:50: recovered: label value "\xff" is not valid UTF-8; handler called: false
--- PASS: TestInvalidUTF8FullMethod (0.00s)
```
(`TestTransparent`: etcd's configuration (`NewServerMetrics()`, `UnaryServerInterceptor()`) with errors nil, a
status error, `fmt.Errorf("%w", context.Canceled)`, `context.DeadlineExceeded` and a plain error, plus a nil
resp. The handler is called once, it sees the identical ctx, and resp and err come back as `==` the handler's.
`TestInvalidUTF8FullMethod`: `FullMethod: "/svc/\xff"` panics in `ServerReporter` and the handler is never
called. Run with `GOTOOLCHAIN=go1.27.3 GOPROXY=off`, and `go.mod` resolves exactly the pins above.)

## Q2: context

`newCtx` is `ctx`. `reportable.ServerReporter` returns `rep.reporter(ctx, ...)`, and `reporter()` ends
`return r, ctx` (providers v1.1.0 `reporter.go`, last line of `reporter`). The context is not wrapped, with or
without options. The test checks `seen == ctx`. So the handler premise of both Ok and NR is right to use the
same `#(GoInterface.ok ci)` (the same `ci`/`cd`/`grpcRunCtx`): NR treats the context exactly as Ok does (the
handler branch of `srvInterceptorNR`, InvGrpcBase.lean:872-876, is textually Ok's, 850-858).

## Q3: panics or blocking in the reporter for inputs the triple admits

- `PostMsgReceive`/`PostMsgSend` ignore their message and error arguments. They take labels (typ, service,
  method), so the same UTF-8 caveat applies, but `ServerReporter` would already have panicked on those labels.
  A nil `resp` is fine.
- `PostCall(err)`: `FromError` (`options.go:14-21`) is `status.FromError`, falling back to
  `status.FromContextError`. Neither panics on the errors `srvErrOk` admits (`statusErrOk ∨ ctxWrapErr`:
  `notes/axiom-review/errorf-wrap.md` already reviewed this for Ok). `code.String()` is always ASCII. The
  histogram is used only with the histogram option, and observing a duration does not panic.
- Blocking: the counters and histograms are atomic or lock-free on the hot path (`WithLabelValues` takes the
  `metricMap`'s RWMutex only briefly). Nothing waits on anything external. A WP is partial correctness anyway.
- NR needs nothing beyond what Ok needs: the reporter calls are the same on every path, and there is no path
  where the interceptor makes its own error.

## Q4: etcd's call

`grpc.go:51-55`: `serverMetrics := getServerMetrics(...)`, then `serverMetrics.UnaryServerInterceptor()` (no
opts) in the chain `[newLogUnaryInterceptor, serverMetrics.UnaryServerInterceptor(), newUnaryInterceptor]`,
wrapped by `grpc.ChainUnaryInterceptor` (`:71`). `getServerMetrics` (`grpc.go:97-`) calls
`NewServerMetrics()` or `NewServerMetrics(WithServerHandlingTimeHistogram())`, with no context labels and no
counter opts, which matches the spec's premises. The `info` the interceptor sees is the one the generated
handler allocates (`_KV_Put_Handler` and the rest), with `FullMethod` a constant like `"/etcdserverpb.KV/Put"`,
which is valid UTF-8. So the statement holds at etcd's call. The UTF-8 gap is in the generality of the
statement, not in etcd.

## Reachability of the UTF-8 gap in Lean (not built)

A Lean counterexample needs, for a fabricated `info`, `R = True`, `isContext ci cd`, `grpcRunCtx ci`,
`srvInfoIs info`, `□ Q req`, `promSrvMetrics m`. All except `grpcRunCtx ci` are easy: `NewServerMetrics` with
an empty slice, then the interceptor spec, then allocate a `UnaryServerInfo`, then persist the field.
`grpcRunCtx` comes from grpc's server run (InvGrpcRun.lean:802/834). Route: a program that runs a grpc server
with its own service (as `examples/lib/grpcdriver` does), and whose method calls
`m.UnaryServerInterceptor()(ctx, req, &grpc.UnaryServerInfo{FullMethod: "/a/\xff"}, h)` directly on its run
context. I believe the axioms then give a no-panic triple, while Go panics. This is not checked.

## Recommendation

1. The NR conjunct is acceptable as proposed. It is as true as the Ok conjunct beside it. If anything, the
   accurate shape is stronger than both: "always calls `h` once at the same context and request, and returns
   its result". That is just the first conjunct of Ok/NR, with no error branch, and NR follows from it.
2. Separately, fix the missing premise for both conjuncts (a trust-statement change, so it goes to the lead and
   Upamanyu): make the interceptor's `info` carry a valid-UTF-8 `FullMethod`. Either strengthen `srvInfoIs` to
   `∃ fm, ⌜utf8Valid fm⌝ ∗ FullMethod ↦□ fm` (the generated handlers allocate constants, so their proofs
   discharge it by `decide`; the proved interceptors ignore it), or put the premise only in the
   grpc-prometheus axiom's instance. This is a gap in this repository's axiom, not an etcd bug (classification:
   spec gap; etcd's `FullMethod`s are constants), so it gets a `notes/` entry and the `notes/audit.md` row for
   this axiom, not `issues/`. The general client_golang behaviour (WithLabelValues panics on invalid UTF-8) is
   documented upstream behaviour, so there is no nonissue file.
