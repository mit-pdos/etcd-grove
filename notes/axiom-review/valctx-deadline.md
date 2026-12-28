# `context.WithCancelValCtx.wp_core`: `Deadline()` of the watch client's context (2026-12-28)

**Axiom.** `context.WithCancelValCtx.wp_core` (`Proof/context/WithCancelValCtx.lean`), through Perennial's `isContext`.

**Verdict.** **False; fixed** by weakening `isContext` to Go's contract (option (a), decided by coordinator-E, etcd-grove#102
8149446815). A bug of our axiom, not of etcd: Go documents only `ok == false` for a context with no deadline, and etcd's
`valCtx` obeys that. Found while proving the axiom.

## The claim and the counterexample

The axiom's post gives `isContext ctx' { Deadline := none, .. }` of `ctx' = context.WithCancel(&valCtx{inctx})`, and `isContext`
said that without a deadline `Deadline()` returns exactly `(time.Time{}, false)`. `ctx'` is a `*cancelCtx`, whose `Deadline` is its
parent's, `func (vc *valCtx) Deadline() (time.Time, bool) { return zeroTime, false }` (`client/v3/watch.go:277`), and
`zeroTime = time.Unix(0, 0)` (`:271`), which is not `time.Time{}`.

A user of etcd's client can see it: `ctx'` is the context of the watch stream, which grpc hands to the client's stream interceptors
(`clientv3.Config.DialOptions`). `examples/axiomcx/valctxdeadline` (pinned client `3794a1f1f2c6`, go1.27.3, `-race`, 3 of 3 runs):

    Deadline() = 1969-12-31 19:00:00 -0500 EST, false (zero time: false)

A program that panics when the time is not zero was provable panic-free from the axiom. This was not run in Lean: the counterexample is
the Go run against the axiom's text. No program of this repository reads the time of a context with no deadline.

## The fix

Perennial's `context.deadlineTime dl t`: `t = d` if `dl = some d`, nothing if `dl = none`. `Deadline()` in `isContext` and `deadlineSpec`
(so `isParentX`, `isContextX`, `deadlineParent`) returns some `t` with `deadlineTime s.Deadline t`, and `ok` as before. Here `srvCtxWeak`,
`v3rpc.ctxDoneErr` and `v3rpc.ctxChildErr` follow. `ctxDeadline` (`InvGrpc.lean`) never said anything of the time.

An axiom with one of these in its post claims less. One with it in its premise is now claimed of more contexts: of those with no deadline
whose `Deadline()` returns a time other than zero. That is true if the function ignores the time when `ok` is false.

## Every reader of `Deadline()` in the Go code the axioms model

Found with `grep '\.Deadline()'` over the whole modules, not only the packages the axioms name; tests left out.

| module | reads | when `ok` is false |
|---|---|---|
| go1.27.3 `context` | `context.go:637` (`WithDeadlineCause`) | `ok &&` first |
| go1.27.3 `net` | `dial.go:258` (`Dialer.deadline`), `:744` (`dialSerial`), `fd_unix.go:79` (`connect`) | in `if ok` |
| | `dial.go:571` (`DialContext`) | `!ok \|\|` first |
| | `dnsclient_unix.go:189`, `fd_windows.go:101` | `ok &&` first |
| go1.27.3 `net/http` | `client.go:315` (`timeBeforeContextDeadline`) | returns before using it |
| | `socks_bundle.go:32` | `ok &&` first |
| grpc v1.84.0, client | `stream.go:520`, `:586`, `dialoptions.go:514`, `internal/transport/http2_client.go:573`, `:619` | in `if ok` (`:573` drops the time) |
| | `internal/transport/http2_client.go:1312` | `ok &&` first |
| grpc v1.84.0, server | `server.go:1378`, `:1557` | in `if ok` |
| go-grpc-middleware v2.3.4 | `interceptors/logging/interceptors.go:180` | in `if ok` |
| `golang.org/x/time` v0.16.0 | `rate/rate.go:270` | in `if ok` |
| `golang.org/x/net` v0.59.0 | `internal/socks/client.go:26` | `ok &&` first |
| k8s apiserver `9c4ec15b8038` | `egress_selector.go:283`, `:318`, `priority-and-fairness.go:418`, the two webhook `dispatcher.go`s | in `if ok`, or the time dropped |
| | **`pkg/storage/cacher/cacher.go:561`** (`Cacher.Watch`) | **uses the time**: `deadline, _ := ctx.Deadline()`, zero meaning none |
| etcd client, server, pkg, client/pkg; raft; go-grpc-middleware's prometheus v1.1.0; otelgrpc v0.71.0; otel, trace, sdk v1.47.0; component-base, client-go, apimachinery; protobuf; zap | none | |

**The finding, `Cacher.Watch`**: no axiom or spec here covers it. `nonissues/k8s-cacher-watch-deadline-ignores-ok.md`.

## The axioms with the changed text in a premise

| axiom | premise | what reads `Deadline()` | when `ok` is false |
|---|---|---|---|
| `EtcdServer.leaseTimeToLive.implOk`, `.implOk_peerProto` | `isContext`, `ctxCauseOk` | `context.WithTimeout(ctx, ..)` (`v3_server.go:672`), so `context.go:637`; the forwarded request, as `ClientDo` | `ok &&` first |
| `context.WithValue.wp_core` | `isContext` | none: `WithValue` does not call it, and the post gives the same descriptor back | - |
| `grpc.ClientConn.Invoke.wp_proof`, `NewStream.wp_proof` | `isContext` (in `ctxOk`) | grpc `stream.go:520`, `:586`, `http2_client.go:573`, `:619`, `:1312`; `context.WithTimeout` of a method's timeout (`stream.go:411`) | in `if ok`, or `ok &&` first |
| `grpc.Server.Serve.wp_proof` | `isContext`, `isContextX` (the context a stats handler returns) | grpc `server.go:1378`, `:1557`; `context.WithTimeout` (`http2_server.go:537`, `handler_server.go:396`) | in `if ok`; `ok &&` first |
| `grpc_prometheus.ServerMetrics.InitializeMetrics.implOk`, `StreamServerInterceptor.implOk`, `UnaryServerInterceptor.implOk` | `isContext`, `isContextX` | none in the module (prometheus v1.1.0); the context is passed on to the handler | - |
| `otelgrpc.NewServerHandler.implOk` | `isContext`, `isContextX` | none in otelgrpc v0.71.0 or otel, trace, sdk v1.47.0 | - |
| `traceutil.Tracer.Start.implOk` | `isContext`, `srvCtxWeak`, `ctxCauseOk` | none in otel, trace, sdk v1.47.0 | - |
| `tracing.Start.implOk` (k8s component-base) | `isContext` (in `ctxOk`) | none in component-base, or in otel | - |
| `leasehttp.ClientDo.implOk` | `ctxDoneErr`, `ctxCauseOk` | `http.Client.Do`: `client.go:315`; the transport's dial: `net` `dial.go:258`, `:571`, `:744`, `fd_unix.go:79`, `dnsclient_unix.go:189`; `context.go:637` | returns first; in `if ok`, or `ok` tested first |
| `leasehttp.transportErr_notLeaseNotFoundP`, `transportErrEtcdTree_okP` | `ctxDoneErr`, `ctxCauseOk` | none: laws about the error `Client.Do` returned, whose readers are the row above | - |

Found by `etc/polwalk.py` at `context.deadlineTime`, which every changed definition reaches: 315 axioms walked, 17 reach it, 15 of them
in a premise (above). The other two, `context.WithCancelValCtx.wp_core` and `http.ReqContext_implOk`, have it in the post only and claim less.
Perennial has no axiom with a context in it.

`ctxOk`, which `Invoke`, `NewStream` and `tracing.Start` take, already had a second case for contexts of other types, where `ctxDeadline` says
nothing of the time.

`etc/tcb-report.py --check` does not report these axioms as changed when only Perennial's part of their meaning moves (`Invoke`, `NewStream`,
`WithValue`, `tracing.Start`, `ReqContext`, `WithCancelValCtx`): the list above is the record.

## The proved specs that broke

Three proofs, one line each, because the time now is a variable: `Limiter.wait` (`rate.go:270`), `clientTransportStream.handleRSTStream`
(`http2_client.go:1312`), and the etcd dialer's `ClientConn.dialAddr`. Each uses the time only when `ok` is true. No statement changed but the three
definitions above. The whole repository builds (87273 jobs).
