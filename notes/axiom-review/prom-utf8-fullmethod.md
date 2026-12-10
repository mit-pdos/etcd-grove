# grpc-prometheus's server interceptors on a method name that is not valid UTF-8 (2026-12-10)

**Reviewed:** `grpc_prometheus.ServerMetrics.UnaryServerInterceptor.wp_proof`
(`Proof/github_com/grpc_ecosystem/go_grpc_middleware/providers/prometheus/ServerMetrics__UnaryServerInterceptor.lean`,
spec in `Spec/.../ServerMetrics__UnaryServerInterceptor.lean`), whose post is `□ ∀ Q, srvInterceptorOk ic True Q`
(`Proof/google_golang_org/grpc/InvGrpcBase.lean`). Found by the G1d review of the proposed no-refusal conjunct on
the same axiom (fresh non-author reviewer, `axiom` skill, `/shared/tmp/etcd-grove-d4/hserve/g1d/REVIEW.md`; #92
item 3). Go at the versions etcd's server builds: providers/prometheus v1.1.0, go-grpc-middleware/v2 v2.3.4,
client_golang v1.24.1, grpc v1.84.0 (`server/go.mod`), go1.27.3.

## Verdict

**False in Go (Lean counterexample not built); fixed by a premise.** `srvInterceptorOk` let the interceptor be
called with any `info` `srvInfoIs` admits (`∃ fm, FullMethod ↦□ fm`: any string) and claimed no panic. The
interceptor panics before the handler when the method name is not valid UTF-8. Not an etcd bug: etcd's `info`s are
allocated by the generated handlers (`_KV_Put_Handler`, ...) with constant ASCII names. Classification: a gap in
this repository's axiom (a spec gap), so no `issues/`/`nonissues/` entry; client_golang's panic is its documented
behaviour.

## Go

- go-grpc-middleware v2.3.4 `interceptors/server.go:16-28`: `newReport(NewServerCallMeta(info.FullMethod, nil,
  req))`, then `reportable.ServerReporter(ctx, callMeta)`, before `handler(newCtx, req)`.
- `callmeta.go` `splitFullMethodName`: `TrimPrefix(fullMethod, "/")`, then split at the first `/`: service and
  method are substrings; with no `/`, both are `"unknown"`.
- providers/prometheus v1.1.0 `reporter.go`: `ServerReporter` increments `serverStartedCounter` with the labels
  `(typ, service, method)` through `CounterVec.WithLabelValues`.
- client_golang v1.24.1 `counter.go:283-288`: `WithLabelValues` panics on any error of
  `GetMetricWithLabelValues`; `labels.go:166-184` `validateLabelValues` returns one for a value that is not valid
  UTF-8 (`utf8.ValidString`).

**Test:** `examples/axiomcx/promutf8` (PASS, go1.27.3, `GOPROXY=off`, etcd's configuration `NewServerMetrics()`,
`UnaryServerInterceptor()`):
- `TestInvalidUTF8FullMethod`: `"/svc/\xff"` (stray continuation byte), `"/\xc0\x80/m"` (overlong),
  `"/s/\xed\xa0\x80"` (surrogate) each panic with `label value ... is not valid UTF-8`, the handler not called.
- `TestTransparent`: at `"/etcdserverpb.KV/Put"`, for errors nil, a status error, wrapped `Canceled`,
  `DeadlineExceeded`, a plain error and a nil response, the handler is called once with the same context and
  its result is returned unchanged (the rest of the contract, as G1d found).
- `TestValidNonASCIIFullMethod`: a valid non-ASCII name does not panic (the premise is UTF-8, not ASCII).
- `TestInvalidUTF8NoSlash`: invalid bytes with no `/` do not panic (`"unknown"` labels): valid UTF-8 is
  sufficient, not necessary. The premise is on the whole name: a substring of a valid UTF-8 string split at the
  ASCII `/` is valid UTF-8.
- `TestInvalidUTF8StreamFullMethod`: the stream interceptor panics the same way (below).

## The fix (coordinator-E #92 7589434175; ledger 2026-12-10)

`srvInterceptorOk` and `srvInterceptorNR` take `srvInfoUtf8 info` (new: `∃ fm, FullMethod ↦□ fm ∗ ⌜utf8Valid fm⌝`,
`utf8Valid` = Go's `utf8.ValidString`, `Proof/unicode/utf8/Valid.lean`) beside `srvInfoIs info`, which is
unchanged. The axiom's text is unchanged; it now claims no panic only for a call whose method name is valid UTF-8.

**Polarity: claims less** (a premise added to the axiom's post contract, which the caller must give). E approves
claims-less changes (no Frans trip). The proved interceptors (`newLogUnaryInterceptor`, `newUnaryInterceptor`)
ignore the premise; their specs, and `v3rpc.Server.spec`'s post, claim less too (proved, not trusted).

**Rule-8 walk (every caller discharges it):** the interceptor contracts are used only through the chain
`srvChainWP_of_ok`, which now takes `srvInfoUtf8 info`. It is called only by the generated-handler lemmas, which
allocate the `info` with the handler's constant `fullMethod` and take `utf8Valid fullMethod`:
`etcdserverpb/UnaryHandlerLemmas.lean` (`wp_unaryHandlerOwnMd`, and through it `wp_unaryHandlerMd`,
`wp_unaryHandlerOwn`, `wp_unaryHandler`) and QuePaxa's copy (`Replica/UnaryHandler.lean`, `wp_unaryHandlerOwnMdC`).
Their callers pass `(by decide)` on the literal: etcd's 17 handlers (`_KV_{Range,Put,DeleteRange,Txn,Compact}`,
`_Lease_{LeaseGrant,LeaseRevoke,LeaseTimeToLive,LeaseLeases}`, `_Auth_{AuthEnable,Authenticate,UserAdd,
UserGrantRole,RoleAdd,RoleGrantPermission}`), grpcdriver's 3 (`/grpcdriver.Driver/{Echo,Meta,Fail}`) and QuePaxa's 3
(`/Consensus/{ESP,FetchBatches,InformDecision}`). Since the merge of `lean` `0b4b1757a0` (kvnr item 3), the
no-refusal copies too: `srvChainWP_of_nr` takes `srvInfoUtf8 info`, `wp_unaryHandlerNRMd` (`etcdserverpb/UnaryHandlerNR.lean`)
takes `utf8Valid fullMethod`, and its two callers pass `(by decide)` (`client/v3/KvNRRangeLinked.lean` at
`/etcdserverpb.KV/Range`, `KvNRTxnLinked.lean` at `/etcdserverpb.KV/Txn`). No caller has a non-constant `FullMethod`. Nothing else
eliminates `srvInterceptorOk`/`srvInterceptorNR` (the proofs that build `srvInterceptorsOk [il, im, iu]` only pass
the facts along).

## The stream interceptor (fixed 2026-12-10, branch `prom-utf8-stream/2026-12-10`; E #92 7593197626)

`grpc_prometheus.ServerMetrics.StreamServerInterceptor.wp_proof` posts `srvStreamInterceptorOk ic True`, whose
`info` premise was `srvStreamInfoIs` (any `FullMethod`). The stream interceptor runs the same reporter
(`interceptors/server.go` `StreamServerInterceptor`), and panics the same way (`TestInvalidUTF8StreamFullMethod`):
false in the same generality (g2-servestream's (b′) review did not consider label values).

**Fix.** As the unary one: `srvStreamInterceptorOk` takes `srvStreamInfoUtf8 info` (new, `InvGrpcStream.lean`:
`∃ fm, StreamServerInfo.FullMethod ↦□ fm ∗ ⌜utf8Valid fm⌝`) beside `srvStreamInfoIs info`, and so does
`srvStreamInterceptorWOk` (etcd's `newStreamInterceptor`, proved, ignores it); `srvStreamChainWP_of_ok(W)` take it.
The prometheus axiom's text is unchanged and claims less.

**Discharge, through grpc's trusted contract (option A).** The stream `info` is grpc's, allocated in
`processStreamingRPC` (`models/grpc/server.go`:1268-1272, `FullMethod: stream.Method()`), and nothing grpc's run
contract said fixed its `FullMethod`. `grpcStreamRunOk` (and its proof-side copies `grpcStreamMethodOk`,
`grpcStreamRunOkWhole`) now takes the stream's registered name `name` and gives the run
`StreamServerInfo.FullMethod ↦□ name`; `grpcServesEnt`'s stream clause passes the entry's name. True of the model:
`handleStream` dispatches only after splitting `stream.Method()` (after its leading `/`, at its last `/`) and finding
that service and method among `s.services` (:1298-1330), so `stream.Method()` is `"/" ++ service ++ "/" ++ method`,
the registration's `grpcFullName`. With no stream interceptor grpc allocates no `info`, and `srvStreamChainWP []`
never reads it. The model's `UnknownServiceHandler` path (`unknownStreamDesc`, arbitrary `stream.Method()`) is
excluded: nothing sets that option; a use of it must revisit the premise. This is new text in a definition
`grpc.Server.Serve.wp_proof` reaches, which then claims more: E approved option A (#92 7593197626); the `Serve` row
is Frans's (#92 7593226402), pending.

**Rule-8 walk.** Each server's proof of the run contract gives `srvStreamInfoUtf8` from `FullMethod ↦□ name` by
`decide` on its constant name (`srvStreamInfoUtf8_of`): `v3rpc/Results.lean`'s `etcd_watchMethodOk`
(`"/etcdserverpb.Watch/Watch"`, the only stream with interceptors; through `srvStreamRunOk_of_pools`,
`grpcStreamRunOk_of_pools`). The grpcdriver's three stream runs (`ServerServesStream.lean`, no stream
interceptors) take any `name` and ignore it. The linking statements that list runs (`grpcServes_start` and its
callers, `client/v3/Results.lean`, `etcd/auth/MainServe.lean`, `etcdstart/ServedLeaseLinked.lean`,
`v3rpc/Results.lean`) pass `m.name`. QuePaxa registers no stream. No new axiom, `sorry` or `native_decide`.
