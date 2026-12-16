# #94 batch S: grpc's `dyn-cb` rows (pinS helper grpc, 2026-12-16)

Scope (40 rows): `grpc.Server.Serve.wp_proof` (17), `grpc.ClientConn.NewStream.wp_proof` (8),
`grpc.ClientConn.Invoke.wp_proof` (1), `etcd_noRefusal` (14). All `dyn-cb` (claimed only through a flip pair).
grpc is the `models/grpc` model translated with its bodies (`Code/google_golang_org/grpc.toml`), so a type fact on a
grpc or `context` type makes its methods translated, pinned entries (`grpc.Assumptions`, `context.Assumptions`, which
every axiom here already takes). Gate measured with `etc/PinCheck.lean` on the four axioms after targeted builds
(G-1/G-2 in force). Ledger entries: `/shared/tmp/ps2/pinS/grpc/ledger.md`. Type facts for helper mw:
`/shared/tmp/ps2/pinS/grpc/TYPES.md`.

No proof is possible here: `Serve`/`NewStream`/`Invoke` are the transport's trust boundary (no opaque body: no
witness either), and `etcd_noRefusal` concludes the opaque `grpcSrvAtLis` and a pure fact about the network.

No FALSE finding. No new trusted entries, opaques or axioms. No class added.

## `grpc.Server.Serve.wp_proof` (Dc*): 17 -> 14

- **Fixed (`.RecvMsg`, `.SendMsg`, `.Context`):** the stream run contract `grpcStreamRunOk` takes
  `⌜∃ ls, st = mkOk (ptr grpc.serverStream) #ls⌝` before `srvRawStreamIs st …` (G-1 substitutes it into
  `srvRawStreamIs`'s `st = ok si`). Evidence (every path): grpc-go v1.84.0 `server.go:1307` (`ss := &serverStream{…}`),
  `:1433-1436` (`wrappedStream = ss` unless `opts.streamWrapper`, only set by the xDS-internal
  `xdsFilterWrapperOption`, `:668-672`), `:1450`/`:1457`; model `models/grpc/server.go:1188,1251-1273`; `srvOptsIs`
  fixes `streamWrapper' = zero_val`. Callers: `grpcStreamRunOk_of_pools`, `grpcStreamRunOkC_old` (and the pre-F4 text
  `grpcStreamRunOkWhole` restated the same), `AuthWatchBridge.watchRun_live`, `ServerServesStream` (3 runs).
- **Left (findings):**
  - `.Deadline .Done .Err`: `isContext ci` of contexts Serve hands out: the stream run's (`ss.ctx`, a `*valueCtx`:
    `server.go:1429`, `rpc_util.go:1089`), the unary runs' (`grpcRunOkMd`/`grpcRunNRMd`, proved by every etcd unary
    handler: pinning there means one more conjunct in every handler proof's precondition pattern), and the stats
    handler's four calls (`grpcStatsHandlerOk`: `HandleConn`/`HandleRPC` get what `TagConn`/`TagRPC` returned, so a pin
    needs otelgrpc's `NewServerHandler` axiom (mw's) to claim `*valueCtx` returns: true of otelgrpc v0.71.0, `TagConn`
    returns its argument, `TagRPC` a `context.WithValue`). All three would be needed for any row to clear; recorded as
    the follow-up, not done.
  - `.Value`: also `context.ctxChain`'s base case (a foreign chain root's `Value`, Perennial `Proof/context/CtxValue.lean:76-86`):
    inherent to Perennial's model.
  - `.cancel`: `context.childCancelSpec` (the children of a `*cancelCtx`, through `isContextDef`'s `HValue`/`HParentCC`):
    Perennial-side (the children are `context`'s own cancelers); every axiom with an `isContext` claim has it.
  - `.End .AddEvent .RecordError .IsRecording .SetAttributes .SetStatus`: `trace.isSpan` of the span in a run/stats
    context (`statsCtxOk → grpcRunCtx → trace.spanCtxOk`), stored by otelgrpc's `TagRPC` (otel's untranslated SDK/noop
    spans): "witness needs a shared model of `trace.isSpan`" (E's option (a)).
  - `.Error .Is .Unwrap`: the stats `End` event's error (`rpcEvIs`: the handler's own error after `toRPCErr`, which keeps
    any error `status.FromError` accepts), grpc's `dec` errors (`grpcDecOk → notHandlerErr → descIs`'s untyped
    branch), and `streamErr`'s `errors.errorIsTree` walk over untyped tree nodes. Not a finite type set.

## `grpc.ClientConn.NewStream.wp_proof` (G2/Dc*): 8 -> 4

- **Fixed (`.Deadline`, `.Done`, `.Err`, `.Value`):** `cliStreamIs` takes a last parameter `Cx` (default `True`) refining
  `Context()`'s returned context, and `grpcStreamerOk` sets it to `cliStreamCtxTy` (`*valueCtx ∨ *cancelCtx ∨ *timerCtx`).
  Evidence (every path): the stream is a `*clientStreamWrapper` (p2-pinwrap) whose `Context` is promoted from its
  `*clientStream` (v1.84.0 `stream.go:231-237`); `clientStream.Context()` (`stream.go:920-928`; model `stream.go:649-657`)
  returns the transport stream's context, `peer.NewContext(…)` = `WithValue` (`http2_client.go:779,509`, `peer.go:75-76`;
  model `model_transport.go:241,250,782-784`; never reassigned client-side), or `cs.ctx`, `WithCancel` or, with a
  method-config timeout, `WithTimeout` (`*timerCtx`, or `*cancelCtx` by `WithDeadlineCause`'s early return; model: empty
  method config, `stream.go:337-342`); go1.27.3 `context.go:241-243,274-281,738`. `cliStreamIs_forgetCx` (proved) drops
  it where the streamer's stream is passed on (`NewStreamNoIc`, `Client__streamClientInterceptor`);
  `cliBidiStreamIs_of_raw` drops the default's `⌜True⌝`.
- **Left (findings):** `.cancel` (Perennial-side, as above); `.Error` through `grpcStreamerOk → ctxOk → ctxErrsErr →
  statusErrOk → grpcErrMethodsOk`'s `Is` clause `→ descIs target` (the caller's context error, whose `Is` clause is
  vacuous by `ctxErrShape`, a later hypothesis of the same continuation: a false positive, see `Invoke`); `.Error .Is
  .Unwrap` of the stream's errors (`cliStreamErr`: `statusErrOk` is typed only through `clientErr`'s
  `ii.ty ∈ clientErrTys`, which the gate does not read; `streamErr`'s tree walk is over untyped nodes).

## `grpc.ClientConn.Invoke.wp_proof`: 1 -> 1

- `.Error` (finding, false positive): `grpcInvokerOk → ctxOk ctx → ctxErrsErr → statusErrOk err → grpcErrMethodsOk`'s
  `Is` clause `→ descIs target`'s untyped branch `→ errorMsgIs`. The context is any caller's; `ctxErrsErr` already says
  its error has no `Is` method (`ctxErrShape e`), but as a later hypothesis of the same continuation, and as a negated
  method-set fact. Clearing it needs either a type pin in `ctxErrsErr` (= `ctxErrClient`, used by ~70 files: not done)
  or a gate rule (proposal **G-3**: a guard `methodSet x.ty !! m = some _` is false under a fact `methodSet x.ty !! m ≠
  some _` among the hypotheses of the same continuation). For the lead/E.

## `etcd_noRefusal` (Dc): 14 -> 14

All rows are double negations inside its premises (`isServerReqM`: `applyErrIs`'s error trees, `txnCtx`'s contexts,
`isReqAuth`'s `libCtxOk`; `grpcSrvNew`'s stats handler: spans), and the conclusion is the opaque `grpcSrvAtLis` and
`⌜noRefusalAt addr⌝`: no witness (no opaque body; the claim is about the network), no single producer to pin. Its span
rows are `Serve`'s (shared `grpcStatsHandlerOk`); its ctx/error rows come from the server's own predicates. Finding:
stays listed until decision E retires it (its docstring) or the server's predicates pin their errors and contexts.

## Rows expected to clear: 7

`grpc.Server.Serve.wp_proof .Context .RecvMsg .SendMsg`;
`grpc.ClientConn.NewStream.wp_proof .Deadline .Done .Err .Value`.
