# #94 `dyn`: grpc's and otelgrpc's interface-method rows (dyn helper grpc, 2026-12-15)

Scope: the `dyn` rows of `grpc.ClientConn.Invoke`, `grpc.ClientConn.NewStream`, `grpc.ClientConn.Close`,
`grpc.Server.Serve` and `otelgrpc.NewServerHandler` (`/shared/tmp/ps2/dyn/PROPOSAL.md`, its appendix; the
walk paths in `/shared/tmp/ps2/dyn/trails-f14fc93.jsonl`). Pattern: producer-pins-type (E #94 7742502006,
7746664961). The ledger entries are in `/shared/tmp/ps2/dyn/grpc/ledger.md` (the lead merges them).

grpc is translated with its bodies from the model (`models/grpc`, `Code/google_golang_org/grpc.toml`), so a
type fact on a grpc type turns its methods into translated, pinned entries (`grpc.Assumptions` holds every
grpc type's `TypeAssumptions` and, through its `import_*` fields, `internal/status`'s, `errors`'s and
`context`'s). Every axiom here already takes `grpc.Assumptions` (or `context.Assumptions`): no class added.

## How the gate reads a type fact here, and its two limits

The recognizer (p2-pingate2, `etc/PinCheck.lean` "Type facts") reads a fact about a `GoInterfaceOk`
binder: `⌜x.ty = T⌝`, `⌜x = interface.mk T v⌝`, or `GoInterface.ok x = interface.mkOk T v`. The errors
and streams these specs describe are `GoInterface` values (`err`, `cs`, `st`) whose `GoInterfaceOk` is bound
*inside* a shared predicate (`statusErrOk err := □ ∀ e, ⌜err = ok e⌝ → ...`, `cliStreamIs cs := ∃ ci, ⌜cs =
ok ci⌝ ∗ ...`). A sibling fact `⌜err = interface.mkOk T v⌝` names no `GoInterfaceOk` and is not read. So
here a pin is written by stating the predicate **at the value**: `∃ l, ⌜err = mkOk T #l⌝ ∗ P (mkOk T #l)`,
which the recognizer reads inside `P` (`ok e = mkOk T #l`).

- **(G-1) Suggested gate rule:** read `⌜g = interface.mkOk T v⌝` for a `GoInterface` binder `g` as a
  substitution, so that an equation `g = GoInterface.ok x` in its scope gives `x.ty = T`. With it, the pins
  below would be pure facts beside the predicates (no restatement at the value), and the rows listed as
  findings for this reason (the stream errors, Serve's stream) would be one-line strengthenings.
- **(G-2) Suggested gate rule:** a method occurrence under `⌜methodSet T !! m = some _⌝ →` (`grpcErrMethodsOk`'s
  `Is`/`GRPCStatus` clauses) for a fixed `T` whose `TypeAssumptions.ptr_method_set` lacks `m` is vacuous. Without
  it, `io.EOF`'s `*errors.errorString` (no `Is` method) leaves `methods (ptr errorString.ty) "Is"` unpinned
  (`dyn-typed`), though the clause can never fire.

The gate keys rows by method name (`dyn .Error`), so a row clears only when every occurrence of that name in
the axiom is pinned; several rows below have one occurrence pinned and another left (listed).

## `grpc.ClientConn.Close.wp_proof` (Dc*: `.UpdateState`, `.ParseServiceConfig`)

- Occurrence: `grpcConn → grpcConnCore → connBuilderOk → Build's left side → grpcResolverCCOk`: the
  resolver wrapper grpc hands the builder (the three client axioms build the resolver on leaving idleness).
- Fix: `grpcResolverCCOk` (`InvDial.lean`) pins `⌜ii.ty = ptr ccResolverWrapper.ty⌝`. Evidence: the model's
  `exitIdleMode` passes `ccr := newCCResolverWrapper(cc)` (`models/grpc/model_clientconn.go:216,231`); grpc-go
  v1.84.0 `resolver_wrapper.go:89-90` (with a custom dialer or no proxy, etcd's case; otherwise
  `delegatingresolver.New`, `:92`, which the model does not have). `UpdateState`/`ParseServiceConfig` are the
  model's translated methods (`model_clientconn.go:150,183`).
- Callers: `ClientConn__exitIdleMode.lean` (the one maker, proved: `rfl`), `passthroughResolver__start.lean`,
  `EtcdManualResolver__Build.lean` (drop the fact).
- Result: both rows clear (for `Invoke` and `NewStream` too). No witness needed.

## `grpc.ClientConn.Invoke.wp_proof` (G2: `.Error`, `.Is`; Dc*: `.UpdateState`, `.ParseServiceConfig`)

- `.UpdateState`/`.ParseServiceConfig`: as `Close`.
- `.Error`/`.Is` of the error the invoker returns (`grpcInvokerOk`'s error arm; `grpcInvokerDone`'s error):
  fixed. The arm (its text unchanged) is `grpcAttemptErrArm`, stated at the error's dynamic type by
  `grpcAttemptErr`: a `*status.Error` or a `*errors.errorString` (`io.EOF`); `grpcInvokerDone`'s error
  (`grpcCanceledErr`, text unchanged) a `*status.Error`. Evidence (also in the docstrings): grpc-go v1.84.0
  `call.go:69-97`, `rpc_util.go:1129,1133-1157`, `clientconn.go:70`, `internal/status/status.go:125-130`;
  go1.27.3 `io/io.go:44`, `errors/errors.go:64-66`; the model `models/grpc/call.go:69-97`,
  `rpc_util.go:1132-1156`. Laws `grpcAttemptErr_arm`, `grpcCanceledErr_of_typed` give the old arms back.
- Callers: `Client__unaryClientInterceptor.lean` (two sites), `grpcdriver/PlainInvoke.lean` (`plain_Invoke`,
  `plain_Invoke_done`, statements unchanged), `QuePaxa/.../Proposer/Esp.lean` (statement unchanged).
- Still listed after this, findings:
  - `.Is` at `*errors.errorString` (the `io.EOF` alternative): no such method, the clause is guarded by
    `methodSet` (G-2).
  - `.Error` (and `.Is`) through `grpcInvokerOk → ctxOk ctx → ctxErrs → ctxErrsErr → Err's post →
    statusErrOk → grpcErrMethodsOk → Is's left side → descIs → errorMsgIs`: the caller's context's error,
    a fact the invoker *assumes* (`ctxOk` is its precondition) and would only pass back to `Is`; and
    `ctxErrShape` (in `ctxErrsErr`) excludes an `Is` method, so the clause is vacuous. A false positive
    (class P/Dp of the proposal): a witness or (G-2) clears it; no pin is possible (the context is any
    caller's).

## `grpc.ClientConn.NewStream.wp_proof` (G2: 14 rows)

- `.UpdateState`/`.ParseServiceConfig`: as `Close`.
- `.SendMsg`/`.RecvMsg`/`.CloseSend`/`.Context` (`grpcStreamerOk → cliStreamIs`): fixed. The streamer's
  success arm states the stream at `mkOk (ptr clientStream.ty) #l`. Evidence: `models/grpc/stream.go:395,446`
  (`cs := &clientStream{...}`, `return cs, nil`, the only success); grpc-go v1.84.0 `stream.go:465`. The four
  are the model's translated methods (`clientStream.TypeAssumptions`).
  Callers: `NewStreamNoIc.lean`, `Client__streamClientInterceptor.lean` (destructuring only).
- Findings (not fixed):
  - The stream's errors (`.Error`, `.Is`, `.Unwrap` through `cliStreamErr → statusErrOk`/`streamErr →
    errors.errorIsTree`): `cliStreamErr err E` is shared (28 files: etcd's interceptor's streams, the watch
    and lease clients). On this streamer `E = grpcErrShape` (`hasGRPCStatus err ∨ eofIs err`); with (G-1),
    `grpcErrShape` restated as `(∃ l, ⌜err = mkOk (ptr status.Error.ty) #l⌝) ∨ (∃ l, ⌜err = mkOk (ptr
    errorString.ty) #l⌝ ∗ eofIs err)` pins them with no caller change beyond `grpcErrShape`'s users. Without
    (G-1) it needs `cliStreamIs` restated with its errors at the value, a change to every stream proof.
    `.Unwrap` under `errors.errorWalkNode` is Perennial's `errorIsTree` walk over the tree's nodes (a
    `*status.Error` has no `Unwrap`: (G-2) again).
  - `Context()`'s context (`.Deadline`/`.Done`/`.Err`/`.Value`/`.cancel` under `isContext cx`): the model's
    `clientStream.Context` returns `cs.attempt.transportStream.Context()` or `cs.ctx`
    (`models/grpc/stream.go:649-657`), a `*valueCtx` or `*cancelCtx` chain depending on the path: a finite
    disjunction is possible but `cliStreamIs`'s `Context` clause is shared with etcd's interceptor's streams
    (another type). `.cancel` (`context.childCancelSpec`, the children of a `*cancelCtx`) is inside
    Perennial's `isContext`, shared by every context row (the ctx helpers' too): a Perennial-side fix
    (the children are the `context` package's own cancelers).
  - `.Error` through `ctxOk`'s `ctxErrsErr` (the caller's context): as `Invoke`'s, a false positive.

## `grpc.Server.Serve.wp_proof` (Dc*: 17 rows): findings, nothing changed

Each occurrence is a value Serve makes and hands a callback; none is fixable without restating a predicate
shared with N5's grpc_prometheus axioms or with every stream handler proof:
- **The stream** (`.RecvMsg`/`.SendMsg`/`.Context`, `grpcServes → grpcStreamRunOk → srvRawStreamIs st`): Serve
  passes a `*serverStream` (`models/grpc/server.go`, `processStreamingRPC`; grpc-go v1.84.0 `server.go:1307`).
  `srvRawStreamIs` already has `⌜rawStreamKey si⌝` (`si = mk (ptr t') #ls` for some `t'`), which the gate
  cannot read (the type names a bound variable). The producers of `srvRawStreamIs` are Serve (`*serverStream`)
  and grpc_prometheus's `StreamServerInterceptor` (`*monitoredServerStream`, go-grpc-middleware v2.3.4
  `interceptors/server.go:36`, N5's). Fix proposed: `rawStreamKey si := ∃ ls, si = mk (ptr serverStream.ty) #ls ∨
  si = mk (ptr monitoredServerStream.ty) #ls` (consumers, `StreamMapKey.lean`, need only pointer-ness: one
  lemma). The `serverStream` alternative is then pinned (translated, `grpc.Assumptions`); the
  `monitoredServerStream` one stays `dyn-typed` until go-grpc-middleware's `interceptors` package is translated
  and Serve takes its `Assumptions`. It changes N5's interceptor axioms' claims (true of the code): for the lead.
- **The stats handler's arguments** (`.Deadline`/`.Done`/`.Err`/`.Value`/`.cancel`, `.End`/`.AddEvent`/
  `.RecordError`/`.IsRecording`/`.SetAttributes`/`.SetStatus`, `.Error`/`.Is`: `srvStatsIs →
  grpcStatsHandlerOk → the four triples' left sides`): the contexts Serve passes `TagConn`/`TagRPC` are
  `*valueCtx` (`peer.NewContext`, `contextWithServer`: `models/grpc/server.go:991,1297`) and pinnable, but the
  ones it passes `HandleConn`/`HandleRPC` are what `TagConn`/`TagRPC` returned (the handler's own: their facts
  are passed through, pattern (a)), and the rows are keyed by method name, so pinning the first two clears
  nothing. The span rows (`trace.isSpan` in `statsCtxOk → grpcRunCtx → trace.spanCtxOk`) are the span otelgrpc's
  `TagRPC` stored: passed back, not made by Serve (pattern (a)). `End`'s error (`rpcEvIs`'s `End` arm,
  `statusErrOk v.Error'`): grpc's `toRPCErr` of the run's error (`*status.Error` or `io.EOF`), a field value:
  pinnable only by restating the arm at the value (with (G-1): a pure fact). Recorded, not changed: no row would
  clear (the context rows come back from `HandleRPC`).
- **The decoder's error** (`.Error`, `grpcRunNRMd → grpcDecOk → notHandlerErr → descIs → errorMsgIs`): grpc's
  `dec` returns the codec's `status.Errorf(codes.Internal, ...)` (`*status.Error`); restating `grpcDecOk`'s error
  at the value is possible (its provers: the model's `processUnaryRPC` path, an axiom), but `.Error` is also
  claimed through the stats handler's `End` and the stream errors above, so the row would not clear.
- **The stream errors' tree** (`.Unwrap`, `streamErr → errors.errorIsTree`): as `NewStream`'s.

## `otelgrpc.NewServerHandler.wp_proof` (G1: 16 rows)

- **Pinned:** the post states the handler at `mkOk (ptr otelgrpc.serverHandler.ty) #l` (otelgrpc v0.71.0
  `stats_handler.go:55,91`). Caller: `v3rpc/Server.lean` (destructuring only).
- **But `*serverHandler`'s methods are names only** (`serverHandler` is an axiomatized type: no
  `MethodUnfold`), so `.TagConn`/`.TagRPC`/`.HandleConn`/`.HandleRPC` are `dyn-typed`, unpinned: the rows stay.
  The trade, for the lead and E: (i) make the four methods trusted opaques (`otelgrpc.toml` `trusted`, their
  `.impl` opaque in `TrustedCode`) and restate `grpcStatsHandlerOk`'s four triples as four NEW method axioms
  over the opaques, each with a witness; a witness of `TagRPC`/`HandleRPC` needs a model of otel's spans and
  global providers (`newConfig` reads `otel.GetTracerProvider`, untranslated `internal/global`; the spans'
  `trace.isSpan` is sealed): "witness needs a shared model of `trace.isSpan`/`otelTracerOk`" (E's option (a));
  or (ii) leave them as a finding: N8's finding stands, now about a fixed type. `TagConn` (`return ctx`) and
  `HandleConn` (no-op) have trivial witnesses (`stats_handler.go:95-101`); not done here (they need the
  opaque conversion, N's).
- The other rows are not the handler's methods: `.Deadline`/`.Done`/`.Err`/`.Value`/`.cancel`/`.End`/... under
  `otelSrvOptOk → otelCfgStep → otelTracerProviderOk → otelTracerOk → Start's left side`: the context and span
  facts the handler passes its tracer's `Start` (the context `TagRPC` was given, extended by otel's
  `ContextWithRemoteSpanContext`, a `WithValue`: a `*valueCtx` made by otel's untranslated code). Pattern (a)
  for the facts it got from grpc; the `WithValue` link is otel's own (untranslated `propagation.Extract`).
  `.Error` through `rpcEvIs`: `HandleRPC`'s event, assumed (pattern (a)). Findings.

## Summary

| axiom | rows | cleared | how |
|---|---|---|---|
| `ClientConn.Close` | 2 | 2 | `grpcResolverCCOk` pins `*ccResolverWrapper` |
| `ClientConn.Invoke` | 4 | 2 | as `Close`; `.Error`/`.Is` pinned at the source but still listed (ctx false positive; `errorString.Is`, G-2) |
| `ClientConn.NewStream` | 14 | 6 | as `Close`; streamer's stream pinned `*clientStream` (4); errors, `Context()`'s context: findings |
| `Server.Serve` | 17 | 0 | findings (rawStreamKey proposal needs N5 and a go-grpc-middleware translation) |
| `otelgrpc.NewServerHandler` | 16 | 0 | type pinned; methods names only: trade recorded |

Checked: the p2-pingate2 gate (`etc/PinCheck.lean`, uncommitted there, run as a scratch copy) on this branch
after the targeted build: `dyn` concl rows `Close` 0 (was 2), `Invoke` `.Error .Is` (was 4), `NewStream` 8
(`.Deadline .Done .Err .Error .Is .Unwrap .Value .cancel`, was 14), `Serve` 17, `NewServerHandler` 16. Typed and
pinned: `*ccResolverWrapper.UpdateState/ParseServiceConfig`, `*clientStream.SendMsg/RecvMsg/CloseSend/Context`,
`*status.Error.Error/Is`, `*errors.errorString.Error`. Typed and unpinned (G-2: no such method, guarded by
`methodSet`): `*errors.errorString.Is`, `rpctypes.EtcdError.Is` (the `EtcdError` arm of `descIs`), and in
`Serve` `*errors.errorString.Unwrap` (pre). `NewServerHandler`: the four `*serverHandler` methods typed,
unpinned (names only), and `*status.Error.Error` unpinned there because the axiom takes only
`context.Assumptions` (adding `internal/status`'s would pin it, but `.Error` has other sources there).

**Correction (2026-12-15, coordinator-E #94 7753660214).** The `grpcStreamerOk` pin above (`*clientStream`) was false and is dropped from the batch. The chain always ends with `defaultStreamInterceptor`, whose stream is a `*clientStreamWrapper`. NewStream's four rows (`.CloseSend .Context .RecvMsg .SendMsg`) stay. See `grpc-streamer-wrapper.md`.
