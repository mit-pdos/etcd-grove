# #94 `dyn`, helper ctx1: the G1 context producers (2026-12-15)

Design: `/shared/tmp/ps2/dyn/PROPOSAL.md` (E #94 7746664961; producer-pins-type, 7742502006). Ledger entry
(for the lead to merge): `/shared/tmp/ps2/dyn/ctx1/ledger.md`. Go source: go1.27.3 `src/context/context.go`;
otel `go.opentelemetry.io/otel/trace` v1.47.0 (etcd's `go.mod`; translated from the fork, `etc/goose.py`).

Every row below is class G1 (the post claims methods of a context the axiom returns). The three
context axioms already take `[context.Assumptions]`, whose `valueCtx`/`cancelCtx`/`timerCtx`
`TypeAssumptions` pin `Deadline`, `Done`, `Err`, `Value` (and `cancel`) of the three pointer types to
their translated bodies (Perennial `Code/context.lean`, `ptr_*_unfold`): a type equation in the post is
all the gate needs for the occurrences on the returned context. No new trusted entry, no new axiom,
no opaque, no witness (the functions are translated: a witness would be a proof).

## `context.WithValue.wp_proof` (dyn `.Deadline .Done .Err .Value .cancel`)

- **Prove instead?** Perennial now translates and proves `WithValue` (`Perennial.context.WithValue.wp_proof`,
  post: the new `*valueCtx`'s three fields, `↦□`). This axiom's post is far stronger (`txnCtx`,
  `isContext`, `ctxInMD`, `ctxTraceIs` and a `Value` triple of the new context, each from the parent's).
  Perennial's `isContext_valueCtx_of` needs `innerCancelCtx parent`, which this spec's `isContext parent`
  premise does not give (`parentCancelCtx(c')` reaches `context.value(parent, &cancelCtxKey)`, which reads
  a special-type parent's fields instead of calling its `Value`), so the proof is not small: not done.
  **Follow-up:** prove it over Perennial's spec (needs `innerCancelCtx`/`ctxValue` of the parent in the
  premise, or a lemma deriving `value(parent, ·)` from `isContext parent`), which also clears the rows below.
- **Fix:** each of the three existentials over the new context gains `⌜c'.ty = ptr context.valueCtx.ty⌝`
  (`context.go:738`, the only return of `:728-739`).
- **Residual rows (not on `c'`):** `.Value` of a `ctxChain` root (`metadata.ctxInMD c' md`: the chain's
  last link, "a context of another type with its own `Value` spec", inherited from the parent's
  `ctxInMD`) and `.cancel` of a `*cancelCtx`'s children (`childCancelSpec`, reached from `isContext`'s
  `"#HValue"` → `isCancelCtxAny`). Their receivers are bound inside Perennial's predicates, not the
  returned value; no type equation names them. They are pass-through (the parent's premise supplies
  them); a proof of the axiom clears them.
- Callers: `lessor__KeepAlive`, `EtcdServer__Put`, `EtcdServer__Txn` (2 sites), `traceutil/EnsureTrace`,
  `apply/AuthStepsX` (2 sites): an intro pattern gains `-` (the inner `isContext` existential too, in
  `Put`/`Txn`). `applierV3backend__Authenticate` needed nothing.

## `context.WithCancelValCtx.wp_proof` (dyn `.Deadline .Done .Err .Error .Value .cancel`)

- Receivers: `.Deadline .Done .Err .Value` are on the returned `ctx'` (`isContext ctx'`); `.cancel`
  is a child's (`childCancelSpec`, as above); `.Value` also at the root of `metadata.outMD ctx'`'s chain
  (as above); `.Error` is on neither: it is in the precondition's `isPkgInit` of clientv3 (rpctypes'
  `grpcErrMethodsOk` → `descIs` → `errorMsgIs`), class Dp (package facts), not this axiom's to fix.
- **Prove instead?** No: `valCtx` is not a `*cancelCtx` chain, so `propagateCancel` takes its goroutine
  branch, which Perennial does not model (`notes/perennial-changes.md`).
- **Fix:** the post gains `⌜ctx'.ty = ptr context.cancelCtx.ty⌝` (`context.go:241-243`: `withCancel`,
  `:274-281`, returns `&cancelCtx{}` on every path).
- Caller: `watcher__newWatcherGRPCStream` (pattern gains `-`).

## `v3rpc.wp_WithTimeout_weak` (dyn `.Deadline .Done .Err .Value`)

- **Fix:** the post gains `⌜ctx'.ty = ptr context.timerCtx.ty ∨ ctx'.ty = ptr context.cancelCtx.ty⌝`:
  `WithTimeout` → `WithDeadline` (`:704-706`) → `WithDeadlineCause` (`:626-628`), which returns
  `WithCancel(parent)` when the parent's deadline is earlier (`:637-640`, a `*cancelCtx`) and otherwise
  `c := &timerCtx{..}` (`:641-643`), returned at `:648` and `:657`. Both types' methods are translated
  and pinned by `context.Assumptions`.
- **Residual:** `.Value` at the root of `ctxValueFrom parent ctx'`'s chains (as above).
- Caller: `EtcdServer__LeaseRenew` (`renew_forward`, pattern gains `-`).

## `traceutil.Tracer.Start.wp_proof` (dyn `.AddEvent .Deadline .Done .End .Err .IsRecording .RecordError .SetAttributes .SetStatus .Start .Value .cancel`): **finding, not fixed**

- `.Start` is claimed of an arbitrary `tr` (the premise is only `Tracer ↦□ GoInterface.ok tr`): the
  axiom claims the `Start` method of whatever tracer type the variable holds. The variable holds otel's
  no-op tracer, a `noop.Tracer` (`traceutil`'s translated initializer: `noop.NewTracerProvider().Tracer(..)`),
  but (1) no fact carries that type (`traceutilInit`, `srvReqInit` and `v3rpc.watchPkgVars` say `∃ tr`),
  and (2) `noop.Tracer.Start` is names-only (`Code/go_opentelemetry_io/otel/trace/noop.toml`), so
  even `methods noop.Tracer.ty "Start"` would stay unpinned (`dyn-typed`).
- The returned context's type set is not one type: the no-op tracer returns `ctx` itself when `ctx`'s
  span has a non-zero span context and is not recording (otel v1.47.0 `trace/noop/noop.go:61-65`), else
  `trace.ContextWithSpan(ctx, span)` = `context.WithValue(parent, currentSpanKey, span)`
  (`noop.go:72`, `trace/context.go:13-15`), a `*valueCtx`. So `ctx'` is `ctx` (any type) or a
  `*valueCtx`: the gate's type facts cannot name the first alternative. The span is `noop.Span`
  (`noop.go:67`, `:70`) or `ctx`'s own span (`noop.go:64`, any otel span type): `trace.isSpan sp`'s
  `End/AddEvent/RecordError/IsRecording/SetAttributes/SetStatus` are likewise not one type.
- **Route (follow-up, not small):** pin `tr.ty = noop.Tracer.ty` in `traceutil`'s init fact (generated
  by `etc/gen-init.py`: its `SPECIAL` entry) and in `srvReqInit`/`watchPkgVars`, take it in the
  premise; translate `noop.Tracer.Start` with its body (and `Span.SpanContext/IsRecording`,
  `SpanContext.Equal`, `trace.ContextWithSpan`); then prove this spec for the no-op tracer over
  `trace.SpanFromContext`'s spec and Perennial's `WithValue` (the `ctx`-itself branch is the
  identity; the `*valueCtx` branch needs the same context facts as `WithValue`'s follow-up above).
  That retires the axiom rather than pinning it.

## Measured (pingate2's uncommitted `etc/PinCheck.lean`, copied to `.scratch/`, on this branch)

The gate now reads the returned context's methods as pinned `dyn-typed` entries:
- `WithValue`: `*valueCtx.{Deadline,Done,Err,Value}`. Still `concl` dyn: `.Value` (`ctxChain._f`)
  and `.cancel` (`childCancelSpec`).
- `WithCancelValCtx`: `*cancelCtx.{Deadline,Done,Err,Value}`. Still `concl` dyn: `.Value`
  (`ctxChain._f`) and `.cancel` (`childCancelSpec`), plus `.Error` (`errorMsgIs`, under clientv3's
  `isPkgInit` in the precondition: class Dp).
- `WithTimeout_weak`: `*timerCtx`/`*cancelCtx` `.{Deadline,Done,Err,Value}`. Still `concl` dyn: `.Value`
  (`ctxChain._f`).
- `Tracer.Start`: unchanged (the finding above).

The leftover `.Value`/`.cancel` rows appear in every axiom whose post states `isContext`/`ctxValue`
of a new context. They are a gate question for the lead, not something a type equation here can fix.
Either the gate learns that these receivers sit inside Perennial's context predicates and come from
the premise, or the axioms get proved.
