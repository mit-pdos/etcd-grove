# #94 `dyn`, helper ctx2: the returned contexts of `WithRequireLeader`, `withVersion`, `tracing.Start` (2026-12-15)

Class G1 of the `dyn` design (E #94 7746664961, producer-pins-type 7742502006). Ledger entry: the dyn lead's merge
of `/shared/tmp/ps2/dyn/ctx2/ledger.md`.

Go evidence, the same for all three: each returns `context.WithValue(...)`, `&valueCtx{parent, key, val}` (go1.27.3
`src/context/context.go:728-738`), on every path.

| axiom | dyn methods (gate, `lean` f14fc93) | fix | Go evidence | witness |
|---|---|---|---|---|
| `WithRequireLeader.wp_proof` (`Spec/go_etcd_io/etcd/client/v3/WithRequireLeader.lean`) | `.Deadline .Done .Err .Error .Value .cancel` | post gains `⌜c.ty = ptr context.valueCtx.ty⌝`; the `WithCancel` triple in the post gains `⌜ctx'.ty = ptr context.cancelCtx.ty⌝` | etcd `client/v3/ctx.go:28-38` (both branches `metadata.NewOutgoingContext`), grpc v1.84.0 `metadata/metadata.go:243-245` (`context.WithValue(ctx, mdOutgoingKey{}, rawMD{md})`); `WithCancel`: `context.go:241-243,274-281` (`&cancelCtx{}`) | none (below) |
| `withVersion.wp_proof` (`Spec/go_etcd_io/etcd/client/v3/withVersion.lean`) | `.Deadline .Done .Err .Error .Is .Value .cancel` | post gains `⌜ci.ty = ptr context.valueCtx.ty⌝` | `client/v3/ctx.go:41-51`, `metadata.go:243-245` | none (below) |
| `tracing.Start.implOk` (N9a's conversion; `lean`: `tracing.Start.wp_proof`) | `.Deadline .Done .Err .Error .Is .Value .cancel` | NOT applied here (N9a owns the files): patch `/shared/tmp/ps2/dyn/ctx2/tracing-start.patch` adds `⌜ci'.ty = ptr context.valueCtx.ty⌝` to `tracing.Start.implSpec`; recommended NOT to apply (below) | k8s.io/component-base `v0.0.0-20261018214756-cd2c1afd246a` `tracing/tracing.go:33-44` (`return utiltrace.ContextWithTrace(ctx, utilSpan), &Span{…}`), k8s.io/utils `v0.0.0-20260626114624-be93311217bd` `trace/trace.go:317-319` (`context.WithValue(ctx, ContextTraceKey{}, trace)`) | N9a's (returns the given context) |

The three axioms already take `[context.Assumptions]`, which pin `*valueCtx`'s methods (`Deadline`/`Done`/`Err`
promoted from the embedded `Context`, `Value`, `String`: Perennial `Code/context.lean`, `valueCtx.TypeAssumptions`)
and `*cancelCtx`'s to their translated bodies. No class added, no trusted entry, no opaque, no new axiom.

## What the pin clears, and what it does not

Cleared (the method occurrences on the returned value's binder): `WithRequireLeader`'s `Done`/`Err`/`Value`/`Deadline`
transfers to `c` and `isContext ctx'` of the `WithCancel` triple; `withVersion`'s `ctxOk ci` (`isContext`/`ctxQuiet`/
`ctxErrs`: `Deadline`, `Done`, `Err`, `Value`).

Not cleared by a type pin (other binders, all passed through from the precondition, not claimed of the new value);
they stay `dyn` until a witness:
- `.cancel`: `context.childCancelSpec` (the `cancel` of a `*cancelCtx`'s children, `childrenInv`, inside `isContext`);
- `.Value` (`lam+`): `context.ctxChain`'s root case, a chain root of another type with its own `Value` spec, reached
  through `metadata.outgoingCtxOkC`/`ctxValue`;
- `.Error`/`.Is` (`all+`): `ctxErrs`' `statusErrOk` of the errors `Err()` returns;
- `.Error` (`ex+`): the package facts of `isPkgInit` (`rpctypesInit` → `statusErrOk` → `grpcErrMethodsOk`), class Dp.
So each method row of these that also occurs there (`.Value`, `.cancel`, `.Error`, `.Is`) stays; `.Deadline`, `.Done`,
`.Err` should clear (to be measured by the lead with the gate of p2-pingate2: the walk's trails are deduplicated, so
an occurrence on another binder not listed in `trails-f14fc93.jsonl` could keep one).

## Witnesses: none, a finding

`WithRequireLeader` and `withVersion` are names-only (an `unpinned` row each). Converting them (N pattern) only pays
with a witness, and no honest one is small:
- With the pin, the model must return a `*valueCtx`. Its post claims, for an arbitrary parent (`watchCtx`/`ctxOk`:
  `isContext` without `innerCancelCtx`, `ctxQuiet`, `ctxErrs`), that `Value(&cancelCtxKey)` and `parentCancelCtx` of
  the child do what the parent's do (`WithRequireLeader`), or `ctxOk` of the child (`withVersion`, whose `isContext`
  case needs the same). Perennial's `isContext_valueCtx*` need `innerCancelCtx parent`; `valueCtx.Value` walks
  `context.value`, which inlines `*cancelCtx`/`*timerCtx`/`*valueCtx` parents instead of calling their `Value`, so the
  transfer is a lemma about `value` over every parent shape (Perennial-level work: "witness needs valueCtx transfer
  lemmas for an arbitrary parent"). `withVersion` also needs `outMD ci (mdSet md …)` of the model's `rawMD`.
- Without the pin a model returning the parent fails too (`c.ty ≠ stopCtx`, `outMD … (mdSet …)`).
N follow-up: convert both with a witness once those lemmas exist (or prove them from their bodies, translating
grpc's `metadata.Pairs`, `MD.Set`, `NewOutgoingContext`; `MD.Copy` and `FromOutgoingContext` already are).

`tracing.Start`: N9a's witness (the model returns the given context and a fresh `Span`) proves `implSpec` in every
instance, which by the gate's rule 3 clears all of the axiom's `dyn`/`dyn-cb` rows already. The type pin would
invalidate that witness (the model must then return a `*valueCtx`, and its `ctxOk`/`ctxErrClient`/`k8sCtxOk` over an
arbitrary `ctxOk` parent need the same transfer lemmas, plus `valueAt`/`libCtxOk` of a `*valueCtx`), turning the
`Value`/`cancel`/`Error`/`Is` rows back into findings. Recommendation: keep N9a's version; the patch is kept for when
those lemmas exist.

## Callers adjusted (intro patterns only: one more pure conjunct discarded)

- `Proof/go_etcd_io/etcd/client/v3/NewLeaseFromLeaseClient.lean` (two `WithRequireLeader` calls and two `WithCancel`
  triples);
- `Proof/k8s_io/apiserver/pkg/storage/etcd3/store__Watch.lean`;
- `Proof/go_etcd_io/etcd/client/v3/Client__streamClientInterceptor.lean`, `Client__unaryClientInterceptor.lean`
  (`withVersion`).
No top-level statement changes.
