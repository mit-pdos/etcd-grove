# pinE helper ctxerr (2026-12-16): the dynamic type of a context error (`ctxErrsErr`)

Branch `p2-pinE-ctxerr/2026-12-16`, off `p2-pinE` `6136ea41a91`. etcd-grove#94, the `dyn` rows
`dyn withVersion.implOk .Error`, `dyn-cb withVersion.implOk .Is` (and the same paths in every axiom whose statement
reaches `ctxOk`'s `ctxErrs` case or `ctxErrClient`).

## The change

`ctxErrsErr` (`Proof/google_golang_org/grpc/InvGrpc.lean`) and its copy `ctxErrClient`
(`Proof/go_etcd_io/etcd/client/v3/InvKVConn.lean`), the post of `ci.Err()`:

- claims more: a non-nil error is `*errors.errorString` or `deadlineExceededError` holding `{}` (until then only
  the implication `e.ty = deadlineExceededError → e.v = {}`);
- `statusErrOk err` moves from its own wand premise into the non-nil disjunct, beside that type fact. The gate
  takes a type fact into account where it is in force (a conjunct beside the occurrence, a wand's left side
  enclosing it), not in a sibling wand's left side, and learns nothing from `err = nil`; so a separate typing
  premise could not type `statusErrOk err`. `⌜clientErr err⌝` and `errCellOk err` (no methods) stay where they were.
  `ctxErrRet_split` (InvGrpc) gives consumers the former shape.

Go evidence (go1.27.3 `context/context.go`): `:168` `var Canceled = errors.New("context canceled")` (an
`*errors.errorString`); `:172` `var DeadlineExceeded error = deadlineExceededError{}`. Producers: Perennial's
context model (`ctxErrClientAllW_of`, `ErrorsNewOk.lean`: the error is `Canceled`'s or `DeadlineExceeded`'s
value, from `context`'s package fact), k8s's `channelContext.Err` (`wait.go`: returns `context.Canceled`;
`chanCtx_ok`, `ChanCtx.lean`, `canceledOk_of_init` now states the `*errorString` type), and the `nil`-only
producers (`ctxErrClient_quiet`, `ctxErrClient_todo`, `ctxErrClient_background`).

Consumers adjusted (same facts via `ctxErrRet_split`, or a dropped binder): `ContextError.lean`,
`watchGRPCStream__openWatchClient.lean`, `waitRetryBackoff.lean`, `canceledByCaller.lean`,
`Client__unaryClientInterceptor.lean`, `lessor__recvKeepAliveLoop.lean`, `watcher__RequestProgress.lean`.
No axiom statement other than through these definitions, no top-level statement changes.

## Measured (`/shared/tmp/ps2/pinE/pinone.sh`, `TRACE=1`, on `Perennial.EtcdGrove.withVersion.implOk`)

Before: `.Error` via `ctxOk > ctxErrs > ctxErrsErr > errorMsgIs` (direct) and `> statusErrOk > errorMsgIs`,
`> statusErrOk > grpcErrMethodsOk > descIs > errorMsgIs`; `.Is` via `ctxErrsErr > statusErrOk > grpcErrMethodsOk`.
After: no untyped occurrence through `ctxErrsErr`; it now yields `*errors.errorString.Error` and
`context.deadlineExceededError.Error`, typed and pinned. What is left of `.Error`/`.Is` is the
`rpctypes_is_pkg_init_inst > rpctypesInit > … > statusErrOk > grpcErrMethodsOk > descIs` path (helper isclause's
Fix A), so the rows clear once that lands.

## Not done: `withVersion` and `WithRequireLeader` over their bodies

`/shared/tmp/ps2/pinE/ctxerr/UNPROVABLE.md`: `withVersion.spec`'s post `ctxOk ci …` for the new `*valueCtx` does
not follow from `ctxOk ctx cd` (the `isContext` case needs `innerCancelCtx`; the `ctxErrs` case needs
`ctxWithCancelOk` in chain form), and `WithRequireLeader.implSpec`'s `Value`/`parentCancelCtx` transfers run
`context.value(ctx, …)`, which a WP fact about `ctx.Value` does not describe for `context`'s own types.
