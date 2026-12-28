# `context.madeCancelCtx` as a definition: the three axioms whose meaning moves (2026-12-28)

(Later on 2026-12-28: `v3rpc.wp_WithTimeout_weak` is a theorem, `v3rpc.wp_WithTimeout_srv`, over Perennial's
`wp_WithTimeoutX`, which closes point 3 below; `madeCancelCtx` is that model's `isCancelCtxOfX` with its errors
hidden, and `MadeCancelCtxAlloc.lean` is gone: Perennial's `cancelCtx_allocX`.)

`93405ceaec2` replaces the opaque `context.madeCancelCtxRaw` and the axiom
`context.madeCancelCtx_of_isCancelCtx` by a definition (`Proof/context/MadeCancelCtx.lean`): the lock
invariant of `c.mu`, the invariant of the cells `done` and `err`, and `isClosedchanInit`, for some errors
`E` that `c` stores. Three axioms reach it. Author's review; go1.27.3.

## Where it occurs

`etc/polwalk.py -v madeCancelCtx` (317 axioms walked, 3 reach it, none inside an invariant):

| axiom | sign | through |
|---|---|---|
| `leasehttp.ClientDo.implOk` | `-` (premise) | `leasehttp.doReqP`, `v3rpc.ctxDoneErr` |
| `leasehttp.transportErr_notLeaseNotFoundP` | `-` (premise) | `v3rpc.ctxDoneErr` |
| `v3rpc.wp_WithTimeout_weak` | `+` (post) | `v3rpc.ctxChildErr` |

In each predicate it occurs twice: `"#HValue"` (`madeCancelCtxAny`) and `"#HParentCC"`.
`wp_WithTimeout_weak`'s premise has Perennial's `isCancelCtx` (`srvCtxWeak`), not `madeCancelCtx`.

## The two premises

A premise claims less only if its new text is stronger. An opaque has no text to compare, so the question
is whether Go is right for every `c` the definition admits. What the two axioms' Go does with the found
`*cancelCtx`:

* `context` reads and writes it (`parentCancelCtx`, `propagateCancel`, `removeChild`, `Cause`) under its
  `mu` or by its atomic cells, which is what the definition's two invariants give. A child is cancelled
  with its stored error, which is typed, so not nil.
* net/http does not return its stored error. This matters because the definition, as the opaque's
  docstring did, leaves that error (`E`) unconstrained, and neither `ctxDoneErr` nor `ctxCauseOk` bounds
  it. HTTP/1 returns `context.Cause` of its own child (`net/http/transport.go:675, 698, 1640, 1651, 2643,
  3139`), bounded by `ctxCauseOk`. HTTP/2 is given the caller's request, not the child's
  (`:723`; `internal/http2/transport.go`, `ctx := req.Context`), so its `ctx.Err()` is the caller's
  context's, bounded by `"#HErrDone"`. The dial context is detached (`WithoutCancel`, `:1596`), and
  `waitForAvailability`'s `ctx.Err()` (`:2990`) runs only on a `ClientConn` (`:2999`).
  `TestFoundErrNotReturned` has a context whose found `*cancelCtx` stores `lease not found`: a child's
  `Err()` is that error, and `Client.Do`'s is `Canceled` on both protocols.

So neither needs more than the definition gives. A future consumer that returns the `Err()` of a context it
makes over `ctx` would need `E` bounded.

## The two posts

Both are of the same `*cancelCtx`, the one embedded in the context `WithTimeout` returns. There are two
places where Go allocates it (go1.27.3 has no `newCancelCtx`):

| case | allocation | then | `P` | `R` |
|---|---|---|---|---|
| the parent's deadline is not earlier | `WithDeadlineCause`'s `&timerCtx{…}` (`context.go:641`) | `c.cancelCtx.propagateCancel(parent, c)` (`:644`) | `True` | `timerR c` |
| it is earlier (`WithCancel(parent)`, `:639`) | `withCancel`'s `&cancelCtx{}` (`:278`) | `c.propagateCancel(parent, c)` (`:279`) | `True` | `True` |

What is proved about them:

1. **The allocation gives exactly this invariant, at any `E`**: `context.madeCancelCtx_alloc`
   (`Proof/context/MadeCancelCtxAlloc.lean`, no axiom), from the zero `cancelCtx` and `isClosedchanInit`.
   Perennial's proofs of `withCancel` and `WithDeadlineCause` take the same step at `E := isCtxErr`
   (`cancelCtx_allocA`, `cancelCtx_alloc`).
2. **The code keeps it, at `E := isCtxErr` only**: Perennial's `context.WithDeadlineCause.wp_proof` and
   `context.WithCancel.wp_proof` (over the translated bodies, with `propagateCancel`, `cancel` and
   `removeChild`) give `isContext` of the child, so `isCancelCtx`, so `madeCancelCtx`
   (`madeCancelCtx_of_isCancelCtx`). This covers an `isContext` parent, and `Background()` (`bg`;
   `wp_WithDeadlineCause_Background_of`).
3. **Not proved: that the code keeps it over a weak parent** (`bg = false`), where `E` must be
   `isCtxErr ∨ noLeaderErr`: a child of etcd's wrapper made once the wrapper is done stores
   `ErrGRPCNoLeader`. No theorem of Perennial's applies: `cancel`'s spec and `childCancelSpec` ask for
   `isCtxErr err`. The reason to believe it is that `cancel`, `propagateCancel` and `removeChild` look at
   the error only to compare it with nil, and pass it on. Perennial's context specs with the errors a
   parameter (P1) prove this case and delete the axiom.

Point 3 is a gap in the proof, not a new claim: before, the axiom's post gave an opaque of the same
meaning.

## `ErrGRPCNoLeader` is stored as an error, never as a cause

For P1's error sets. `ErrGRPCNoLeader` enters by `ssWithCtx.ctx.Cancel(rpctypes.ErrGRPCNoLeader)`
(etcd `server/etcdserver/api/v3rpc/interceptor.go:342`), which sets the wrapper's `cancelReason` (`:290`)
and then cancels its embedded `*cancelCtx` with `(Canceled, nil)` (`:292`).

* **As an error:** the wrapper's `Err()` returns `cancelReason` (`:300-301`), and a child made once the
  wrapper is done stores it (`propagateCancel`, `child.cancel(false, parent.Err(), Cause(parent))`).
* **As a cause:** never stored. That arm runs once the wrapper's Done channel is closed. `cancel` sets
  `cause` (`context.go:563`) before it closes the channel, under the `mu` that `Cause` takes, so
  `Cause(parent)` is the embedded `*cancelCtx`'s `Canceled`. `Cause(wrapper)` *returns* `ErrGRPCNoLeader`
  only between `:290` and `:292`, when the embedded cause is still nil and `Cause` falls back to `Err()`.

`TestNoLeaderStored` reads the `cause` fields. So `srvErrs` should be `err := isCtxErr ∨ noLeaderErr` and
`cause := isCtxErr`.

Go evidence: `madecancelctx-definition/` (`GOTOOLCHAIN=go1.27.3 go test ./...`).

## grpc's run context: errors and causes are `Canceled` or `DeadlineExceeded`, whatever ended the call

`grpcRunCtx`'s conjunct `v3rpc.ctxStdCause` (2026-12-28) says that every error and cause the run context
stores is one of context's two. **Do not narrow it by how the call ended**: a request that passed its
deadline may store `Canceled`. grpc v1.84.0 starts two timers for a `grpc-timeout`: the context's own
(`internal/transport/http2_server.go:537`, `context.WithTimeout`), which stores `DeadlineExceeded`, and the
transport's (`:607`, `internal.TimeAfterFunc`), which closes the stream and so calls `s.cancel`, which
stores `Canceled`. Whichever fires first decides. Measured: `Canceled` in 2 of 10 runs of
`TestRunCtxServerDeadline` over grpc's HTTP/2 (go1.27.3, `-race`), `DeadlineExceeded` in 10 of 10 through
`ServeHTTP`, whose transport has no second timer.

`GracefulStop` also differs between the two transports (`TestRunCtxEnds`). Over `Serve` it lets the handler
finish: its context is not cancelled until the handler returns. Through `ServeHTTP`, etcd's shared listener
(`grpcHandlerFunc`), `serverHandlerTransport.Drain` is `ht.Close` (`handler_server.go:482-484`), so the
context of a running handler is cancelled at once, with `Canceled` as error and cause. It does not panic.
