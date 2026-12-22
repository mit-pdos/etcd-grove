# Axiom review: `grpc.ClientConn.Invoke.wp_proof` and a resolver whose `Build` fails

Found by the axiom review of `handlerDescs` (2026-12-22, finding 1); fixed 2026-12-22 on
`d4-resolverbuild/2026-12-22` (coordinator-E, #101 7958663069 and 7958734360). A bug of this repository's own
specs, not of grpc-go or etcd. Go: grpc-go v1.84.0, go1.27.3.

## Verdict: FALSE, refuted in Lean and in Go; fixed

The contract of a dial's resolver, `grpcResolverAt` (`Proof/google_golang_org/grpc/InvDial.lean`), let `Build`
return any error whose `Error()` returns (any error at all in its first text). `ClientConn.Invoke`'s axiom says that
an error whose description is in `handlerDescs` is one the method's handler returned. So a program could name a
description in its own resolver and conclude that a handler had run. False on `lean` since
`grpcResolverAt` was written as a definition (`c50822e87ce`, 2026-12-02; before, it was an opaque predicate).

**Go.** A failed `Build` reaches `updateResolverStateAndUnlock(State{}, err)` (`clientconn.go:415`), and with no
balancer yet, gracefulswitch's `base.NewErrPicker(err)` (`internal/balancer/gracefulswitch/gracefulswitch.go:210`),
with no prefix. `picker_wrapper.go`'s `pick` returns a status error as it is, and any other as
`status.Error(codes.Unavailable, err.Error())`. The builder therefore also chooses the error's dynamic type.

**The program**, `examples/axiomcx/resolverbuild`: `Main` dials with a builder that fails with `compactedDesc`,
calls `Invoke`, and panics if the description is that one. There is no server. It panics (`TestMain_`);
`TestBuildError` measures plain errors, status errors and a program's own type with `GRPCStatus`, for `Invoke` and
`NewStream`, with and without `WithNoProxy`.

**Lean**, on unmodified `lean` (`f4bd5da9c21`), with that program translated: `{{ isPkgInit grpc, insecure, status }}
Main() {{ True }}`, so no panic, is proved with no `sorry`. `#print axioms`: Lean's three,
`grpc.ClientConn.Invoke.wp_proof`, `pbStringValueT_reqReg`, `pbStringValueRT_repReg` and `strings.ToLower.implOk`.
The steps: the builder meets `grpcResolverAt` at `addrs := []` (`failing_resolverAt`, from Lean's axioms alone), so
the proved `NewClient` gives a connection at no address; `Invoke` at `Spec := True` and a handler-error predicate
`False` (its obligation is per address, so empty) then excludes the description. The translation and the proof are not in the
repository (the program no longer has the proof): `/shared/tmp/etcd-grove-d4/dec22/resolverbuild/Refutation.lean`.

## The fix

`grpcResolverAt`'s `Build` returns no error: its post is `⌜err = nil⌝ ∗ grpcResolverBuilt res S`. The one resolver
the closed theorems dial with, etcd's `EtcdManualResolver`, never fails (`etcdResolver_grpc`). `connBuilderOk`, the
same contract inside a connection (`grpcConnCore`), is tightened in the same way, so that `grpcConn` says it too:
`NewClient` proves it from `grpcResolverAt`, or of grpc's passthrough builder, which fails only on an empty endpoint,
excluded on both of `NewClient`'s passthrough arms.

## The paths that remain (by reading)

- A builder's `Build` error: only through `connBuilderOk`, which `NewClient` alone produces. Closed.
- `ReportError` called inside `Build`: `grpcResolverCCOk` gives no spec for it, and its proved spec
  (`ccResolverWrapper__ReportError.lean`) needs `ccrOk`, which `Build` is not given.
- grpc's proxy wrapper (`delegatingresolver`): returns the target builder's result unwrapped, or its own errors
  prefixed `delegating_resolver: `.

## The model

`models/grpc/model_clientconn.go` prefixed a failed `Build`'s error with `name resolver error: `, which grpc-go does
only once a balancer exists (`pickfirst.go:206`). That hid this bug from the model. Fixed on
`d4-resolverbuild-model/2026-12-22` (`models/README.md`, "A resolver's error before its first state"), with
`grpcdifftest`'s `TestResolverErrors` against grpc-go v1.84.0.
