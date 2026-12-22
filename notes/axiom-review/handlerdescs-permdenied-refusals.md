# `handlerDescs` gains the auth store's denial and `refusalDescs` (#101 item 6, 2026-12-22)

**Status.** coordinator-E approved the change in principle (#101 7957428359), with this note's client-side search owed
before landing (its point 2) and the four `EtcdServer` rows to be looked at again on the final text (its point 4, not yet
answered). This is the author's note, not a fresh review. The client-side search was made by etcd-grove-d4 and repeated
here by the author of the change, with the additions marked below.

## What changed

`handlerDescs` (`Proof/google_golang_org/grpc/InvGrpcBase.lean`) gains seven descriptions: `permissionDeniedDesc` and the
six of `refusalDescs` (`Proof/go_etcd_io/etcd/cache/v3/Base.lean`).

| description | who makes it |
|---|---|
| `etcdserver: permission denied` | handler: `auth/store.go:894,906,938`, through `togRPCError` |
| `etcdserver: user name is empty` | handler: `auth/store.go:430,876` |
| `etcdserver: invalid auth token` | handler: `auth/store.go:1102` |
| `etcdserver: revision of auth store is old` | handler: `auth/store.go:885` |
| `etcdserver: rpc not supported for learner` | the server's interceptor, `v3rpc/interceptor.go:53-54`, before the handler: proved unreachable |
| `there is no address available` | nobody |
| `there is no connection available` | nobody |

- `grpc.ClientConn.Invoke` claims more: an attempt's error with one of these descriptions is the handler's
  (`grpcInvokerOk`, `grpcAttemptErrArm`).
- `grpc.Server.Serve` moves both ways: a handler owes the caller's error outcome at more descriptions
  (`handlerErrOut`), and grpc's decode error is none of them (`notHandlerErr`; new only for the denial, since the
  refusals were excluded there already).

## Searches

Sources: grpc-go v1.84.0 (module cache); etcd's fork at the pin `a6650bcb13a0` (`git grep` over the whole tree,
`_test.go` excluded for etcd).

1. **grpc-go v1.84.0**: none of the seven full strings occurs, tests included. The bare words "permission denied" occur
   twice, both comments of a test file (`internal/xds/httpfilter/extproc/ext_proc_ext_test.go:2437,2564`).
2. **The two balancer strings in etcd**: one place, `client/v3/retry.go:92`, which compares an error's description with
   them (`isSafeRetryMutableRPC`). Nothing returns them.
3. **The five `etcdserver:` strings in etcd**: one place each, the `ErrGRPC*` variables
   (`api/v3rpc/rpctypes/error.go:62,69,73,75,88`); the package's lookup table and its client-side `Err*` copies are made
   from those.
4. **Uses of those variables on the client side** (`client/`, `cache/`, `pkg/`): `client/v3/retry_interceptor.go:163,170,346`
   only, each as an `errors.Is` target. `cache/` uses only `ErrFutureRev` and `ErrCompacted`; `pkg/` uses none.
5. **Status errors built on the client side**: none has one of the seven descriptions.
   - `client/v3/retry_interceptor.go:135`: a fixed text. `:368,370,372`: a context error's message.
   - `client/v3/watch.go:131`: wraps the server's `CancelReason` of a watch response, which is no `Invoke` error.
   - (Added by the author; not in the first search's list.) `client/v3/namespace/kv.go:72`, `ordering/kv.go:83`,
     `leasing/kv.go:95`, `mock/mockserver/mockserver.go:192`: fixed "not supported" texts. `naming/resolver/resolver.go:50,54`
     and `naming/endpoints/endpoints_impl.go:60,73,79`: texts beginning "resolver: " or "endpoints: ", and a
     `json.Marshal` error's message. All are returned by wrappers above the client, not by an attempt.
   - `cache/` and `pkg/` build none.

## Scope of the claim

- `grpcAttemptErrArm` is about one attempt of grpc's own `invoke`, below the client's interceptor chain. The
  interceptors are proved, so an error one of them made is their proof's matter, not this axiom's.
- The match is on the whole description: a transport error that only contains "permission denied" is not covered.
- The learner refusal is made before the handler, so it would break the claim if it were reachable. It is not:
  `newUnaryInterceptor.wp_proof` proves so (`EtcdServer.IsLearner.spec_static`; a full build passed at `ac4d34869c1`).
  A deployment with learners would need that string taken out.
- The searches are for literals and named variables. A description assembled at run time from pieces would escape them;
  none was seen in the places of point 5.
