# `handlerDescs` with permission denied and the refusals: soundness review

**Reviewed commit**: `69f7acd68e4` (branch `d4-errwhy/2026-12-22`), against `origin/lean` `f4bd5da9c21`. The branch
moved to `b0c2d985fe4` during the review; that diff changes nothing in `Proof/google_golang_org/grpc`,
`Spec/google_golang_org/grpc` or `Proof/go_etcd_io/etcd/cache/v3/Base.lean`. gRPC v1.84.0, go1.27.3, etcd `a6650bcb13a`.

**Change**: `handlerDescs` (`InvGrpcBase.lean:179`) gains seven strings: `permissionDeniedDesc` and the six `refusalDescs`.

## Verdicts

| Axiom | Verdict | Caused by the new strings? |
|---|---|---|
| `grpc.ClientConn.Invoke.wp_proof` | **False of real gRPC** (finding 1): Go panic run; the Lean no-panic proof is argued on paper, **not checked by Lean** | **No.** Same hole on `origin/lean` with the old strings. The new strings add more false instances |
| `grpc.Server.Serve.wp_proof` | **Survives** the attacks tried | No new hole found |

etcd's own client does not reach finding 1 (its resolver's `Build` does not fail in practice, below).

## Finding 1: a resolver whose `Build` fails chooses the description (pre-existing)

**The contract allows it.** `grpcResolverAt` (`InvDial.lean:316-326`) lets `Build` return
`∃ e, err = ok e ∗ fmt.stringMethodSpec e "Error" ∗ S`: any error whose `Error()` returns. Nothing constrains the text.

**What Go does** (v1.84.0):
1. `NewClient` does not build the resolver; the first RPC does (`stream.go:316`, `idle.go:193-206`), and `idler.ExitIdleMode`
   drops the error (`clientconn.go:382-386`).
2. `exitIdleMode` passes `Build`'s error to `updateResolverStateAndUnlock` (`clientconn.go:415`, `:817-823`).
3. No balancer exists yet, so `gracefulswitch.go:205-213` installs `base.NewErrPicker(err)`, with no prefix.
4. `picker_wrapper.go` `pick`: a plain error becomes `status.Error(codes.Unavailable, err.Error())`; a status error is passed
   through unchanged (codes gRFC A54 restricts are rewritten).

Without a proxy `delegatingresolver.New` returns the target builder's `Build` result unwrapped.

**Why the repository's model hides it.** `models/grpc/model_clientconn.go` (`getTransportConn`) returns
`"name resolver error: %v"`. Real gRPC adds that prefix only in `pickfirst.go:206`, when a balancer already exists. So the
axiom may hold of the translated model while being false of the library: **proving it over the model would not find this.**

**The program** (`gotest/cx/main.go`, output `gotest/cx/out.txt`): a builder with `Scheme() = "evil"` and
`Build = nil, errors.New("etcdserver: permission denied")`; `NewClient("evil://h/x", insecure, WithResolvers(b))`; one
`Invoke`; panic if `status.Convert(err).Message()` is that string. **No server.** It exits 2, `panic: no handler exists`.

**Why the axioms say it does not panic** (paper derivation):
- `addrs := []`, `S := True`. The builder meets `grpcResolverAt`: scheme lower case (`grpcSchemeOk`), no
  `AuthorityOverrider`, `Build` in the error arm. The target meets `grpcTargetHostOk` and the options `dialOk` and
  `dialCredsInsecure`. `NewClient.spec` then gives `grpcConn conn [] [] [] Ok`.
- `isGrpcRpcsMd [] _ _` is `True` (`InvGrpc.lean:124-126`), so any `Spec` will do. Take `Spec := fun _ _ _ _ => True`,
  `Φ := fun _ => False`, `Ψe := fun _ => False`; the premise `∀ md, … -∗ Spec md m Φ Ψe` is trivial.
- `grpcInvokerOk` (`:959`): on success, `Φ m' = False`. On error, `grpcAttemptErrArm` (`:819-826`) gives `descIs err d` and
  `d ∈ handlerDescs -∗ False`. `status.Convert.spec` takes that same `descIs err d` and makes `Message()` return `d`. So the
  message is not a listed string and the panic branch is dead.

Using `[]` is only the shortest route. `TestBuildError` does the same with a real server whose handler never fails:
the handler ran 0 times.

**Old and new strings** (`TestBuildError`, `out-build.txt`): all 9 strings tried panic: 2 old (`compactedDesc`,
`authNotEnabledDesc`) and the 7 new. The definitions and specs in the argument are byte-identical on `origin/lean`.
The six refusals were already exposed for non-refusing methods, by the arm's separate `d ∉ refusalDescs` conjunct
(`isGrpcRpcsNR [] _` is also `True`).

**Also false by the same route**: `grpcAttemptErr` says the error is a `*status.Error` or an `*errors.errorString`. A
`Build` error of a program's own type with `GRPCStatus()` comes back as that type (measured). Pre-existing.
`ClientConn.NewStream.wp_proof` is an axiom over the same connection and is probably affected; not analysed.

**etcd**: `EtcdManualResolver.Build` (`client/v3/internal/resolver/resolver.go`) fails only if gRPC rejects the constant
round-robin config, and its Lean contract is proved (`ResolverAt.lean`).

**Proposed fix (not applied; a trusted-statement change)**: drop the error arm of `Build` in `grpcResolverAt`, or require
of the error a stable description outside `handlerDescs ++ refusalDescs` and no `GRPCStatus` method. The first looks
cheapest: from a grep, the only builder proved to meet `grpcResolverAt` is etcd's. Fix the model's prefix too.

## Finding 2: a `grpc-status-details-bin` trailer overrides the message (latent, pre-existing)

A handler that calls `grpc.SetTrailer` with a marshalled status holding a listed string, and returns another message with
the same code, makes the client see the listed string (measured; `internal/status/status.go` `NewWithProto`,
`http2_client.go:1685`). `SetHeader` does not do it (measured). I found no way to prove such a handler today: nothing
gives a fact about `ctx.Value(streamKey{})`, and `srvHdrLk` keeps the trailer map nil. But `SetTrailer` has a translated
body, so this rests on a missing fact, not a stated premise. Recommend stating the exclusion explicitly. It affects both
axioms and is string-independent.

## Finding 3: docstrings of the new definitions (new; no effect on soundness)

- `permissionDeniedDesc`: says the principal has a current revision, citing `auth/store.go:938`; that denial is in
  `IsAdminPermitted`, which does not check the revision.
- `userEmptyDesc`: says revision 0, citing `:926`, which tests an empty user name. It omits `v3_server.go:586, 618, 714,
  767, 1291` and `v3rpc/auth.go:202`.

## Attacks

"Measured" = `gotest/descs_test.go`, `out.txt`, with each of the 7 new strings unless noted. Hit = client got the exact string.

| Source | Go | Excluded by |
|---|---|---|
| **Resolver `Build` error** | **hit** | **nothing: finding 1** |
| Resolver `ReportError` inside `Build` | hit (I expected no hit, so `TestSources` reports FAIL) | `grpcResolverCCOk` gives no spec for it; the wrapper does have a proved one needing `ccrOk`, which `Build` is not given |
| Handler `SetTrailer` details-bin | hit | finding 2 |
| Server interceptor | hit | not an attack: `grpcRunOkMd` covers handler plus chain, so it is the server owner's obligation |
| `InTapHandle`, `UnknownServiceHandler` | hit | no such option in `SrvOptKind`; `srvOptsIs` has a null unknown-stream handler |
| Custom `ctx.Err()` | hit | `ctxOk`: only Go's two context messages |
| Per-RPC credentials, status error | hit | `perRPCCredsOk`: returns no error |
| Custom balancer picker | hit | `grpcScOk` allows only round robin or `{}`; no default service config option; `balancer.Register` has no spec |
| Raw HTTP/2 peer writing `grpc-message` | hit | an address's table is tied to gRPC's server protocol (`grpcAddrAt`) |
| Unknown service or method, malformed method | no hit, prefixed | also `Unimplemented` in Serve |
| Codec marshal/unmarshal, both sides, attacker text | no hit, prefixed `grpc: …` | also codec nil or gRPC's own |
| Message too large, either way | no hit | fixed text |
| Handshake, dialer, plain credentials error | no hit, prefixed | also not expressible as options |
| Cancel cause, closed connection, connection read error | no hit | |
| HTTP 403 with the text in its body | no hit, embedded in a longer text | |
| Request metadata named like status trailers | no hit | |
| Transport close, GOAWAY, keepalive | read only: fixed or prefixed | |
| Retry policy, method config | read only | `grpcScJsonOk` |
| Proxy | read only: errors prefixed `delegating_resolver:` | |
| Another service or an earlier call | read only: one stream, one dispatch | `grpcServesEnt` |
| Stats handler | read only: it returns no error | |

**Serve.** A larger list strengthens Serve's claim in `grpcDecOk`'s `notHandlerErr` and in the relayed trailer, and
strengthens the owner's obligation in `handlerErrOut`. Decode errors are gRPC's own prefixed or fixed texts. `grpcDecOk`
already excluded `refusalDescs`, so only `permissionDeniedDesc` is new there. The relay is the identity on these ASCII
strings.

## Run, read, not checked

- **Run**: the Go programs above. `TestSources`'s overall FAIL is only the `ReportError` expectation.
- **Read only**: all Lean text, the etcd sources, and the rows marked so.
- **Not checked**: the paper derivation in Lean (forbidden on this machine), so finding 1 is not a machine-checked
  refutation and should be mechanised before being cited as one. A server connection read error *during* decoding: the
  handler never ran in my test, so that rests on reading. Other axioms naming the list (`Serve_dist`, `New_user_dist`).
- **Machine note**: my first `go test` (root, cgo on) failed with `open /dev/null: no such file or directory`. `/dev/null`
  is again a regular file, created 2026-12-22 11:19:42. My build may have removed it (Go or gcc as root can replace an
  output path); I did not establish the cause. Later runs used `CGO_ENABLED=0` and kept the same inode.
