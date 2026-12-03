<!-- Re-review (helper r10, 2026-12-03) of grpcResolverAt after the fixes (0a293ab82b). Experiments in /shared/tmp/zeldovich-proving-3/grpc/r10/. -->
# r10 review: `grpcResolverAt` after r9's fixes (branch grpc-d/2026-12-03 @ 0a293ab82b)

Reviewer: r10 (independent, axiom skill). Read-only; detached worktree `/shared/etcd-grove-wt/r10-ro`
(removed at the end). Experiments in `/shared/tmp/zeldovich-proving-3/grpc/r10/`:
`model/` (a copy of `models/grpc` at 0a293ab82b, unchanged since r9's base, plus `model_r10_test.go`)
and `real/` (grpc-go v1.84.0, `r10_test.go`). go1.27.3, GOMAXPROCS=1, CGO_ENABLED=0. No Lean run (none
on this host): the re-proofs are taken from d3's build/gates logs.

## Verdict: SOUND WITH CAVEATS

All three r9 gaps are closed. I found no resolver meeting the new definition that makes the model (or
grpc-go v1.84.0) panic, and no consumer claim it falsifies. Four caveats, none a counterexample: two
places where grpc-go and the model diverge (`ServerName` as `:authority`; empty endpoints), and two
places where the docstrings say more than the definition (fallback on a target `url.Parse` rejects;
"round robin's" also covers `{}`).

## (1) The three gaps

**Gap 1 (`Metadata`): closed.** `grpcAddrIn` now has `a.Metadata' = GoInterface.nil`. The model's dedup
(`model_clientconn.go:82-88`) calls `Address.Equal` (`resolver/resolver.go:130-135`). Under the definition
it compares strings (`Addr`, `ServerName`), `nil.Equal(nil)` twice (`attributes.Equal`'s first branch:
true, no value is compared) and `nil == nil` on `Metadata`. No uncomparable value is left in any
`Address` the resolver may report. r9's resolver (`Metadata: []int{1}`) no longer satisfies the
definition. The nearest allowed variant (`model_r10_test.go`, "dup-metadata-nil": duplicate `Addr`s, one
with a different `ServerName`, reported twice per Build) runs without a panic, and every RPC succeeds
against the model's server.

**Gap 2 (any `*ServiceConfig`): closed.** `grpcScOk` now requires `sc ↦□ {zeroValDef with rawJSONString
:= js}` with `grpcScJsonOk js`. This excludes:
- r9's `&grpc.ServiceConfig{}`: its `rawJSONString` is `""`, and every `grpcScJsonOk` string is non-empty;
- a user `Methods` entry: every field other than `rawJSONString` must be zero;
- a nil `*ServiceConfig`: the definition requires a points-to of `sc`.

The shape is exactly what the model's `parseServiceConfig` builds (`service_config.go:142`). `rawJSONString`
is unexported, so outside package grpc only two things produce it: grpc's parse, or a struct copy
`*p2 = *genuine`, which Go allows across packages. A copy is grpc's value field for field, and in
grpc-go it carries the real `lbConfig` with it. `real/r10_test.go` TestR10ScCopy reports a copy of a real
parse: 9/9 RPCs OK. The model's `UpdateState` type check (`model_clientconn.go:105-112`) passes on it.

**Gap 3 (scheme case): closed.** `grpcSchemeOk` (first byte `a-z`, then `a-z0-9+-.`) is exactly the set
of schemes that `net/url`'s `getScheme` returns unchanged: such a scheme has no `:` and is already lower
case. So for a target with prefix `scheme ++ "://"`, `url.Parse` (when it succeeds) yields `scheme`, and
`getResolver` (`clientconn.go:670-677`) finds `rb`. etcd's `etcd-endpoints` passes (`ResolverAt.lean`,
`decide`).

## (2) What the fixes leave open (caveats)

**C1. Targets `url.Parse` rejects after a good scheme.** Examples: `r10f://[bad`, `r10f://a b/x`,
`r10f://%zz/x`, `r10f://h:p:q/x`. They satisfy `dialTargetOk`'s prefix condition, but grpc falls back to
the default scheme. `rb` is never built, so the docstring's "rb resolves the target" is false here.

Model run (`TestR10ModelFallback`):
- `NewClient` returns an error (`%zz`: the canonical `dns:///…` also fails to parse); or
- every RPC fails: `Unavailable` "name resolver error: … too many colons", or `DeadlineExceeded` (dns
  looks up the host `r10f` with port `//a b/x`).

No fallback endpoint can ever connect: its port starts with `//`, and no descriptor sets a custom
dialer. Every outcome is an error, which both `NewClient`'s post (`err ≠ nil ∧ ¬dialNoErr`: the resolver
branch has `.resolvers` in `ds`) and `Invoke`'s error disjunct admit. Not a soundness hole.

Optional: tighten `dialTargetOk` (the rest of the target of URL-safe bytes, as `passthroughByteOk`), or
reword the docstring.

**C2. `Address.ServerName` is unconstrained, and grpc-go and the model use it differently.**
- **grpc-go:** sends `ServerName` as the stream's `:authority` (`internal/transport/http2_client.go:786-788`;
  etcd's CHANGELOG-3.5 "Use ServerName as the authority").
- **The model:** always sends `cc.authority` (`stream.go:361`). Its only use of `ServerName` is the
  insecure handshake, which ignores it.

Measured (`real/r10_test.go`, "servername-weird", `ServerName: "bad\nname\x00"`): every RPC to a real
grpc-go server fails with `Internal` "stream terminated by RST_STREAM with error code: PROTOCOL_ERROR"
(9/9, deterministic). The model returns OK (6/6). A valid but foreign `ServerName` (`evil.example:1`)
succeeds in both.

Not a soundness gap:
- the RST error is a status error whose description is in neither `handlerDescs` nor `refusalDescs`, so
  `Invoke`/`NewStream`'s error disjunct admits it;
- `:authority` is a `grpcReservedKey` (`InvGrpcBase.lean:1281-1290`), whose delivered value no spec
  states.

It is liveness and fidelity only: grpc-go may never succeed where the model may. etcd's `ServerName` is
the host of a `plainEndpoint`, a valid header value.

Optional: add "`ServerName` of header-safe bytes" to `grpcAddrIn`, or note the divergence in the model's
`dialAddr`.

**C3. Endpoints with no addresses.** `grpcStateOk` admits `Endpoints: [{}]`.
- **Model:** no address and the "produced zero addresses" error, so a fail-fast RPC fails `Unavailable`.
- **grpc-go:** waits until the deadline (`DeadlineExceeded`, "while waiting for connections to become
  ready").

Both are errors, so it does not matter to the consumers.

**C4. Docstring.** `grpcResolverAt`'s docstring says "every service config it reports is grpc's parse of
round robin's". But `grpcScJsonOk` also admits `"{}"`: pick_first in grpc-go, and the same no-op in the
model. Neither sets a method config, so the "no retry / timeout / waitForReady" claim that `Invoke` and
`grpcInvokerDone` rely on holds. Only the wording is off.

## (3) The consumer axioms over the definition, attacked further

Every use I found: `Spec/google_golang_org/grpc/NewClient.lean` (through `dialTargetOk`), consumed by
`Client__dial`, `DialContext.lean`, `grpcdriver/Client.lean`. `exitIdleMode`'s axiom sees the resolver
only inside the opaque `grpcConnFresh`, and `Invoke`/`NewStream` see it through `grpcConn`
(`InvGrpc.lean:673,748`, `InvGrpcRun.lean:39`, `Server__Serve.lean:49`, `ClientErr.lean:34`: docstrings
only). Checked against the model:

**Other `Address` fields.**
- `Attributes` and `BalancerAttributes` are nil. `networktype.Get(addr)` then reads a nil `*Attributes`
  (no panic), so the network is `tcp`.
- `ServerName`: see C2. Equality on it is a string comparison and cannot panic.
- The dialed server is always `addr.Addr`, which `grpcAddrIn` puts in `addrs` (`dialAddr`,
  `model_clientconn.go:385-430`).

**`Endpoint.Attributes` and `State.Attributes`.** Unconstrained. The model never reads them. grpc-go
v1.84 never compares them with pick_first or round_robin, and only looks keys up with its own comparable
key types. Measured (`real/r10_test.go`):
- values of an uncomparable type, as values and as keys;
- a value whose `Equal` and `String` panic;
- reported twice per Build and again on `ResolveNow`, with service config nil, round robin and `{}`;
- result: 27/27 RPCs OK, no panic.

The model run (`model_r10_test.go` "attrs") is also clean.

**`Endpoints` together with `Addresses`.** grpc-go balances over `Endpoints` when non-nil
(`resolver_wrapper.go:137-139`). The model takes the union of both. Both lists are in `addrs`, so
attempts dial within `addrs` either way. Empty or duplicated endpoints are fine in both (real
"empty-and-dup-endpoints": 9/9 OK).

**`UpdateState`'s error.** The definition gives the resolver "any error". The model always returns nil.
grpc-go returns `ErrBadResolverState` (zero addresses) and schedules `ResolveNow` on the serializer.
When that happens inside Build, the scheduled call runs after Build has set `ccr.resolver`, or not at
all if it is nil (`resolver_wrapper.go:98-104`). The definition's `ResolveNow` triple is persistent and
needs only `True`.

**Re-entrancy and ordering (model).**
- Build runs under `idleMu` only, and `UpdateState` takes `ccr.mu`, so calling it from Build,
  `ResolveNow` or `Close` cannot deadlock or panic.
- After close, `update` returns early.
- A failed Build returns `S`. The next `enterIdleMode` closes nothing (`resolver == nil`), and the next
  `exitIdleMode` builds with `S`.
- `Close` is called at most once per built resolver (`ccr.close` nils the resolver under `idleMu`), so the
  one-shot `Close` wand in `grpcResolverBuilt` is enough.
- `ResolveNow` is only called while not closed.

**Calls outside the definition.** A resolver may call only `UpdateState` and `ParseServiceConfig` on
`ccv`. Its type is abstract, so `ReportError`, `NewAddress`, or a method found by a type assertion has no
spec, and a resolver that calls one cannot prove its Build triple. The same holds for `opts` (`DialCreds`,
...) and `tgt`: Build is `∀ tgt opts`.

**`ParseServiceConfig` from any goroutine, at any time.** The model's version reads only
`ccr.cc.dopts.maxCallAttempts`, which is read-only after `NewClient`. Reusing a parse across rebuilds or
connections is harmless for these two configs.

**Proxy, `AuthorityOverrider`, concurrent Build/Close:** as r9 found. grpc-go's delegating resolver
hands the same `cc` to `Build` when no proxy variable is set (`delegatingresolver.go:123-132`).

## (4) etcd's resolver

The re-proof diffs (d3's REVIEW-INPUT) match the code:
- `state()` builds `Address{Addr, ServerName}`, so `Metadata` is nil, and the 4th conjunct is closed by
  `rfl`;
- Build's config is `ccv.ParseServiceConfig(...)`'s, now destructured as `(scfg, js, ↦□, grpcScJsonOk)`
  and re-packed;
- `New` keeps `serviceConfig = nil` (left disjunct);
- `etcd-endpoints` passes `grpcSchemeOk` by `decide`.

d3's `gates1.log` ends "gates: all passed". etcd's state also satisfies the C2 and C3 tightenings if they
are adopted: its `ServerName` is a plain host, and it reports one address per endpoint, all non-empty.

## Recommended (optional, not soundness fixes)
1. C1: tighten `dialTargetOk`'s resolver branch so that `url.Parse` succeeds (URL-safe bytes after
   `scheme://`), or reword "rb resolves the target".
2. C2: constrain `ServerName` to header-safe bytes, or record in the model (`dialAddr` / `stream.go`)
   that grpc-go uses it as `:authority`.
3. C4: say "round robin's or the empty config" in `grpcResolverAt`'s docstring.
