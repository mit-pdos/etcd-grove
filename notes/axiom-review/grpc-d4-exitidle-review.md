<!-- Fresh review (helper r15, 2026-12-03) of grpc-d4 @ a2b5aa86db (exitIdleMode; targetEndpoint ∈ addrs, isPkgInit in grpcConnCore). Experiments in /shared/tmp/zeldovich-proving-3/grpc/r15/. -->
# r15 review: grpc-d4 stage 2 trusted changes (commit a2b5aa86db)

**Verdict: SOUND** (two minor caveats, both pre-existing and not made worse by this diff).

## (1) grpcConnFresh: targetEndpoint pt ∈ addrs (NewClient's axiom claims it)

- Only `NewClient`'s axiom produces `grpcConnFresh`. No other axiom in the tree has it, `grpcConnCore` or `grpcConn` in its post.
- `noErr = dialNoErr ds target` requires `dialPassthrough` or `dialDefaultPassthrough`. Both require no `WithResolvers`.
  - So `dialTargetOk`'s `dialOk` arm, which needs `resolvers [rb] ∈ ds`, is excluded.
  - The two passthrough arms cannot both match one target: an explicit target starts with `p`, a default-scheme target with a digit.
  - Either way the axiom's `addrs` is `[a]` (explicit) or `[target]` (default).
- The model takes `pt` from the real `url.Parse`:
  - Explicit: `initParsedTargetAndResolverBuilder` parses the target directly.
  - Default: a digit-first target has no scheme (`url.Parse` returns the empty scheme or an error). The model then falls back to `"passthrough:///" + target`.
- Lean's `targetEndpoint` is the same as the model's `Target.Endpoint` (`resolver.go:279`): Path, or Opaque if Path is empty, then `TrimPrefix "/"`.
- **Experiment** (`r15/ep/main.go`, real `net/url` at go1.27.3). It parsed the following and checked that the scheme is `passthrough` and the endpoint equals `a`:
  - every string of 1-3 bytes over the `passthroughByteOk` alphabet `-.0-9:A-Z[]_a-z`;
  - 200k random strings of up to 40 bytes;
  - for the default form, checked that the original target has no scheme;
  - hand-picked cases: `[::1]:80`, `127.0.0.1:7627`, `1:`, `[`, `]`, `..`, `a]b`.
  - Result: no mismatch and no parse error.
- **Not reachable here:**
  - Unix targets, `%`, `?`, `#` and `/` are all outside `passthroughByteOk`.
  - An IPv6 literal with brackets is kept verbatim.
  - The URL parse cannot change the endpoint.
- **Rests on the pre-existing assumptions:**
  - no `resolver.Register` or `SetDefaultScheme`;
  - `internal.UserSetDefaultScheme` false;
  - no global (per-target) dial options.

## (2) grpcConnCore ∋ isPkgInit grpc

- This is trivially true. `NewClient`'s pre holds `isPkgInit pkg_id.google_golang_org.grpc`.
- `isPkgInit` is persistent, which `grpcConnCore_persistent` relies on.
- `NewClient` is the only producer of `grpcConnCore`. `DialContext` is a theorem over `NewClient`.

## (3) Build's error arm narrowed to `∃ e, err = ok e ∗ fmt.stringMethodSpec e "Error"`

(Superseded 2026-12-22: the error arm was unsound with `Invoke`'s axiom and is gone, `resolver-build-error.md`.)

- **Producers** must now prove more, which is sound:
  - etcd's `EtcdManualResolver.Build` is a proved theorem, and it never errs.
  - A program's own builder must prove `grpcResolverAt`, so it carries the new obligation itself.
- **What NewClient's axiom claims of passthrough** (`connBuilderOk`):
  - The model's `Build` errs only on an empty endpoint with no `Dialer`, through `errors.New`. Perennial's `errors.wp_New` gives exactly `stringMethodSpec`, and the result is non-nil (`*errorString`).
  - Under any passthrough dial (`noErr` or not) the endpoint is non-empty (see (1)), so it never errs.
- **Consumers of the error in the model:**
  - `exitIdleMode` (now proved) calls `err.Error()`.
  - `ccr.update(nil, err)` stores it in `ccr.err`.
  - The pick loop (`model_clientconn.go:306`) formats `status.Errorf(..., "name resolver error: %v", rerr)`. That path is inside the `Invoke`/`NewStream` axioms. They were already claiming it with nothing known of the error, and the narrowing only adds information.
  - In real Go, `fmt`'s `%v` recovers panics from `Error`/`Format` (`catchPanic`), so no Go panic is possible there.
  - **Caveat (pre-existing):** `stringMethodSpec` says nothing about a `Format` method. An unrecoverable fault inside a program error's `Format` (a fatal `concurrent map writes`) is not excluded by `Invoke`'s axiom. This is the generic issue of axioms that run user callbacks, and this diff does not change it.
- `onCallBegin` compares `err == errConnClosing`, but the error it compares is `exitIdleMode`'s own `errors.New` result. That is a comparable pointer, so the comparison cannot panic.
- No consumer needs more than "`Error()` returns".

## (4) Attributes.Equal / all and Address.Equal translated from real bodies

- The model's `attributes.go:90-174` and `resolver.go:130-135` match v1.84.0. The model includes the `a == o` shortcut and the `maps.Collect(o.all())` and `seen := map[any]bool{}` forms.
- **Panic paths in Go:**
  - `v != ov`, `m[k]` and `seen[cur.key]` panic on uncomparable attribute keys or values.
  - `a.Metadata == o.Metadata` panics on an uncomparable `Metadata`.
- **All of these are excluded by `grpcAddrIn`:**
  - `Attributes = BalancerAttributes = null` and `Metadata = nil`, so `Equal` only ever runs nil/nil.
  - `ccr.addrs` only receives addresses from `UpdateState`/`update` under `grpcStateOk`.
  - Both receivers are nil-safe: `(*Attributes).Equal` checks nil first, and `Address.Equal` has a value receiver.
  - Passthrough's addresses are `{Addr: endpoint}`: no attributes or metadata.
  - etcd's addresses set only `Addr`/`ServerName`. This is pre-existing (r9).
- **No consumer axiom assumed anything about `Equal`:**
  - It was names-only before, and `update`'s dedup affects neither which addresses exist nor the error.
  - `Invoke`'s and `NewStream`'s claims are about addresses among `addrs` (`modelChooseAddr` over `ccr.addrs`), which still hold.

## Not checked

- No Lean was run on this host. That the proofs compile is taken from the branch.
- I did not compare Perennial's translated `net/url` with real Go: real Go is the ground truth for the claims above.
