<!-- Fresh axiom review (helper r9, 2026-12-03) of grpc-d: grpcResolverAt as a definition. Verdict UNSOUND; its three gaps are fixed by 0a293ab82b and re-reviewed in grpc-d-resolverat-rereview.md. Experiments stay in the reviewer scratch (/shared/tmp/zeldovich-proving-3/grpc/r9/). -->
# r9 review: `grpcResolverAt` as a definition (branch grpc-d/2026-12-03 @ 906c64f160)

Reviewer: r9 (independent, axiom skill). Read-only; experiments under
`/shared/tmp/zeldovich-proving-3/grpc/r9/` (`model/`: a copy of `models/grpc` plus three test files
`model_r9_*_test.go`; `real/`: grpc-go v1.84.0, `r9*_test.go`, `etcdrep/`). go1.27.3, GOMAXPROCS=1.

## Verdict: UNSOUND (two independent gaps in `grpcStateOk`), plus caveats

Neither gap touches etcd's resolver (its addresses carry no `Metadata`, its service config is grpc's
own parse), so no current exported result is wrong. But `grpcResolverAt` is now a *definition* any
program can prove of its own resolver builder, and `grpc.NewClient.wp_proof` (and through
`grpcConn`, `ClientConn.Invoke`/`NewStream`) then promise a run that does not panic. Two resolvers
meet the definition and break that.

### Gap 1 (false of the translated model): `Address.Metadata` unconstrained

`grpcAddrIn` fixes `Addr ∈ addrs`, `Attributes = nil`, `BalancerAttributes = nil`, nothing about
`Metadata` (an `any`). The model's `ccResolverWrapper.update` (`models/grpc/model_clientconn.go:82-88`)
dedups each reported address against the ones seen with `a.Equal(b)`, and `Address.Equal`
(`models/grpc/resolver/resolver.go:130-135`) ends with `a.Metadata == o.Metadata`: an interface
comparison that panics on a non-comparable dynamic type (Perennial: `go_eq_interface` runs
`CheckComparable`).

Counterexample resolver (satisfies `grpcResolverAt rb "r9" ["127.0.0.1:1"]` with `S = emp`: Scheme
returns "r9"; Build calls `ccv.UpdateState` once with a state that is `grpcStateOk` — both addresses
`Addr = "127.0.0.1:1"`, attributes nil, Endpoints nil, ServiceConfig nil — and returns a resolver
whose ResolveNow/Close return; it is no `AuthorityOverrider`):

```go
func (r9Builder) Build(t resolver.Target, cc resolver.ClientConn, o resolver.BuildOptions) (resolver.Resolver, error) {
	cc.UpdateState(resolver.State{Addresses: []resolver.Address{
		{Addr: "127.0.0.1:1", Metadata: []int{1}},
		{Addr: "127.0.0.1:1", Metadata: []int{1}},
	}})
	return r9Resolver{}, nil
}
// main: cc, _ := grpc.NewClient("r9:///x", grpc.WithResolvers(r9Builder{}),
//          grpc.WithTransportCredentials(insecure.NewCredentials()))
//       cc.Invoke(context.Background(), "/a/b", req, reply)
```

Model run (`model/model_r9_metadata_test.go`, both through `exitIdleMode` and through `Invoke`):
`runtime error: comparing uncomparable type []int`, every run (deterministic). Real grpc-go v1.84.0
does not panic on this program (`real/r9_test.go`: Unavailable, connection refused), so this is the
model being stricter than grpc-go, but the axioms are statements about the model (the closed
theorems' semantics), so the axiom is false there. Lean proof not written (no Lean on this host): the
steps are `grpcResolverAt` by unfolding (S := emp, the UpdateState triple from `grpcResolverCCOk`
applied to a persisted two-element slice), `NewClient`'s axiom with `dialTargetOk`'s left disjunct,
then `Invoke`'s axiom with `ics = []`; the only nontrivial obligations are the message-model premises
of `Invoke` (use any registered request/reply type) and the `typeSetContains … AuthorityOverrider = false`
computation.

Fix: add `a.Metadata' = GoInterface.nil` to `grpcAddrIn` (etcd's `state()` builds
`Address{Addr, ServerName}`, so `Metadata` is the zero value; `EtcdManualResolver__state`'s proof
needs one more conjunct). Alternatively make the model compare like grpc-go's address maps (no
`Metadata`), but constraining the definition is the smaller trusted change.

### Gap 2 (false of grpc-go v1.84.0; the model hides it): a service config not from `ParseServiceConfig`

`grpcScOk p` accepts any `p ↦□ ParseResult{Config := *ServiceConfig sc, Err := nil}` for **any**
`sc : Loc` — not only one `ccv.ParseServiceConfig` returned. The docstring says "what the model's
ParseServiceConfig returns … and what its UpdateState accepts"; the model's `UpdateState` indeed only
type-checks it (`model_clientconn.go:105-112`) and applies nothing. grpc-go does apply it, and a
user-built `*grpc.ServiceConfig` (an exported type; `Methods` is an exported field) crashes the
process:

```go
sc := &serviceconfig.ParseResult{Config: &grpc.ServiceConfig{}}
cc.UpdateState(resolver.State{Addresses: []resolver.Address{{Addr: "127.0.0.1:1"}}, ServiceConfig: sc})
```

`real/r9c_test.go`, grpc-go v1.84.0, deterministic:
```
panic: interface conversion: serviceconfig.LoadBalancingConfig is nil, not *gracefulswitch.lbConfig
google.golang.org/grpc/internal/balancer/gracefulswitch.ChildName  config.go:39
google.golang.org/grpc.(*ccBalancerWrapper).updateClientConnState.func1  balancer_wrapper.go:118
```
(on grpc's balancer serializer goroutine: the whole program dies). Even short of the panic, a
`Methods` entry with a `Timeout`/`WaitForReady` would be applied by grpc-go, contradicting the
"no method config" that `Invoke`'s axiom and `grpcInvokerDone` (InvGrpc.lean:671-674, 746-748) say
they rest on via `grpcResolverAt`. So this is a model-fidelity gap the definition exposes: a proof
over the model would certify a program that panics under grpc-go. (Also `sc = null`, a nil
`*ServiceConfig`, is admitted.)

Fix: tie `grpcScOk` to grpc's parse. Either an opaque persistent token that only
`ParseServiceConfig`'s post (i.e. the `NewClient` axiom's `ccv`) gives, or the field shape of the
model's result: `sc ↦□ {ServiceConfig zero with rawJSONString := js}` with `grpcScJsonOk js`
(`rawJSONString` is unexported, so no code outside package grpc can build one; `ServiceConfig{}`'s is
`""`, excluded). Plus, optionally, make the model's `UpdateState` `stuck()` on a config it did not
produce (e.g. `rawJSONString == ""`), so model and grpc-go agree.

## What survived (attacks tried, why they fail)

* **Build concurrently / Build without Close / Close twice.** Model: `exitIdleMode` and
  `enterIdleMode` both run under `cc.idleMu`; Build only when `idle`, `enterIdleMode` closes the
  wrapper's resolver once and sets `resolver = nil` (`model_clientconn.go:154-232`). A failed Build
  leaves `idle = false` with no resolver; the next `enterIdleMode` closes nothing; S came back with
  the error, so the next Build has it. grpc-go v1.84: `enterIdleMode` schedules `Close` on the old
  wrapper's serializer and waits for `rWrapper.serializer.Done()` (clientconn.go:459-461) before the
  next exit can build: same order. Definition's "each Build after the previous Close" holds.
* **ResolveNow after Close / concurrent with Build.** Model calls it under `idleMu` only while not
  closed; grpc-go on the wrapper's serializer. The definition's ResolveNow triple is persistent and
  unconditional, which only makes the provider's obligation stronger (etcd's: a read-only callback).
* **UpdateState from other goroutines, from inside Build, after Close.** Model: `update` under
  `ccr.mu`, returns early when closed; Build runs with `idleMu`, not `ccr.mu`/`cc.mu`, held, so the
  manual resolver's synchronous `cc.UpdateState` inside Build does not deadlock (grpc-go: `start()` runs
  Build on the serializer without `cc.mu`).
* **Addresses outside `addrs`.** Excluded by `grpcStateOk` (Addresses and every Endpoint's).
* **AuthorityOverrider.** Excluded by the definition; matches `initAuthority`'s type assertion.
* **ParseServiceConfig of other JSON.** The triple is only for `grpcScJsonOk` strings, the ones the
  model's `parseServiceConfig` (service_config.go:137-143) does not `stuck()` on.
* **UpdateState never called.** Attempts wait (model: until an address or the context); liveness only,
  no panic.
* **Scheme case (caveat, not a panic).** grpc lowercases the parsed scheme (`url.Parse`) and compares
  it to `rb.Scheme()` exactly; a builder whose `Scheme()` is `"R9"` with target `"R9:///…"` satisfies
  `dialTargetOk`'s prefix condition but grpc (model and grpc-go) falls back to the default scheme's
  resolver (`model/model_r9_scheme_test.go`: `dns:///R9:///127.0.0.1:1`, Build never called, exit
  error "too many colons"). The endpoints such a fallback yields (`R9://…`) never dial successfully, so
  I found no wrong reply, but the definition's claim "rb resolves the target" is false there; add
  "`scheme` is lowercase" (etcd's `etcd-endpoints` is) to `grpcResolverAt` or to `dialTargetOk`.
* **Proxy environment.** Already handled: the model reads no proxy variable (InvDial.lean:31-36).

## etcd's resolver as proved

The translated `Build` (fork, `Code/go_etcd_io/etcd/client/v3/internal/resolver.lean`) is
`serviceConfig = cc.ParseServiceConfig(...)`; `Resolver.InitialState(r.state())` (unlocked write of
`manual.Resolver.lastSeenState`); `Resolver.Build` (manual, under `mu`: sets `cc`, calls
`cc.UpdateState(*lastSeenState)`, `go UpdateStateCallback(err)`). The new ownership (lastSeenState
and serviceConfig in the builder state S, callbacks/scheme read-only, half of `cc` in S and half in
the lock invariant) matches it, and the state it reports (Endpoints of `{Addr, ServerName}`, genuine
parse) satisfies even the fixed `grpcStateOk`. After the dial `etcdResolverOwn` is gone, and
`SetEndpoints`' spec requires it, so no proof lets `SetEndpoints` run concurrently with Build.

## Data race in etcd's real code: yes (the known one, plus a fourth race not in the issue)

The `SetEndpoints` vs `Build` race is already `issues/etcd-client-resolver-build-race.md` (three races:
serviceConfig, endpoints, state()). With the current Build (`InitialState`) there is a fourth, on
**rebuild** after idleness: `Close` does not clear the manual resolver's `cc`, so a concurrent
`SetEndpoints` → `updateState` → `manual.UpdateState` writes `lastSeenState` under `mu`
(manual.go:113) while the rebuilding `Build`'s `InitialState` writes it without the lock (manual.go:74).
`real/etcdrep/rep_test.go` (a replica of the fork's resolver.go with `Interpret` = identity, real
grpc v1.84 `manual`, `-race`): four DATA RACE reports including manual.go:74 vs manual.go:113. The
issue file's Cause/Fix sections should mention `lastSeenState`/`InitialState` (a fix that guards only
`endpoints`/`serviceConfig` with etcd's own mutex would leave it). Proof not blocked (specs exclude
`SetEndpoints` after dial, as the issue says).

## Recommended changes (not applied)

1. `grpcAddrIn`: add `a.Metadata' = GoInterface.nil`.
2. `grpcScOk`: require grpc's own parse (token from `ParseServiceConfig`, or the model's field shape
   with `grpcScJsonOk rawJSONString`); optionally make the model's `UpdateState` reject others.
3. `grpcResolverAt`/`dialTargetOk`: the scheme is lowercase.
4. `issues/etcd-client-resolver-build-race.md`: add the `lastSeenState` race on rebuild.
