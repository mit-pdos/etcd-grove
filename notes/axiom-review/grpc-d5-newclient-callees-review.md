<!-- Fresh review (helper r16, 2026-12-03) of grpc-d5 @ 3981e69fc3 (NewClient's callees; N1 fix; insecureCredsIs narrowed). Experiments in /shared/tmp/zeldovich-proving-3/grpc/r16/. -->
# r16 review: grpc-d5 stage 3 trusted changes (a2b5aa86db..3981e69fc3)

**Verdict: SOUND.** No counterexample. Two notes below, neither a defect.

Scope: the diff, the model (`models/grpc`), and grpc-go v1.84.0 (`/root/go/pkg/mod/google.golang.org/grpc@v1.84.0`).
The axioms' texts are unchanged (NewClient, Invoke, NewStream, Close). What changed is the vocabulary they consume or
produce, and the package facts.

## (1) `streamChainIs`: `some nil` now means the default chain

**Model vs v1.84.0.** `chainStreamClientInterceptors` is identical in both (model `clientconn.go:358-377`, upstream
`clientconn.go:549-568`):
- `streamInt != nil` is tested;
- `defaultStreamInterceptor` is appended;
- a slice of length 1 stores the slice's single element.

So a nil `streamInt` leaves exactly `defaultStreamInterceptor`.

**Experiment** (`r16/n1/main.go`, real grpc v1.84.0, `NewClient` then reading `cc.dopts.streamInt` by reflection):

```
none                         fn=grpc.defaultStreamInterceptor
[nil]                        fn=grpc.defaultStreamInterceptor
[si, nil]                    fn=grpc.defaultStreamInterceptor
[nil, si]                    fn=grpc.NewClient.chainStreamClientInterceptors.func2
[si]                         fn=grpc.NewClient.chainStreamClientInterceptors.func2
chain[nil] (no descriptor)   fn=...chainStreamClientInterceptors.func2
```

**Several options.**
- `WithStreamInterceptor` assigns `o.streamInt = f`, so the last one wins, nil or not. This is exactly `streamIcOf`
  (`getLast?` over the `.streamInterceptor` descriptors).
- `[si, nil]` gives the default chain, and `[nil, si]` gives `[si, default]`. Both match the new definition.
- `WithChainStreamInterceptor` (nil or not) has no `GrpcDialOpt`. `dialOptsKeep` is total over `dialOptions`, so no
  descriptor's closure can change `chainStreamInts`.
- `defaultDialOptions` gives `chainStreamInts = nil` (`dialOptsDefault`, proved). Global dial options are nil (new
  grpcInit fact).
- So the real chain's input is always `streamInt` alone.
- (A real `WithChainStreamInterceptor(nil)` would put a nil at `interceptors[0]` and panic on NewStream. It cannot be
  described, so this is unreachable.)

**NewStream with `some nil`.** The premise is `WP (streamIcCall nil …)`.
- `#func.nil` is `RecV BAnon BAnon (Val Poison)` (`Lang.lean:385`, `intoVal_unfold_func`).
- The first application beta-reduces to `Val Poison`.
- The next `App (Val Poison) _` has no base step: only `RecV` and `GoInstruction` heads step (`Lang.lean:926,1008`).
  So the program is stuck.
- The WP is therefore unprovable for every Ψ. It is not a panic value, so Ψ's acceptance of panics does not matter,
  and the r13-style "Ψ accepts PanicV, then recover" route is closed.
- So `some nil` gives nothing at NewStream, as REVIEW-INPUT claims.

**The U1 forgery class** (a program builds `grpcConnOpts conn d'` for a connection that is not `d'`'s). It stays
closed:
- `dopts ↦□` at `conn` fixes `f`.
- The new nil arm requires `f = functions defaultStreamInterceptor []`. The non-nil arm requires
  `f = chainStreamClientClosure p`. These are different terms, so the arms are disjoint.
- A forged `some nil` on a connection with the default chain is vacuous at NewStream (stuck, above).
  `streamErrShape (some _) = True` is weaker than `none`'s.
- A forged `none` on a connection really dialed with `[nil]` describes the true heap. Its consumers (`grpcErrShape`,
  `NewStreamNoIc`, grpcdriver's `streamIc = none`) state the default behaviour, which is real.
- A connection with a real chain cannot be described as `none` or `some nil`: `f` is the closure, not the default.
- The non-nil arm is unchanged: the closure is injective in `p`, `p ↦□ sl`, and `sl ↦*□ [si, …]` pins `si`.
  `chainStreamClientInterceptors`' proof now machine-checks that the stored value is the closure over its own cell.
- `NewClient`'s post for `streamIcOf ds = some nil` used to claim the chaining closure, which was false. It now claims
  the default, which is true (experiment).

## (2) `insecureCredsIs` requires `v.isPanic = false`

**Consumers.**
- `insecureTC.Info` is now translated with its body (`ProtocolInfo{SecurityProtocol:"insecure"}`, value receiver,
  receiver unused). It steps only if its argument is a value, which is what the new conjunct gives.
- `validateTransportCredentials` and `initAuthority` call it.

**Producers.**
- `insecure.NewCredentials` is proved, `⟨_, isPanic_intoVal _, rfl⟩`. `#insecureTC{}` is never a panic: this is
  `intoVal_not_panic`.
- `WithInsecure`'s descriptor `.insecure` goes through `dialOptSets`, and is proved.
- No axiom produces `insecureCredsIs`. I checked the grpc axioms in `etc/tcb-baseline.txt`: Close, Invoke, NewStream,
  NewClient, Serve and WithKeepaliveParams.

**Effect.** Every axiom that uses it (NewClient's `dialCredsInsecure`, through `dialNoErr`) has it as a premise. So
the narrowing only strengthens premises, which weakens the axioms.

**Forgery.** `insecureTC` is unexported, so a Go program obtains such a value only from `NewCredentials`. Any value
`v` reaches `Info` the same way in Go, because the receiver is an empty struct that is never read.

## (3) New package facts

**The values.** All of them are proved by the translated initializers (`InitLinked`, theorems; regenerated by
`etc/gen-init.py`). None is an axiom.
- `globalDialOptions` and `globalPerTargetDialOptions` have no initializer (model `dialoptions.go:114,127`; upstream
  `:106,119`), so they are nil.
- The four errors are `errors.New` of constants (model `clientconn.go:79-100`).
- `UserSetDefaultScheme = false` (`internal/internal.go:212`).

**Later writers.** `↦□` (`ipersist`) makes any later write unprovable in the logic. The only route to a write is an
axiomatized or names-only function whose real body writes the cell. There is none:
- **globalDialOptions / globalPerTargetDialOptions.**
  - Their only writers are the closures that grpc's `init` stores in `internal.AddGlobalDialOptions`,
    `ClearGlobalDialOptions`, `AddGlobalPerTargetDialOptions` and `ClearGlobalPerTargetDialOptions`.
  - `hookCell` gives only `∃ v, a ↦ v` inside an init-time invariant, with no contract of the stored closure. So no
    proof can call one.
  - `grpc/internal` cannot be imported outside grpc's module.
- **UserSetDefaultScheme.**
  - Its only writer is `resolver.SetDefaultScheme`, which is names-only (`Code/google_golang_org/grpc/resolver.lean:141`)
    and has no spec. A program calling it cannot be verified.
- **Who calls them.** I grepped for callers of `resolver.SetDefaultScheme`, `internal.AddGlobal*Options` and
  `UserSetDefaultScheme`:
  - places searched: `models/grpc`, all of `.lake/go-src`, and the module cache's `k8s.io`, `go.etcd.io` and
    `go.opentelemetry.io`;
  - result: none outside grpc itself (k8s-authz's vendored grpc copy only).
  - So no axiomatized library writes these cells behind the logic.
- These are bare `↦□` cells of fixed values, with no pure conclusion about an opaque function, so they raise no
  cross-world concern.

## (4) New vocabulary

- **`dialOptsDefault d`**: a pure fact about a value. It appears only in `defaultDialOptions.spec`, which is proved.
- **`pcRtsOk pc`**: `pc = ok i` and a persistent WP of the resolved method `methods i.ty "RequireTransportSecurity"
  i.v`.
  - It is tied to `pc`'s own dynamic type and payload.
  - Its only consumer is `validateTransportCredentials`, which is proved.
  - No axiom produces or consumes it.
- **`builderSchemeOk ii sch S`**: a Hoare triple about `ii`'s own `Scheme` method, for any frame `S`. It is a
  property of the code, persistent, and cannot be forged.
  - Its only consumer is `getResolver`, which is proved. The spec matches the model: `clientconn.go:670-677` returns
    the first `rb` whose `Scheme()` equals `scheme`.
  - No axiom mentions it.
- Since the four axioms' texts are unchanged and none mentions these three definitions, none of them can make an
  axiom claim more.

## Notes (not defects)

- **N1.** `unaryIntOf [nil] = nil` is the unary analogue of the case fixed here. The model's
  `chainUnaryClientInterceptors` also tests `!= nil`, and with no interceptor it stores nil, so `unaryInt` stays nil.
  This is consistent, and it predates this change.
- **N2.** The `some nil` arm of NewStream is unusable (stuck). That is safe, but `Client.dial`-style callers that pass a
  nil interceptor get no NewStream spec. This is a completeness gap, not a soundness one.

## Not checked

- No Lean was run (per the rules). That the proofs compile is taken from the branch.
- The experiment ran with local go1.26.0, not the pinned toolchain. The behaviour depends only on grpc's code.
