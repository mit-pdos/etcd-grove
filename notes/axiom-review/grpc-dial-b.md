# `grpc.Dial` per option (b): `NewClient` widened, `exitIdleMode` new, `Dial`'s axiom retired (author's notes, 2026-12-01)

**Independent review pending** (the `axiom` skill, fresh): these are the author's notes (helper h61,
branch `quepaxa-dial/2026-12-01`), not a review.

**Target.** Upamanyu's option (b) for QuePaxa's `grpc.Dial` (#76, 7328575219, 7330246892): `Dial`,
`DialContext`, `withDefaultScheme`, `WithLocalDNSResolution` translated with their bodies
(`Code/google_golang_org/grpc.toml`) and proved (`Proof/google_golang_org/grpc/{Dial,DialContext,
withDefaultScheme,WithLocalDNSResolution}.lean`) over a widened `grpc.NewClient` axiom and one new axiom,
`grpc.ClientConn.exitIdleMode.wp_proof`. The axiom `EtcdGrove.grpc.Dial.wp_proof` is gone (a theorem
with a corrected premise, below). The blocking loop of `DialContext` is not reached: `dopts.block` is
`false` (no `GrpcDialOpt` sets it; only `NewClient` writes `dopts`).

## 1. `grpc.NewClient.wp_proof` (widened)

`Spec/google_golang_org/grpc/NewClient.lean`. Precondition unchanged in form; `dialTargetOk` gains a
third disjunct `⌜dialDefaultPassthrough ds target addrs⌝` (`InvDial.lean`).

**Before.**

```lean
  {{ (conn : Loc) (err : GoInterface), RET (PairV #conn #err);
      (⌜err = GoInterface.nil⌝ ∗ grpcConn conn addrs (unaryIcsOf ds) [] Ok ∗
          connCredsOk conn (credsOfDial ds) Q ∗ grpcConnOpts conn (connOptsOf ds)) ∨
        ⌜err ≠ GoInterface.nil⌝ }}
```

**After.**

```lean
  {{ (conn : Loc) (err : GoInterface), RET (PairV #conn #err);
      (⌜err = GoInterface.nil⌝ ∗ grpcConnFresh conn (dialNoErr ds target) ∗
          (grpcConnFresh conn (dialNoErr ds target) -∗
            grpcConn conn addrs (unaryIcsOf ds) [] Ok ∗
            connCredsOk conn (credsOfDial ds) Q ∗ grpcConnOpts conn (connOptsOf ds)) ∗
          conn.[google_golang_org.grpc.ClientConn, go!"dopts"].[google_golang_org.grpc.dialOptions,
            go!"block"] ↦□ false) ∨
        ⌜err ≠ GoInterface.nil ∧ ¬ dialNoErr ds target⌝ }}
```

What it newly claims, and why each is true of grpc-go v1.84.0 and the model (`models/grpc`):

- **No error when `dialNoErr ds target`**: `dialInsecure ds` (the last option setting the transport
  credentials is `WithInsecure()`, whose closure stores a value of `insecure.insecureTC`,
  `insecureCredsIs`), `credsOfDial ds = []`, and a passthrough target (explicit, `dialPassthrough`; or
  by the default scheme, `dialDefaultPassthrough`: last `withDefaultScheme` is `"passthrough"`, no
  resolver option, a non-empty target of `passthroughByteOk` bytes starting with a digit). `NewClient`'s
  error paths (`clientconn.go`, the model's `:122-188`): `initParsedTargetAndResolverBuilder` (the target,
  or `"passthrough:///" + target`, parses and `passthrough` is registered at init), `validateTransportCredentials`
  (credentials non-nil, no bundle, insecure, no per-RPC credentials), the default service config (no
  descriptor sets one), `initAuthority` (no `WithAuthority` descriptor; insecure's `ServerName` is empty).
  The model's panics (stats handlers, compressors) need options no descriptor gives.
- **`dopts.block ↦□ false`**: `defaultDialOptions()` has `block: false`; only `WithBlock`/
  `WithReturnConnectionError` set it (no descriptor); every write to `cc.dopts` is inside `NewClient`
  (the model `clientconn.go:143,148,157,344,376`), so after it returns the field is read-only.
- **`grpcConnFresh` and the release wand**: the old facts are released only by giving up the token, an
  exclusive opaque `IProp` (`opaque … := iprop(True)`, unprovable from nothing) that only this axiom
  makes, once per connection. A caller who does not need it releases at once (the three call sites:
  `client/v3/Client__dial.lean` ×2, `lib/grpcdriver/Client.lean`, an `ispecialize` each); the old spec
  is derivable from the new one.

Assumptions kept from the old axiom and now also behind the success claim: no verified program calls
`resolver.SetDefaultScheme` (`internal.UserSetDefaultScheme`), `resolver.Register`, or adds global
(per-target) dial options; and a descriptor's closure touches only the fields `dialOptSets`/
`dialOptsKeep` speak of. The last is a **pre-existing weakness worth the reviewer's look**:
`grpcDialOptIs` is a definition (since phase 7 S1), so any closure meeting `dialOptFnOk f d` has descriptor
`d`, and `dialOptsKeep` lists only `unaryInt`, `streamInt`, `resolvers`, `PerRPCCredentials` and now
`TransportCredentials`, `defaultScheme`: a closure proved `.keepalive` that also sets `CredsBundle`,
`authority` or `chainUnaryInts` would falsify `NewClient`'s post (old and new). No translated closure
does; a complete fix is `dialOptsKeep` stating every other field unchanged.

## 2. `grpc.ClientConn.exitIdleMode.wp_proof` (new)

`Spec/google_golang_org/grpc/ClientConn__exitIdleMode.lean`, axiom in
`Proof/google_golang_org/grpc/ClientConn__exitIdleMode.lean` (docstring: the Go code, the claims, the
evidence).

```lean
abbrev grpc.ClientConn.exitIdleMode.spec : Prop :=
  ∀ (conn : Loc) (noErr : Prop),
  {{ grpcConnFresh (GF := GF) conn noErr }}
    (App (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!!
      go!"exitIdleMode")) (Val #()))
  {{ (err : GoInterface), RET #err; ⌜noErr → err = GoInterface.nil⌝ ∗ grpcConnFresh conn noErr }}
```

Why it is true: `exitIdleMode` (grpc-go `clientconn.go:392-421`, the model `model_clientconn.go:158-189`)
fails with `errConnClosing` on a closed connection, which the token excludes (nothing that `Close` takes,
`grpcConn`, exists while it is held: `Close`'s axiom is unchanged and could otherwise run first; this is
why the facts are behind the token), and with the resolver builder's error, which for grpc's
`passthrough` is only an empty endpoint (`passthrough.go`'s `Build`), excluded by `noErr = dialNoErr …`.
Called again: the model returns `nil` (not idle); grpc-go rebuilds through the serializer, `nil` again.
**Environment condition**: grpc-go with the proxy on (no `WithNoProxy`) builds through
`delegatingresolver.New`, which fails if `HTTPS_PROXY`/`https_proxy`/`NO_PROXY` do not parse
(`proxyURLForTarget`); the model reads no proxy variable. Same stance as `NewClient`'s `.noProxy`.
Model fidelity: grpc-go's `DialContext` also calls `cc.idlenessMgr.UnsafeSetNotIdle()`, which the model
(no idleness manager) drops.

Evidence: `models/grpc/model_exitidle_test.go` (`TestExitIdleMode`, the model's package: `nil` on fresh
explicit and default-scheme passthrough connections, `nil` again, the empty-target error, and
`errConnClosing` after `Close`); `examples/dsverify/quepaxa/examples/raxospb/dial_test.go`
(`TestDialExitIdle`, through `Dial`/`DialContext` against grpc-go v1.84.0 and the model: no error with a
cancelled context and nobody listening; the wrapped empty-target error). Both pass (2026-12-01).

## 3. `grpc.Dial.spec` (now a theorem): premise corrected

The retired axiom's premise `GrpcDialOpt.transportCreds ∈ ds` admitted `WithTransportCredentials(nil)`,
with which `Dial` returns `errNoTransportSecurity`: **the old axiom was false** for that dial. Now
`dialInsecure ds` and `∀ s, .defaultScheme s ∉ ds` (`WithInsecure`'s descriptor became `.insecure`;
QuePaxa's `setupgRPC` passes `WithInsecure()` alone). Ledger: `notes/specs-only/ledger.md`, 2026-12-01.
