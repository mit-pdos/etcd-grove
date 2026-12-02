# grpc's dial with any transport credentials: the written peer (2026-12-02)

**Axioms.** `grpc.NewClient.wp_proof` (`Spec/google_golang_org/grpc/NewClient.lean`) and
`grpc.ClientConn.Invoke.wp_proof` (`grpcInvokerOk`'s post `[∗list] p ∈ ps, grpcPeerBuf p`, through the
definition `grpcWrotePeer`), with the theorems `grpc.WithTransportCredentials.wp_proof`, `grpc.Peer.wp_proof`
and `peer.Peer.String.wp_proof`.

**Verdict.** **Unsound as stated, fixed** (review r3 of the grpc track, #81, by the `axiom` skill, at
`grpc-leaves` `16a65b8741`; fix approved by coordinator-E on Upamanyu's behalf, #81 7355829404). A bug
of **our axioms**, not of grpc-go: grpc-go writes the peer its credentials' handshake returns, as it
documents. **No landed result was affected**: every program a result covers dials with grpc's insecure
credentials (etcd's client: `clientv3.New` requires no TLS, so `dialSetupOpts` passes
`WithTransportCredentials(insecure.NewCredentials())`; `examples/lib/grpcdriver` the same; quepaxa
`WithInsecure()`), for which `grpcWrotePeer` is true.

## The gap

`grpcWrotePeer` says every peer grpc writes has `AuthInfo` nil or insecure's
`info{CommonAuthInfo{NoSecurity}}` and a `*net.TCPAddr` (or nil) address. `Invoke`'s axiom claims it of
any connection `grpcConn` describes, and nothing restricted the connection's transport credentials:
`WithTransportCredentials(c)`'s descriptor `.transportCreds` named no credentials (of any `c`), and
`NewClient` accepted it with no premise (only its no-error guarantee, `dialNoErr`, asked for insecure
ones). With other credentials grpc's peer is what their `ClientHandshake` returns (grpc-go v1.84.0
`internal/transport/http2_client.go:523-526`; the model `models/grpc/model_clientconn.go:417`,
`model_transport.go:240`), and the conn it returns may be wrapped, so even the address may be another
`net.Addr` type.

**Counterexample** (`grpc-creds-peer-gotest/`, run output in `test-output.txt`): an insecure server
(health service) and a client `grpc.NewClient("passthrough:///127.0.0.1:7391",
grpc.WithTransportCredentials(myCreds{info}))`, `myCreds` doing no security but returning its own
`AuthInfo` (and `Info().SecurityProtocol = "insecure"`, so the model accepts it too), then
`conn.Invoke(ctx, "/grpc.health.v1.Health/Check", req, rep, grpc.Peer(&p))`. A: `p.AuthInfo.(myInfo)`
succeeds and the program panics, while the axioms say the assertion fails. B: an `AuthInfo` whose
`AuthType` panics, then `p.String()`, which the proved `peer.Peer.String.spec` says returns: Go panics
(`peer.go:63`). The proof route was `examples/lib/grpcdriver`'s client with `myCreds` in place of
`insecure.NewCredentials()` (only `WithTransportCredentials`'s theorem saw the credentials).

## The fix

- `GrpcDialOpt.transportCreds (c : GoInterface)` (`Proof/google_golang_org/grpc/InvDial.lean`): the
  descriptor names the credentials, and the option's closure sets `copts.TransportCredentials` to `c`
  (`dialOptSets`; until then `True` for this descriptor, so a descriptor naming `c` would have said
  nothing about `c`). `WithTransportCredentials(creds)`'s post: `grpcDialOptIs o (.transportCreds creds)`
  (still a theorem, over the model's body).
- `dialCredsInsecure ds`: if the last option setting the transport credentials is
  `.transportCreds c`, then `insecureCredsIs c` (`c` is a value of `credentials/insecure`'s
  `insecureTC`, what `insecure.NewCredentials()` returns, its spec's post); `.insecure`
  (`WithInsecure()`) sets insecure ones by definition. grpc applies the dial options in order, each
  closure overwriting the field (`dialOptsKeep`), and no descriptor sets a credentials bundle, so the
  last option is the dial's credentials. A dial with none fails in grpc (`errNoTransportSecurity`).
- `grpc.NewClient.spec` takes `⌜dialCredsInsecure ds⌝`.
- The dial sites: `grpc.DialContext` (its premise `dialInsecure` gives it,
  `dialCredsInsecure_of_dialInsecure`), etcd's client (`dialSetupOpts`'s post names the credentials:
  `creds`, or insecure ones if nil; `dial` and `dialWithBalancer` take `creds` nil or insecure, which
  `newClient` meets with nil), `examples/lib/grpcdriver`'s client (`insecure.NewCredentials()`'s post).
  No top-level statement changed.

**The counterexample under the new text.** `myCreds{info}` is a value of the program's type `myCreds`:
`WithTransportCredentials` gives `.transportCreds (interface.mkOk myCreds.ty _)`, the last (only)
credentials option, so `NewClient`'s premise asks for `insecureCredsIs` of it, i.e. that it equals
`interface.mkOk insecureTC.ty v` for some `v`: two interface values of different dynamic types, never
equal. The premise cannot be met, `NewClient` cannot be applied, and neither `grpcConn` nor
`Invoke`'s post (with `grpcWrotePeer`) is reachable. Building a `grpcDialOptIs o (.transportCreds c)`
for an `o` that sets other credentials is excluded too: the descriptor's closure contract now says it
sets `c` (`dialOptSets`).

**Left as it was.** The model panics (`notModelled`) on real TLS credentials in its dialing goroutine
(r3's related finding); with the premise, no covered program dials with them. Other credentials, if a
program needs them, would parameterize `grpcWrotePeer` by their handshake's contract (r3's
alternative; no current need). SpecPlan's `grpc/NewClient.lean` and `WithTransportCredentials.lean` are
the plan's own, over opaque predicates (no peer claim), unchanged.

## Fresh review of the narrowed text (2026-12-02)

An independent `axiom`-skill review of the narrowed `NewClient`/`Invoke` and the `grpcWrotePeer` definition
(`grpc-creds-peer-review/r4-review.md`; the original finding: `r3-review.md`) found them **sound with caveats**:
- r3's counterexample re-run against grpc-go v1.84.0 still panics, and its proof route is blocked: `insecureCredsIs`
  fails for `myCreds`.
- Every dial the new premise admits writes insecure `AuthInfo` and `*net.TCPAddr` addresses; Go runs T1-T12, U1.
- "Last option wins" matches grpc-go and the model.

The caveats are guards for future changes:
1. A credentials-bundle descriptor or a global-option spec must extend `credsSetOf`/`dialCredsInsecure`.
2. The `*TCPAddr` claim rests on `Invoke`'s registered-address premise. `NewClient` admits `unix:` targets.
