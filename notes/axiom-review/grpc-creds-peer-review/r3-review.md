# Review r3: `grpcWrotePeer` as a definition (#81 D2/D7), worktree grpc-leaves @ 16a65b8741

Method: the `axiom` skill (a Go program that panics when run, yet has a no-panic triple from the axioms).
Read-only on the repo; no Lean on this host, so the proof is a sketch, not mechanized.

## Verdict: UNSOUND (as stated: for any program the axioms cover). SOUND for the current consumers (etcd's client, insecure credentials).

The new definition claims that every peer grpc writes has `AuthInfo` nil or insecure's
`info{CommonAuthInfo{NoSecurity}}`. Its producer, `grpc.ClientConn.Invoke.wp_proof` (through
`grpcInvokerOk`'s post `[∗list] p ∈ ps, grpcPeerBuf p`, success and error branches), makes that claim for
**any** connection `grpcConn` describes, and nothing in the chain restricts the transport credentials:

- `grpc.WithTransportCredentials.spec` (a *theorem*, Spec/google_golang_org/grpc/WithTransportCredentials.lean):
  `∀ creds, {{ isPkgInit grpc }} WithTransportCredentials(creds) {{ o, grpcDialOptIs o .transportCreds }}`;
  `.transportCreds` names no credentials (InvDial.lean header: "of any `c`, nil included").
- `grpc.NewClient.spec` (axiom) accepts `.transportCreds` in `ds` with no premise on the credentials;
  only `dialNoErr` (no-error guarantee) mentions insecure. Its success branch gives `grpcConn`.
- `grpc.ClientConn.Invoke.spec`: no credentials premise either. `grpc.Peer`'s spec gives `grpcPeerOpt`,
  so `grpcOptOk [&p]` holds; `grpcPeerBuf_zero` gives the buffer.

So a program that dials with its own `credentials.TransportCredentials` (TLS, ALTS, or a custom one) is
covered, and in Go its peer's `AuthInfo` is whatever the credentials' `ClientHandshake` returns
(grpc-go v1.84.0 `internal/transport/http2_client.go:523-526` `&peer.Peer{Addr: t.remoteAddr,
AuthInfo: t.authInfo, LocalAddr: t.localAddr}`; the model `models/grpc/model_clientconn.go:417` and
`model_transport.go:240` the same). The credentials can also wrap the conn, so even `Addr`/`LocalAddr`
can be a custom `net.Addr` type (`http2_client.go:341-342` reads `RemoteAddr()` of the *post-handshake*
conn; model the same), breaking the `*TCPAddr` clause too.

### Counterexample (Go, runs; proof sketch)

`/shared/tmp/zeldovich-proving-3/grpc/r3/peercx/peercx.go` (+ `peercx_test.go`): an insecure server
(`grpc.NewServer()`, health service), a client
`grpc.NewClient("passthrough:///127.0.0.1:7391", grpc.WithTransportCredentials(myCreds{info}))` where
`myCreds` does no security (handshake returns the raw conn) and reports
`Info().SecurityProtocol = "insecure"` (so the model's `notModelled` check, model_clientconn.go:413,
passes too), and `conn.Invoke(ctx, method, req, rep, grpc.Peer(&p))`. Then:

- **A**: `if _, ok := p.AuthInfo.(myInfo); ok { panic(...) }` — from the axiom, `p.AuthInfo` is nil or an
  `insecure.info`, so the assertion fails in the proof; in Go it succeeds and panics.
- **B**: `myInfo.AuthType()` panics, then `p.String()` — the proved `peer.Peer.String.spec`
  (`{{ grpcPeerBuf p }} p.String() {{ s, grpcPeerBuf p }}`) says it returns; in Go it panics
  (peer.go:63 calls `p.AuthInfo.AuthType()`). This one needs no type-assertion reasoning: just
  `wp_apply` Invoke's axiom then `Peer.String`'s theorem.

Output, `GOTOOLCHAIN=go1.27.3`, grpc-go v1.84.0:
```
=== RUN   TestA
    peercx_test.go:8: recovered: grpcWrotePeer: AuthInfo is myInfo
=== RUN   TestB
    peercx_test.go:8: recovered: AuthType
ok  	peercx	0.012s
```
Same output against the model (`peercx-model/`: `replace google.golang.org/grpc => .../models/grpc`).
(The test recovers to report; `MainA`/`MainB` themselves panic unrecovered.) Both checks run only on
`err == nil`, but the axiom claims the same on the error branch (grpc writes the peer whenever a
transport stream exists, stream.go:1199-1202).

Proof route (not mechanized here): `examples/lib/grpcdriver` is the template of a closed program with
a served registration and a client dialing `passthrough:///127.0.0.1:7301` with `.transportCreds`
(`Proof/.../grpcdriver/Client.lean:154`, `drvAddr_passthrough`). Replace its
`insecure.NewCredentials()` by `myCreds{...}` (only `WithTransportCredentials`'s theorem sees it: no
obligation), add `grpc.Peer(&p)` to its `PlainInvoke` call, and B's `p.String()`; the registered models,
`isGrpcRpcsMd` and the `HasExt netExt` come from the driver's existing server. Nothing new is needed
from the axioms but `NewClient`, `Invoke` (and the proved `Peer`, `Peer.String`).

### Why the current results are not affected

The one consumer of `grpcWrotePeer` is `Peer.String`, called by etcd's `unaryClientInterceptor`, whose
connection comes from `clientv3.New`, whose spec requires "no TLS, no dial options" (Spec/go_etcd_io/etcd/
client/v3/New.lean:29): etcd then dials `WithTransportCredentials(insecure.NewCredentials())`. So the
definition is true of every peer the existing results' programs write. The flaw is that the axiom's
*statement* is not bounded to that case: any future program (or a reviewer's) dialing with its own
credentials gets a false fact.

### Related, pre-existing (same root cause, not introduced by D7)

With real TLS credentials (`credentials.NewTLS`), the **model** panics in the dialing goroutine
(`panic: grpc.notModelled("grpc: transport credentials other than insecure")`,
model_clientconn.go:414, goroutine created at :327; `tlsmodel/tls_test.go`), while `NewClient`/
`Invoke`'s axioms admit that dial. If the deployment runs the model's translation (phase 7), Invoke's
WP is false there regardless of the peer.

### Proposed fix (not applied)

Bound the claim to insecure credentials at the dial: give `WithTransportCredentials`'s descriptor the
credentials (`.transportCreds c`) and make `NewClient` (or `grpcConn`) require `insecureCredsIs c`
for every such descriptor (`.insecure` already exists for `WithInsecure`), or let
`WithTransportCredentials.spec` return `.insecure` when its argument is `insecureCredsIs` and keep
`.transportCreds` out of `NewClient`'s accepted dials. etcd's `dialSetupOpts` and grpcdriver pass
`insecure.NewCredentials()`, so both re-prove. (Alternatively, parameterize `grpcWrotePeer` by the
connection's credentials' AuthInfo/conn contract; heavier, no current need.)

## Other checks (pass)

- **Insecure credentials, real grpc-go**: `insecureTC.ClientHandshake` returns `(conn, info{CommonAuthInfo
  {SecurityLevel: NoSecurity}})` (insecure.go:43-44), conn unchanged; `NoSecurity = 1`
  (credentials.go:62-64, `InvalidSecurityLevel = iota` first). Matches `W64 1`.
- **Addresses**: the default dialer is `net.Dialer.DialContext` (http2_client.go:189) on the network
  `ParseDialTarget` picks: `tcp`, except `unix:` addresses. `passthrough:///unix:sock` satisfies
  `passthroughByteOk` and would give a `*net.UnixAddr` peer, but a covered program cannot get a
  registration there: `net.Listen.spec` requires `network = "tcp"` and the serve tokens a valid address.
  An HTTPS proxy from the environment (no `.noProxy`) gives the proxy's `*TCPAddr` (wrong host, right
  type: no panic). No custom dialer: `WithContextDialer` has no descriptor (model: `notModelled` for a
  unix custom dialer only). `RemoteAddr()` of a `*net.TCPConn` is non-nil; `nil` is allowed anyway.
- **`HasExt Net.netExt` conjunct**: a `Prop` class (Lifting.lean:826). Harmless: it sits under the
  disjunction `pv = zero ∨ grpcWrotePeer pv`, so the axiom only claims it when a peer is written; a
  written peer needs a transport stream, which needs a reachable address, and `grpcInvokerOk`'s pre
  carries `isGrpcRpcsMd addrs` (∃ `HasExt netExt`) for those addresses; `grpcInvokerDone` (closed /
  canceled) fails before any transport. A program without netExt gets at most "no peer written",
  which is true. Not a cross-world issue: the definition is a pure fact of a value, no heap.
- **`isPkgInit fmt` in `grpcPeerBuf`**: persistent, given in the pre (`grpcPeerBuf_zero` takes it) and
  returned unchanged: no claim about grpc.
