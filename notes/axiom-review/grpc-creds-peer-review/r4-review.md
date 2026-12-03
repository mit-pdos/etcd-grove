# Review r4: `grpc.NewClient.wp_proof` with `dialCredsInsecure`, and `Invoke`'s `grpcWrotePeer` (#81)

Worktree `grpc-leaves` @ `ca5125d57c` (read-only). Method: the `axiom` skill. I tried to find a Go program
that panics when run but gets a no-panic triple from the axioms. No Lean on this host, so the proof-side
arguments are by reading the definitions, not mechanized.

## Verdict: SOUND WITH CAVEATS

r3's counterexample no longer goes through. None of the new attacks gives a counterexample: every
configuration the new premise admits writes a peer that satisfies `grpcWrotePeer` in real grpc-go
v1.84.0. Every configuration where the peer breaks `grpcWrotePeer` is refused by the premise or cannot
be reached from any spec. The caveats (below) say what the soundness depends on. They are guards for
future changes, not gaps today.

## 1. r3's counterexample, re-run and checked against the new text

The copy is in `r4/peercx/`, run with `GOTOOLCHAIN=go1.27.3`, grpc-go v1.84.0:
```
=== RUN   TestA
    peercx_test.go:8: recovered: grpcWrotePeer: AuthInfo is myInfo
=== RUN   TestB
    peercx_test.go:8: recovered: AuthType
ok  	peercx	0.011s
```
Go still panics. The proof route is now blocked, step by step:
- `WithTransportCredentials.wp_proof` (a theorem over the model's body) gives
  `grpcDialOptIs o (.transportCreds c)` with `c = interface.mkOk myCreds.ty v`. So `dialOptsAt sl ds`
  has `ds = [.transportCreds c]`. `dialOptsAt` is a `[∗list] o;d ∈ os;ds`, one descriptor per option.
- `NewClient` needs `⌜dialCredsInsecure ds⌝`. The last credentials option gives
  `getLast? = some (some c)`, so the premise needs `insecureCredsIs c`, that is
  `∃ v', GoInterface.ok ⟨myCreds.ty, v⟩ = GoInterface.ok ⟨insecureTC.ty, v'⟩`.
  - `GoInterface`/`GoInterfaceOk` are an inductive type and a structure (Perennial
    `GooseLang/Lang.lean:440-450`), so equality forces `myCreds.ty = insecureTC.ty`.
  - That is `Named "peercx.myCreds" [] = Named "google.golang.org/grpc/credentials/insecure.insecureTC" []`,
    which is false.
- Relabelling the option with another descriptor does not help:
  - `.transportCreds c'` or `.insecure` with `c'` insecure: `dialOptFnOk f d` is quantified over every
    input `dopt`, and the closure provably ends with `TransportCredentials = c`. `dialOptSets` then
    forces `c = c'`, or `insecureCredsIs c`.
  - Any other descriptor: `dialOptsKeep` would require `TransportCredentials` to be unchanged for every
    `dopt`.
  - A Go program cannot build its own `*funcDialOption` (the type is unexported), and no reflect or
    unsafe spec exists.
- `grpcConn` is an opaque axiom that only `NewClient`'s post produces. `Dial` and `DialContext` are
  theorems over `NewClient`, with the stronger premise `dialInsecure`. So `Invoke`'s post, with
  `grpcWrotePeer`, cannot be reached for a `myCreds` dial.

## 2. New attacks (Go: `r4/credorder/`, `go test -v`, go1.27.3, grpc-go v1.84.0)

One server: health service, insecure. Each row runs `NewClient`/`Dial` and then `Invoke` with
`grpc.Peer(&p)`, and reports the peer's dynamic types.

| case | premise | grpc-go v1.84.0 result |
|---|---|---|
| T1 `[TC(my), WithInsecure()]` NewClient | admitted (last `.insecure`) | AuthInfo `insecure.info{NoSecurity}`, `*net.TCPAddr` ×2 |
| T2 `[WithInsecure(), TC(my)]` | refused | AuthInfo `myInfo` |
| T3 `[TC(my), TC(insecure)]` | admitted | insecure info |
| T4 `[TC(insecure), TC(my)]` | refused | `myInfo` |
| T5 `grpc.Dial(a, TC(my), WithInsecure())` | admitted (`dialInsecure`) | insecure info |
| T6 `TC(insecure.NewBundle().TransportCredentials())` | admitted (type `insecureTC`) | insecure info |
| T7 `TC(insecure.NewCredentials().Clone())` | admitted | insecure info |
| T8 `[TC(nil), WithInsecure()]` | admitted | insecure info |
| T9 `[WithInsecure(), TC(nil)]` | refused (`nil` is not `insecureCredsIs`) | dial error `errNoTransportSecurity` |
| T10 no option | admitted (vacuously) | dial error: the axiom's error branch, since `¬dialNoErr` holds |
| T11 `WithCredentialsBundle(myBundle)` | no spec, no descriptor | AuthInfo `myInfo` (see caveat 1) |
| T12 bundle + `TC(insecure)` | no spec | dial error `errTransportCredsAndBundle` |
| U1 `passthrough:///unix:sock`, `TC(insecure)`, server on a unix socket | `NewClient` admitted, `Invoke` unreachable | Addr/LocalAddr `*net.UnixAddr` (see caveat 2) |

"Last option wins" holds in real grpc-go v1.84.0 (T1 to T5), as the helper's `getLast?` premise
assumes:
- `NewClient` (`clientconn.go:183-227`) applies `globalDialOptions` first, then `opts` in order. Each
  `WithTransportCredentials`/`WithInsecure` closure overwrites `copts.TransportCredentials`
  (`dialoptions.go:404,441`).
- `globalPerTargetDialOptions` run after the user's options (`:218-220`), but only
  `stats/opentelemetry/csm.EnableObservability` registers any, and they set stats and telemetry
  options, not credentials. No program can reach `internal.AddGlobalDialOptions`: it lives under
  `internal`, and nothing outside tests calls it.
- The model (`models/grpc/clientconn.go:122-165`, `dialoptions.go:410-451`) has the same order and
  the same closures.

"Every option" would be strictly stronger and is not needed. "Last" also keeps `Dial`'s `dialInsecure`
sufficient.

Other attacks:
- **Custom dialers.** `WithContextDialer`/`WithDialer` returning non-TCP conns, and `WithAuthority`:
  none has a spec or a descriptor, and `dialOptsKeep` is total over `dialOptions` (including
  `copts.Dialer` and `CredsBundle`), so no proved spec can describe them.
- **A credentials bundle on a subconnection** (`clientconn.go:1465`, `NewSubConnOptions.CredsBundle`):
  only a custom balancer (grpclb, xds) sets one. The only resolver with a spec is etcd's
  (`grpcResolverAt`: round_robin only), and passthrough has no service config.
- **Proxies** (`HTTPS_PROXY`): `proxyDial` dials TCP and may wrap the conn in `bufConn`, whose
  `RemoteAddr` is the inner `*TCPAddr`. The type claim survives. (Where the bytes go is an environment
  question, outside this review.)
- **Cross-world check.** `insecureCredsIs` and `dialCredsInsecure` are pure facts about values. Their
  only use as a conclusion is inside a closure's WP post, which is per execution. No entailment from
  bare cells.
- **Nil or typed-nil credentials** are refused (T9). Typed-nil credentials have a different dynamic
  type.

## Caveats (what soundness depends on; worth a line in InvDial's header)

1. **`dialCredsInsecure` is vacuous when no option sets the transport credentials.** That is sound
   only because grpc then fails (`errNoTransportSecurity`, T10). Two things keep it so:
   - no descriptor may set `copts.CredsBundle`;
   - no program-reachable global dial option sets credentials.

   T11 shows that a `WithCredentialsBundle` dial with no `TransportCredentials` succeeds and writes
   the bundle's `AuthInfo`. If a `.credsBundle` descriptor (or a spec of `WithCredentialsBundle`, or of
   anything that adds global or per-target options) is ever added, `credsSetOf`/`dialCredsInsecure`
   must cover it, or the r3 hole reopens. Today `dialOptsKeep`'s totality (h64's C1) blocks it.

2. **`grpcWrotePeer`'s `*TCPAddr` clause does not come from `NewClient`.** It comes from `Invoke`'s
   per-attempt premise `isGrpcRpcsMd addrs`:
   - `dialPassthrough` admits `passthrough:///unix:sock` (every byte is `passthroughByteOk`), and in
     grpc-go `ParseDialTarget("unix:sock")` dials a unix socket. U1 shows the peer is then
     `*net.UnixAddr`.
   - Such a peer is unreachable only because a registration at `"unix:sock"` needs
     `addrProto`/`grpcAddrAt`. Those come from the net extension's start resources only for `addrOk`
     (IPv4) addresses, and `net.Listen.spec` needs `listenOk`.

   Not a gap today. But a future `Invoke`/`NewStream` path that writes peers without that premise
   (`grpcInvokerDone` writes none: Go fails before a transport is chosen) would need `dialPassthrough`
   to exclude a `unix:` prefix.

3. **r3's related model issue is closed by the same premise.** The model panics with `notModelled` on
   non-insecure credentials. `myCreds` with `SecurityProtocol: "insecure"` passed the model's check
   but is now refused too.

## Files

- `/shared/tmp/zeldovich-proving-3/grpc/r4/peercx/`: r3's counterexample, re-run.
- `/shared/tmp/zeldovich-proving-3/grpc/r4/credorder/`: `credorder.go` and `credorder_test.go`
  (T1-T12, U1).
