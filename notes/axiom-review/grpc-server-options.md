# Axiom review: `grpc.Server.Serve.wp_proof` and server options that crash a connection

Found by the third axiom pass over the grpc boundary (2026-12-22, Finding 1); fixed 2026-12-22 on
`d4-deccx-fix/2026-12-22` (coordinator-E, #101 7963569117). A bug of this repository's own specs, not of etcd. Go: grpc-go v1.84.0, go1.27.3.

## Verdict: FALSE, refuted in Lean and in Go; fixed

`srvOptsSameBut` (`Proof/google_golang_org/grpc/InvGrpcServer.lean`) says which fields of `serverOptions` an option of a
known kind may change. It let an option set `keepaliveParams`, `writeBufferSize` and `readBufferSize` to any value, and
`Serve` promises no panic of a server built with such options. Some values panic on a connection's goroutine
(`server.go:991`), which has no `recover`:

| setting | where |
|---|---|
| `MaxConnectionAge` negative, or 1 to 9ns | `getJitter`: `rand.Int64N(2*(v/10))` with a bound of 0 or less (`internal/transport/http2_server.go:234,1497-1505`) |
| `WriteBufferSize(math.MaxInt)` | the buffer's `make` (`internal/mem/buffer_pool.go:356`, from `internal/transport/http_util.go:337`) |
| `ReadBufferSize(math.MaxInt)` | `bufio.NewReaderSize` (`internal/transport/http_util.go:427-438`) |

**Go**, `examples/axiomcx/srvwbuf`: `Main` listens, serves with `WriteBufferSize(math.MaxInt)` and connects once; it
panics in 20 of 20 runs (`TestMain_`). `TestOptionsPanic` measures the other settings of the table.

**Lean**, at `0a93fbe78e4`: `{{ isPkgInit grpc ∗ isPkgInit net ∗ netAddrFree "127.0.0.1:7391" }} Main() {{ True }}`, under
`ThreadBoundLe GF (2^30)`, proved with no `sorry` by the third pass. `#print axioms`: Lean's three, `addrClaim` and
`grpc.Server.Serve.wp_proof`. The proof is `grpc-server-options/Refutation.lean`. For the two other options that pass
proved only that they are neutral. The closed form over the operational semantics was not built.

## The fix

The three fields leave the whitelist, so an option that sets one has no kind and `NewServer` cannot take it. No proof
used them. There are no bounds yet: etcd's own `KeepaliveParams` call (`embed/etcd.go`, `Time` and `Timeout` only) will
need a kind that asks for a `MaxConnectionAge` of 0 or at least 10ns, which the plan's `KeepaliveParams.spec` now does.

## The axiom's own statement

The narrowed whitelist alone leaves `Serve`'s statement covering a server whose three fields hold any value, unreachable
only because `NewServer` is the one proved way to a server. So `srvOptsIs`, the axiom's premise on the options, now also
says that the three fields are those of `grpc.defaultServerOptions` (`srvConnOptsAs`), the variable `NewServer` copies.
`NewServer`'s proof gives it. No program in this repository sets one of the three fields on a server, outside the counterexample.

It names the variable, not its values, because grpc's package fact does not state them. Stating them there would change the
meaning of 31 more axioms, whose statements reach that fact. Naming the variable is meant to reach two: `Serve`, and
`grpc_prometheus.ServerMetrics.InitializeMetrics.implOk`, which takes a server and gives it back.

Checked in Lean, 2026-12-22, none of it in the build:

| check | result |
|---|---|
| the translated initializer's literal has both buffers 32768 and the zero `ServerParameters` | proved, inside `InitLinked.lean`'s proof |
| a built server's three fields are those of any value the variable is known to hold | proved, `srvOptsIs_connOpts` in `grpc-dec-reuse/Weaker.lean` |
| the new `srvOptsSameBut` and `srvOptsIs` imply the old ones | proved, same file |
| the refutation on the present text | stops at `WriteBufferSize`, which is not neutral |
| the same with the three fields back in the whitelist | stops at `NewServer`, which cannot prove the three equalities |

The zero `ServerParameters` is safe: the transport replaces its zero fields by its defaults, and the default maximum age
is no limit, which gets no jitter (`internal/transport/http2_server.go:226-245,1497-1505`).

## The fields that stay

Whether an extreme value can panic in `NewServer`, `Serve` or a connection's goroutine. Measured by
`TestOptionsSurvive`: three connections and calls for each value, with a 200kB message each way.

| field | values run | why none panics (by reading) |
|---|---|---|
| `maxConcurrentStreams` | 0, 1, max | a semaphore's count (`server.go:1987`) and a setting sent to the client |
| `maxReceiveMessageSize`, `maxSendMessageSize` | min, max | compared with a length (`rpc_util.go:797`, `stream.go:1861`) |
| `keepalivePolicy` | `MinTime` min and max | a time addition and comparison (`http2_server.go:912-932`); the test's client sends no early ping, so that line is only read |
| `initialWindowSize`, `initialConnWindowSize`, `staticWindowSize` | min, max | below the default they are ignored (`http2_server.go:193-199`) |
| `sharedWriteBuffer`, `waitForHandlers` | true | booleans |
| `connectionTimeout` | min, 0, max | a deadline (`server.go:1005`); a past one fails the connection |
| `maxHeaderListSize`, `headerTableSize` | 0, max | limits and settings sent to the client (`http2_server.go:174-216`) |
| `numServerWorkers` | 1, 100000 | `NewServer` starts that many goroutines (`server.go:705`) |

`NumStreamWorkers(math.MaxUint32)` was not run: four billion goroutines run out of memory, which the semantics does not
model, for this or any other program.
