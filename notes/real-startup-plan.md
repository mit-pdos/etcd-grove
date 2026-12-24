# etcd's own start-up in the deployment theorems: the plan

2026-12-24. Scope of the proof that a member of `etcd_robust`, `etcd_robust_nocrash` and `k8s_robust` may start through
`etcdmain.Main(Args(c))` as well as through `server.MainLogger`. The Go change is `p2-realmain/2026-12-24` @ `2a6decb1ea2`
(`examples/etcd/dist/server/{etcdmain,server}.go`). It follows coordinator-E's guidance (#102 8025129669) and
etcd-grove-d4's account of `Etcd.Close` (#102 8025123361). Nothing here is approved: section 4 lists each trusted change to
ask for.

Line counts are executed, non-comment Go lines of one idle start-up (coverage), or whole bodies where marked "body".
"Reuse" means that a proved spec exists on `lean`; whether its statement fits unchanged is checked when it is applied.

## 1. Findings that shape the plan

1. **goose translates all of it.** `embed`, `etcdmain`, `pkg/v3/flags`, `osutil`, `cmux`, `v3client`, grpcproxy's `adapter`
   and zap's `zapgrpc` translate at the current Perennial pin with no missing feature (branch `p2-startup/2026-12-24`).
   All 47 new modules build (`Code`, `GeneratedProof`). Package initializers (`etc/gen-init.py`) are not generated yet.
2. **The full `Etcd.Close` is needed even with no signal**, but only because of `--listen-metrics-urls`. `StartEtcd` starts
   the server, the peers and the clients, then opens the metrics listener. If that `net.Listen` fails, its deferred
   function runs `Close` on a running member. The network model lets `Listen` fail. Without that flag, `Close` runs only
   before `NewServer` has succeeded: with `e.Server` nil, no goroutine started, only listeners to close.
3. **The initial check cannot fail**, so `Server.Cleanup` is not reached: `corruptionChecker.InitialCheck.spec` returns nil.
4. **Pre-vote is already covered**: `NewServer`'s specs take `cfg.PreVote` either way. Switching path across a crash changes
   no durable state's format, so the restart theorem's work is to generalise `memberCfg` (35 files name it) from one record
   to a condition on the configuration.
5. **An error of `StartEtcd` is read**: main runs `errors.AsType[*DiscoveryError](err)` and `err.Error()` on it. `NewServer`'s
   posts say only `err ≠ nil`. They need "the error's tree can be walked and its `Error` is safe". `NewServer` has several
   proof copies (fresh, restart, guarded), so this may be the largest change to existing proofs.
6. **`Panic` on a directory named `proxy`**: `identifyDataDirOrDie` panics if the data directory holds `proxy` and not
   `member`. The member's file ownership has to give the directory's listing at every boot, after a crash too.
7. **Three packages' variables are written after initialization**: `grpc.EnableTracing` (set to false, its value),
   `rafthttp.ConnReadTimeout`/`ConnWriteTimeout` (set to their defaults by the flag package) and `grpclog`'s logger. Today
   `isPkgInit` makes the first two read-only for good, so the store cannot be proved. The write happens before any
   goroutine starts, so the fix is ownership handed to main (piece H), not a trusted change.
8. **The environment model does not relate `os.Environ` to `os.Getenv`**: `syscall.runtime_envs` returns arbitrary strings,
   unrelated to the machine's `OsState.env` that `Getenv` reads. So `etcdEnvSet() = false` tells the proof nothing about
   the `os.Getenv("ETCD_…")` calls of `SetFlagsFromEnv`. See T3.

No bug in etcd was found while scoping.

## 2. The call graph under `Args`

Status: **R** reuse; **P** prove; **T** a trust-boundary spec, existing or asked for in section 4; **U** unreachable.

### `etcdmain` (207 lines)

| Function | Status | Notes |
|---|---|---|
| `init` ×2, `newGatewayCommand`, `newGatewayStartCommand`, `newGRPCProxyCommand`, `newGRPCProxyStartCommand` | P | build the two subcommands at package initialization; need cobra's `AddCommand`/`Flags` and pflag's `AddFlag` and `…Var` with bodies |
| `Main` | P | `args[1]` is `--name=…`, so neither subcommand runs; needs `len(args) > 1` only |
| `checkSupportArch` | P | builds an info-level logger; returns on amd64 |
| `startEtcdOrProxyV2` | P | the main path, plus its error tail (finding 5) |
| `newConfig`, `config.parse`, `configFromCmdLine`, `validate`, `parseWarningUnaryRequestDuration` | P | piece A |
| `identifyDataDirOrDie` | P | over `fileutil.ReadDir` (R); finding 6 |
| `startEtcd` | P | waits on ready or stopped |
| `notifySystemd` | P | `daemon.SdNotify`: T5 |
| `configFromFile` | U | no `--config-file`; `ETCD_CONFIG_FILE` excluded by `etcdEnvSet` |
| `startGateway`, `startGRPCProxy` and the rest of `grpc_proxy.go`, `gateway.go`, `util.go`, `grpc_proxy_logger.go` | U | only with that first argument |

### `embed` (828 lines)

| Function | Status | Notes |
|---|---|---|
| `init` | P | `netutil.GetDefaultHost`: T4; its result is not used, since `Args` sets the advertised URLs |
| `NewConfig`, `Config.AddFlags`, `Validate`, `checkBindURLs`, `checkHostURLs`, `updateCipherSuites`, `updateMinMaxVersions`, `UpdateDefaultClusterFromName`, `InitialClusterFromName`, `PeerURLsMapAndToken`, `get…URLs`, `defaultPeerHost`, `defaultClientHost`, `IsNewCluster`, `ElectionTicks`, `InferLocalAddr`, `ClientSelfCert`, `PeerSelfCert`, `parseBackendFreelistType`, `parseCompactionRetention` | P | piece D; the last branches of the self-cert and local-address functions are U |
| `setupLogging`, `NewZapLoggerBuilder`, `SetupGlobalLoggers`, `GetLogger` | P | piece C |
| `configurePeerListeners`, `configureClientListeners`, `createMetricsListener`, `resolveURL`, `newServeCtx` | P | piece E; `FDLimit` is R |
| `isMemberInitialized` | P | `wal.Exist`, `wal.Unsaved`: R |
| `StartEtcd`, `print`, `startHandler`, `errHandler`, `Err` | P | piece G |
| `servePeers`, `serveClients`, `serveMetrics`, `serveCtx.serve`, `configureHTTPServer`, `createMux`, `createAccessController` | P | piece G, over T2 |
| `Etcd.Close`, `stopServers` | P or partly U | finding 2; section 3 |
| `accessController.ServeHTTP`, `corsHandler.ServeHTTP`, `errCVE20185702` | U | given T2's client law: no HTTP/1 connection reaches the client port |
| `grpcGatewayDial`, `pickGRPCGatewayServeContext` | P / U | the first returns nil at once |
| `registerGateway`, `registerPprof`, `registerTrace`, `grpcHandlerFunc`, `wsProxyZapLogger`, tracing, journal, log rotation, `GetDNSClusterNames`, configuration file | U | turned off by `Args` or by defaults, with the `ETCD_*` variables excluded |

### Below them

| Package | Lines | Status |
|---|---|---|
| `flag` (standard library) | about 250, body | P: `Var` and the `…Var` functions, `Parse`, `parseOne`, `Set`, `Lookup`, `Visit`, `VisitAll`; names only today |
| `pkg/v3/flags` | 116 | P |
| `pkg/v3/featuregate` | 82 | `New`, `Add`, `Enabled`, `features.NewDefaultServerFeatureGate`: R; `AddFlag`, `Set`, `SetFromMap`, `String`, `KnownFeatures`: P |
| `net/url`, `client/pkg/v3/types` | | `Parse`, `URL.String`, `NewURLs`, `URLsMap.String`: R; `NewURLsMap`, `URLs.String`, the round trip of `http://addr`: P |
| `time.ParseDuration`, `strconv` | | `Duration.String`, `ParseBool`, `ParseInt`, `ParseUint`, `Format…`: R; `ParseDuration` and `ParseDuration (d.String()) = d`: P |
| `net.ParseIP` | about 150, body | P: over `netip.ParseAddr`, now a trusted opaque; the proof needs only that it returns |
| `client/pkg/v3/logutil`, `tlsutil.GetTLSVersion` | 24 | P |
| zap's constructors (`Config.Build`, `New`, `Open`, `ReplaceGlobals`), `zapcore`'s core and sampler | about 200 | P, with T1 for the write itself |
| `client/pkg/v3/transport` listeners | about 90 | P; the transports they share with `rafthttp` are R |
| `cmux` | 30, about 150 body once a connection arrives | P |
| `v3client.New`, `v3election`, `v3lock`, the `adapter` | 20 | server constructors, `NewLeaseFromLeaseClient`, `NewWatchFromWatchClient`, `NewLockServer`, `NewElectionServer`: R; `NewCtxClient`, two more `New…FromClient`, the registrations: P. Nothing calls the election and lock services in the deployment |
| `etcdhttp` | 78 | `HandleHealth`, `newPeerHandler`: R; `HandleMetrics`, `HandleDebug`, `HandleVersion`: P for the registration |
| `osutil` | 9 | `RegisterInterruptHandler`, `HandleInterrupts`, `Exit`: P; `setDflSignal`: U or T6 |
| `NewServer`, `Start`, `InitialCheck`, `v3rpc.Server` | | R, with finding 5's stronger error post |
| `MustVerifyIfEnabled` | | P: returns at once, `ETCD_VERIFY` unset |

## 3. `Etcd.Close` and signals: two options, for a person to choose

`Close` has two callers. They exclude each other: `StartEtcd`'s deferred call runs only when `StartEtcd` fails, and the
signal handler's only after it has succeeded. So `EtcdServer.Stop` is called at most once, which is what d4's spec needs.

| | A: a signal may arrive at any time | B: no signal is delivered |
|---|---|---|
| Model | signal state in an extension: `Notify` registers the channel, a SIGINT or SIGTERM is sent at any step, or never | the header's prose states the assumption; `Notify` never sends |
| Statement | stronger, text unchanged | an added environment assumption: needs a person's sign-off |
| To prove | `Etcd.Close` on a serving member (90 lines), `HandleInterrupts`'s goroutine (30), then exit | `HandleInterrupts` up to its blocked goroutine (10 lines) |
| Specs needed that nobody has | `http.Server.Shutdown`, grpc's `GracefulStop` and `Stop` on a serving member, closing a listener under cmux, `signal.Stop`, `syscall.Kill`, `syscall.Getpid` | none beyond `Notify` |
| Waits for | d4's `EtcdServer.Stop` and the etcd fork fix, version 2 (Upamanyu) | nothing |
| True of the tests | yes | yes: the harness kills with SIGKILL and power loss only |

**Does the first version need `Close`?** With option B and no metrics listener in `Args`, only its early form: `e.Server` nil,
listeners closed, no goroutine running. That form needs neither d4's work nor the fork fix. With the metrics listener, or
with option A, it needs all of `Close`. d4's split fits both cases: `stopServers` and the peers here, everything below
`EtcdServer.Stop` with d4.

A first version may therefore leave `--listen-metrics-urls` out of `Args`, and add it with `Close`. The cost: on boots that
pick etcd's main, nothing listens on the health address, so the health client checks nothing there. The client's Go code
allows that: it already meets members that are down. Its proof should too, but I have not tried it. This is a change of
the Go text, so it is a request, not a decision.

## 4. Trusted changes to ask for

Each goes to coordinator-E on its own before it is on a landing branch.

| # | Change | Reason | Axioms |
|---|---|---|---|
| T1 | A Go model of zapcore's `ioCore.Write` that writes nothing, listed under known limitations (#56) | E's guidance, point 1. Everything around it is real code and proved: `Enabled`, `Check`, the sampler, `Fatal`'s exit. The gap: the model does not call the fields' `Error`/`String` methods. Nothing in main reads a write's result, except `CheckedEntry.Write`, which prints it to stderr, so the model must be able to return an error too. `ioCore.Sync`'s error is discarded by every caller here | 0 |
| T2a | Replace the axiom on `http.Serve` by one on `(*http.Server).Serve`, for any listener that meets a contract (`Accept`, `Close`, `Addr`, and the connection methods the server calls); prove `http.Serve` from its body, and the contract for `*net.TCPListener` | `embed` calls `(*http.Server).Serve` with a cmux listener over timeout and keep-alive listeners. The present axiom accepts only a `*net.TCPListener`. To combine with d4's `Serve_implOk` change, which edits the same statement | 0 net |
| T2b | The same generalisation of `grpc.Server.Serve`'s axiom | the same reason; the listener is cmux's over `LimitListener` | 0 net |
| T2c | A law of the opaque client protocol: what a client sends on a gRPC address starts with the HTTP/2 client preface, or is a prefix of it | cmux sorts connections by their first bytes. Without it a connection could be sent to the HTTP/1 server. The grpc model writes the 24 bytes first. Only the converse law (the preface may be sent) exists today | +1 |
| T3 | `syscall.runtime_envs` returns the entries of the machine's environment, the one `Getenv` reads | finding 8, and E's guidance, point 3: a model over the primitive. A Perennial change. Without it `EtcdMain` would have to test each of the roughly 120 `ETCD_*` names with `os.Getenv` | 0 |
| T4 | `netutil.GetDefaultHost` returns any string and error | runs in `embed`'s `init`; netlink system calls. Its result is not used under `Args` | +1, or a Go model with 0 |
| T5 | `daemon.SdNotify`'s send to `NOTIFY_SOCKET` | with the variable unset it returns at once, which is provable. Otherwise it dials a unix datagram socket, which the network model lacks. Alternative with nothing trusted: `EtcdMain` also returns when `NOTIFY_SOCKET` is set | +1 or 0 |
| T6 | `os/signal.Notify` | section 3: an extension (A) or an environment assumption (B) | either |
| T7 | `/metrics` and `/debug/vars` handlers (`promhttp`, `expvar`) | only if the health address's protocol admits such a request; the deployment's health client sends none | 0 expected |
| T8 | `runtime.GOMAXPROCS(0)` and `runtime.NumCPU()` return any positive integer | logged by `print` | +2, or 0 with Go models |

**Names-only packages** (no body reached under `Args`; each configuration says so): `grpc-gateway/v2/runtime`, `wsproxy`,
`client/pkg/v3/srv`, `pkg/v3/debugutil`, otel's `sdk/trace`, `crypto/x509` and `pkix`, lumberjack, the grpc middleware's
`interceptors`, and, until piece H translates what they need, cobra and pflag; of `tlsutil`, all but `GetTLSVersion`.
Dropped from the imports altogether: the journal, `x/net/trace`, `x/net/http2`, the gateway stubs, the OTLP exporters, yaml. Dropping an
import also drops that package's initializer from the model. That claim needs its own argument, package by package, in the
request.

**`trusted` functions in the five packages**: none in `embed`, `etcdmain`, `flags` and `cmux`. In `osutil`, at most `dflSignal`
(a raw `rt_sigaction` system call), and only with option A.

## 5. Pieces

Independent unless a dependency is given. "New" is Go lines to prove.

| | Piece | New | Trusted | Depends on |
|---|---|---|---|---|
| A | `flag`, `pkg/v3/flags`, `etcdmain`'s configuration: parsing `Args(c)` gives the expected record | about 450 | T3 | B, D for the last step |
| B | `featuregate`'s flag methods | 82 | none | |
| C | zap's constructors, `logutil`, `setupLogging`, and `zapLoggerOk` generalised from "a no-op logger" to "a logger whose core meets the core contract", callers unchanged | about 260 | T1 | |
| D | `embed.Config`'s pure methods, `ParseDuration`, URL round trips, `NewURLsMap` | about 400 | none | |
| E | `transport`'s listeners, `cmux`, the listener contract | about 270 | T2a, T2b for the contract | |
| F | T2's statements, with d4 | | T2a–c | E's contract |
| G | `StartEtcd`, serving, `v3client`, early `Close` | about 420 | T2, T4, T8 | C, D, E, F |
| H | `Main`, package initializers (cobra and pflag with bodies), ownership of the variables of finding 7, `osutil`, the data directory (finding 6) | about 300 | T5, T6 | A, G |
| I | `NewServer`'s error post (finding 5) | 0 | none | |
| J | `MainDeployment`'s two arms, `memberCfg` generalised, the three theorems | about 40 | none | all |
| K | full `Close`: option A, or the metrics listener | about 120 | T6 | d4, fork fix |

Order: B, D and the parts of A and E that need nothing trusted now, in parallel. C's `zapLoggerOk` and I early, because they
touch the most existing files. F as soon as d4's `Serve_implOk` change lands. G, H, J last. K separately.

`zapLoggerOk` is named in about 690 files. Only 8 unfold what is in it, so C should leave the callers alone.

## 6. What the plan does not know yet

- Whether the health client's proof goes through for a member with no health listener (section 3).
- Whether main can still get the exclusive resource of package initialization that finding 7's fix wants. It exists while
  initializers run (`ownInitLb`); no proof hands it to a program's main today.
- What the http and grpc servers do with a connection that is not a `*net.TCPConn`. Both test for optional methods such as
  `CloseWrite`, which cmux's connection lacks. T2's contract has to cover those paths.
- How large finding 5 is, until one `NewServer` proof has been changed.
- Initializers of the packages left out (section 4).

## 7. Requests on the Go text

1. Leave `--listen-metrics-urls` out for a first version? (section 3)
2. Return from `EtcdMain` when `NOTIFY_SOCKET` is set? It avoids T5.

`--log-level=error` can stay: with T1 the level no longer matters to the proof.
