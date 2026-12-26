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
| `net/url`, `client/pkg/v3/types` | | `Parse`, `URL.String`, `NewURLs`, `URLsMap.String`: R; `NewURLsMap`, the round trip of `http://addr`: P; `URLs.String`: proved |
| `time.ParseDuration`, `strconv` | | `Duration.String`, `ParseBool`, `ParseInt`, `ParseUint`, `Format…`: R; `ParseDuration` and `ParseDuration (d.String()) = d`: P |
| `net.ParseIP` | about 150, body | P: over `netip.ParseAddr`, a trusted opaque until 2026-12-24, now translated over the model of `unique` |
| `client/pkg/v3/logutil`, `tlsutil.GetTLSVersion` | 24 | P |
| zap's constructors (`Config.Build`, `New`, `Open`, `ReplaceGlobals`), `zapcore`'s core and sampler | about 200 | P, with T1 for the write itself |
| `client/pkg/v3/transport` listeners | about 90 | P; the transports they share with `rafthttp` are R |
| `cmux` | 30, about 150 body once a connection arrives | P |
| `v3client.New`, `v3election`, `v3lock`, the `adapter` | 20 | server constructors, `NewLeaseFromLeaseClient`, `NewWatchFromWatchClient`, `NewLockServer`, `NewElectionServer`: R; `NewCtxClient`, two more `New…FromClient`, the registrations: P. Nothing calls the election and lock services in the deployment |
| `etcdhttp` | 78 | `HandleHealth`, `newPeerHandler`: R; `HandleVersion`, `HandleDebug`, `HandleMetrics`: the registration proved, the last over an axiom on `promhttp.Handler` |
| `osutil` | 9 | `RegisterInterruptHandler`, `HandleInterrupts`, `Exit`: P; `setDflSignal`: U or T6 |
| `NewServer`, `Start`, `InitialCheck`, `v3rpc.Server` | | R, with finding 5's stronger error post |
| `MustVerifyIfEnabled` | | P: returns at once, `ETCD_VERIFY` unset |

### `etcdmain`'s initializer (2026-12-25, p2-su-maininit)

`etcdmain.wp_initialize'` (`Proof/go_etcd_io/etcd/server/v3/etcdmain/InitLinked.lean`) gives `isPkgInit etcdmain`, which `startEtcdOrProxyV2` takes. Its hypotheses are those of
`embed.wp_initialize'`: two environment settings (`GODEBUG`'s `fips140`, `GRPC_BINARY_LOG_FILTER`) and, until 2026-12-26, `GetDefaultHost.spec` (now from an axiom, proposed). It needs two configuration changes that a person has to approve, each in a
commit of its own ("proposal, not approved"):

1. Bodies: `Code/github_com/spf13/pflag.toml` (the seven `...Var` methods the two commands use and what they run), `Code/github_com/spf13/cobra.toml` (`Command.{Flags,AddCommand}` and what they
   run) and `Code/encoding/csv.toml` (the writer, new). A flag of type `[]string` prints its default value with `encoding/csv`'s writer (pflag's `writeAsCSV`), so the writer is proved too.
2. `context` among the imports of `Code/go_opentelemetry_io/otel/metric.toml`. Without it goose left the counters' types undefined, and `embed`'s initializer reached four generated instances proved by `sorry`.

What the proofs say of these packages is what the initializer needs and no more: `pflag.ownFlagSet f names` (a set holds flags of these names, so declaring one twice, which panics, is excluded by a premise),
`cobra.ownCommand c names parent`, and `csv.ownWriter`. `csv.Writer.Write`'s spec covers records of at most one field that fits the buffer: a second field needs `bufio.Writer.WriteRune`, which has no body in
the translation. The two `init` functions are linked in `CommandsLinked.lean`; the help text's lines are in `FlagsLine.lean`.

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
| T3 | `os.Environ` returns the entries of the machine's environment, the one `Getenv` reads (text: section 11) | finding 8, and E's guidance, point 3: a model over the primitive. A change to `fsExt`'s semantics here, and the same fix proposed for Perennial. Without it `EtcdMain` would have to test each of the roughly 120 `ETCD_*` names with `os.Getenv` | 0 |
| T4 | `netutil.GetDefaultHost` returns any string and error | runs in `embed`'s `init`; netlink system calls. Its result is not used under `Args` | +1, or a Go model with 0 |
| T5 | `daemon.SdNotify`'s send to `NOTIFY_SOCKET` | with the variable unset it returns at once, which is provable. Otherwise it dials a unix datagram socket, which the network model lacks. Alternative with nothing trusted: `EtcdMain` also returns when `NOTIFY_SOCKET` is set | +1 or 0 |
| T6 | `os/signal.Notify` | section 3: an extension (A) or an environment assumption (B) | either |
| T7 | `/metrics` and `/debug/vars` handlers (`promhttp`, `expvar`) | only if the health address's protocol admits such a request; the deployment's health client sends none | 0 expected |
| T8 | `runtime.GOMAXPROCS(0)` and `runtime.NumCPU()` return any positive integer | logged by `print` | +2, or 0 with Go models |

**Names-only packages** (no body reached under `Args`; each configuration says so): `grpc-gateway/v2/runtime`, `wsproxy`,
`client/pkg/v3/srv`, `pkg/v3/debugutil`, otel's `sdk/trace`, `crypto/x509` and `pkix`, lumberjack, the grpc middleware's
`interceptors`, and, until piece H translates what they need, cobra and pflag; of `tlsutil`, all but `GetTLSVersion`.
Dropped from the imports altogether: the journal, `x/net/trace`, `x/net/http2`, the gateway stubs, the OTLP exporters, yaml. Dropping an
import also drops that package's initializer from the model. Section 10 has the argument, package by package.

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
- What the http and grpc servers do with a connection that is not a `*net.TCPConn`. Both test for optional methods such as
  `CloseWrite`, which cmux's connection lacks. T2's contract has to cover those paths.
- How long finding 5 takes: section 8 has its extent; no `NewServer` proof has been changed yet.

## 7. Requests on the Go text

1. Leave `--listen-metrics-urls` out for a first version? (section 3)
2. Return from `EtcdMain` when `NOTIFY_SOCKET` is set? It avoids T5.

3. `--log-level=fatal` in place of `error` for a first version? (2026-12-24; replaces the earlier note here that the level does not matter.) At
   `error`, every `lg.Error` in the server formats and writes its fields, so each of its callers must show that the fields can be encoded
   (176 call sites in 70 proof files), and raft's `Errorf` formats its arguments. At `fatal`, only `lg.Fatal` writes, just before the process exits;
   zap returns from `Error` and `Errorf` before formatting, as with the no-op logger. The cost: the theorems then say nothing of a member
   that logs errors.

## 8. Finding 5 sized: `NewServer`'s error (landed 2026-12-24 as `errReadable`, but for the row on `NewTimeoutTransport`, still a hypothesis)

**What main does with the error**: `errors.AsType[*DiscoveryError](err)`, `err.Error()`, and `zap.Error(err)` in `lg.Fatal`.

**Proposed post**: in the error case, `errReadable err` beside `err ≠ nil`, persistent. It is `fmtErrorOk err` (`Spec/fmt/ErrorOk.lean`:
`Error()` returns a string) and "a walk of the error's tree returns", as `errTreeTerm` (`Spec/errors/ErrTree.lean`) says for `errors.Is`.
`AsType` needs the same for its own walk (`As` and `Unwrap` methods), which no predicate here states. No new axiom is expected for the
predicate.

**Where an error can come from under `Args`** (first start and restart), by the specs as they are:

| Source | Says today | Needed |
|---|---|---|
| `TouchDirAll`, `IsDirWriteable`, `removeBackendDurably`, `wal.Discard` | `fmtErrorOk` | the tree law, for the OS errors and for `fmt.Errorf`'s `%w` wrapper |
| `NewRoundTripper`, `Transport.Start`, from `NewTimeoutTransport` | `err ≠ nil`, from the axiom `NewTimeoutTransport.implOk` | **trusted**: either a readable error in the axiom, or `err = nil`. By reading `ClientConfig` and `NewTransport`, a `TLSInfo` with no certificate, CA, local address or `EmptyCN` gives no error. Not proved, since the body is `trusted` |
| `VerifyBootstrap`, `bootstrapNewClusterNoWAL`, `ValidateMaxLearnerConfig`, `Finalize` | `err ≠ nil`, or nothing | reprove; their errors are `fmt.Errorf`'s or package variables |
| `ValidSnapshotEntries` in `recoverSnapshot`, `schema.Validate` | `err ≠ nil`, or nothing | reprove; not yet read down to every leaf |
| `NewTokenProvider`, `v3compactor.New` | nothing on the error | for the deployment's token and modes, no error is returned |
| `NewClusterFromURLsMap`, `syncBackendDir`, `restoreAlarms`, `bootstrapWALFromSnapshot` | `err = nil` | nothing |
| `JoinCluster` (`DiscoveryError`), `bootstrapExistingClusterNoWAL` | | unreachable: no discovery flag, `--initial-cluster-state=new` |

**Statements that change**
- The bootstrap chain: `bootstrapBackend`, `bootstrapBackendRestartAt`, `bootstrapCluster`, `bootstrapClusterWithWAL`,
  `bootstrapNewClusterNoWAL`, `bootstrappedCluster__Finalize`, `bootstrapRestartBranch`, `bootstrap`, and the fresh start's `bootFreshK.law`.
- `NewServer`, first start: `specFreshK`. Restart: `specRCoreSelRt`, `specRCoreGuarded`.
- The deployment's interface to it: `MainLogger.nsStepB`, `nsStepB0` and `MemberDiskI.newServer.law` (`crash/robust/NewServerFacade.lean`).

**Proofs that change**: `skel/NewServerFreshCore.lean` (3,606 lines) and `m1/NewServerRestartCoreSelRt.lean` (3,473), each only in its
few error returns; `bootstrapBackend.lean` (4,108) and `bootstrapRestartBranch.lean` (1,424); the adapters `NewServerFreshGuardedLinked`,
`NewServerRestartGuardedLinked`, `NewServerImageLaw4*`. The other `NewServer` variants (`specG`, `specGAt`, `specGAtA`, `specCase`, `specR`,
`specC`, `specG_dist`, `specRCore`, `specRCoreSel`) can stay as they are, unless a shared proof forces them.

**To keep it small**: state the new posts as variants beside the old ones, the old ones following by dropping the fact, so that MainLogger's path
does not change.

## 9. Finding 7: ownership of the variables main writes (landed 2026-12-24 for rafthttp's two timeouts; `grpc.EnableTracing` converted 2026-12-25, approved, not landed)

The text up to "It covers only stores" describes the prototype; `Proof/runtime/StartCell.lean` is what landed.

`Proof/runtime/StartCell.lean`: `startCell a v` (persistent) says that variable `a` holds `v`. The holder of the package state
(`ownInitializing`), which main still has after its imports' initialization, may store `v` again or load it. `startOver` (persistent) says that
main has given the package state up; from then on `startCell a v` gives `a ↦□ v`. A plain persistent fact is not enough, because GooseLang's store takes
two steps and needs the variable to itself.

Checked on `rafthttp.ConnReadTimeout` and `ConnWriteTimeout`:
- rafthttp's fact holds the two start cells, and its generated initializer allocates them;
- etcdserver's initializer, which reads one, still proves;
- the readers `newStreamRoundTripper` and `streamWriter.run` prove with `startOver` as one more premise;
- a small main (`api/rafthttp/StartDemo.lean`) stores both, ends the start and calls `newStreamRoundTripper`.

It covers only stores of the value the variable already has. That is what main does under `Args`.

**What carries `startOver`**: `netHttpOk` (persistent; `Transport.Start` and every `NewServer` variant already took it), so that `NewServer`'s specs
kept their text. The adequacy proofs supply it, where they dropped the package state before, so no adequacy theorem gained a hypothesis.

**`grpc.EnableTracing`.** `etcdmain` stores `false` (`etcdmain/etcd.go:44`), the value it has; `embed` stores `true` only at log level debug, which
`Args` does not set. `grpcInit` said that the variable is read-only and false for good, so the store had no proof. Two rules do not do:
- `startCell` alone lends the holder of the package state the whole variable: a program could store `true`, never end the start, and still call
  `ClientConn.Invoke`, whose axiom holds only while the variable is `false`.
- `startFlag` (only the value already there may be stored) was withdrawn: a goroutine already inside `Invoke`, `NewStream` or `Serve` may read the
  variable during the store, a data race in Go, and those axioms asked only for `isPkgInit` (`notes/specs-only/ledger.md`).
What replaced it: `fixCell`, a `startCell` that also becomes read-only once one of seven packages (`grpcFixers`) is initialized, and `tracingOff` required to enter grpc
(`notes/specs-only/ledger.md`, "grpc's `EnableTracing`"). The seven are packages of client programs, and of programs that never run etcd's `main`. `etcdstart` is not one: the deployed member's
package imports it, so its client constructors take `tracingOff`. The store is proved, at the deployed member too (`Stage1.deployedRun`). The rule is approved (#102, A1) and not landed.

`grpclog`'s logger already has this form (`hookCell`), and `SetLoggerV2` is proved with it.

## 10. Packages left out entirely

`etcdmain`'s Go import closure has 583 packages; that of the deployment's present main has 507. The model initializes 242 packages today and 267 with
`etcdmain`, and loses none. Of the packages it does not initialize, 268 are already in the present main's closure and are not a new omission. **54
are new**, listed below (computed with cgo off; script `/shared/tmp/ps2/realmain/omitted.py`).

**Common argument.** Each initializer below was read. It takes no input except where the table says so, starts no goroutine and does no I/O. So it does the same
thing at every start, and etcd's start in the coverage run executed all of them without a panic. That is a measurement, not a proof. The second
half is that nothing outside the package sees its effect. The last two rows are the exceptions, and are what to review.

| Packages | What the initializer does | Why leaving it out hides no failure |
|---|---|---|
| `client/v3/namespace`, `naming/endpoints` and its `internal`, `proxy/tcpproxy`, `client/pkg/v3/systemd`, `go-systemd/v22/journal`, `x/net/context`, `os/user`, `backoff/v5`, gateway `utilities` and `httprule`, `otel/sdk`, `sdk/instrumentation`, `sdk/trace/internal/env`, `sigs.k8s.io/yaml`, `otlptrace/internal/tracetransform`, `otlptracegrpc`'s `internal`, `counter`, `envconfig`, `observ`, `otlpconfig`, `retry` | nothing, or constant literals | nothing runs |
| `client/v3/ordering`, `client/v3/leasing`, `gorilla/websocket`, `runtime/trace`, `internal/profile`, `otlptrace`, `otlptracegrpc` | `errors.New` or `fmt.Errorf` of constants; `leasing` makes and closes a channel; `websocket` adds a dialer to its own table | cannot fail; only the package's own variables |
| `golang/protobuf/jsonpb`, `logrus`, `google/uuid`, `otel/semconv/v1.40.0`, `otelconv`, `sdk/internal/attrnorm`, `sdk/internal/x`, `otlptracegrpc/internal/x`, `sdk/trace/internal/observ` | maps, `reflect.TypeFor`, attribute sets, `uuid.Must(Parse(constant))`, a logger value | own variables; `Must` on constants, the same at every start |
| `otel/sdk/resource`, `go.yaml.in/yaml/v2` | `regexp.MustCompile` of constants, lookup tables | the same |
| `etcdserverpb/gw`, `v3electionpb/gw`, `v3lockpb/gw`, `proto/otlp/collector/trace/v1`'s gateway part | `runtime.MustPattern(NewPattern(constants))` | the same; the patterns are used only by the gateway, off under `Args` |
| `emptypb`, `fieldmaskpb`, `wrapperspb`, `httpbody`, `errdetails`, `proto/otlp/{common,resource,trace,collector/trace}/v1` | register their descriptors in protobuf's **global** registry | registration panics on a name registered twice. The names are fixed in the binary, so it is the same at every start. No verified code looks these names up |
| **`net/http/pprof`** | reads `GODEBUG` (`httpmuxgo121`) and adds five handlers to `http.DefaultServeMux` | depends on the environment, but only in the pattern's text (`GET ` prefix or not). A second registration of a pattern would panic; no other package registers these. `embed` serves its own mux, and adds pprof's handlers to it only with `--enable-pprof`. Nothing in the deployments serves `DefaultServeMux`: `notes/axiom-review/default-mux/` |
| **`grpc/encoding/gzip`** | registers the `gzip` compressor in grpc's **global** table | cannot panic, but it is visible: the real server then accepts a gzip-compressed request, where the model has no such compressor and would refuse it. The deployment's clients never compress. Safer to include this package (its initializer is five lines) than to argue it away |

Recommendation: include `grpc/encoding/gzip`, leave out the other 53.

(Refused by coordinator-E, #102 8028614146: every initializer Goose can translate is translated. What is left out since, for the whole of
`etcdmain`'s closure, with a reason per item, is `etc/omitted-inits.txt`; `etc/omitted-inits.py --check` compares it with the code.)

(Checked mechanically since, but for two steps: `notes/axiom-review/compressors/`.)

**`grpc/encoding/gzip`, settled by reading (2026-12-24).** In the deployments the compressor is never called in a member running `etcdmain`:

- grpc-go's server looks a compressor up only by a request's `grpc-encoding` header (`server.go`, `processRPC`), and a client sends that header
  only for a call with `UseCompressor` or a connection with `WithCompressor`. No program of the deployments has either. The one use in their Go
  closures is the OTLP exporter's own connection, with compression configured.
- No other process can send it: the network extension's world is closed (`GooseLang/Ext/Net/Impl.lean`, D13: no process outside the deployment
  dials a node's listener). `curl` or a foreign client is outside every theorem.
- The registry's names are also sent, as `grpc-accept-encoding`, with every request of a gRPC **client** in the process. A member is a client
  only through the gateway (`Args` turns it off, `--enable-grpc-gateway=false`), v3 discovery and the `grpc-proxy` command (`Args` asks for
  neither), so a member sends no such header.

**The Kubernetes client machines are different, today.** `examples/k8s/dist` and `examples/k8s/all` have `encoding/gzip` in their Go closure
(`storage/etcd3` → `component-base/tracing` → `otlptracegrpc`). Their real requests carry `grpc-accept-encoding: gzip`; the model's carry no such
header. etcd's server keeps the value in the request's metadata and never reads it (it reads it only in `SetSendCompressor` and
`ClientSupportedCompressors`, which etcd does not call), so no answer differs. It is an omission of the present Kubernetes theorems, not of `etcdmain`'s start.

## 11. Finding 8: the environment (landed here 2026-12-24; Perennial's half is not proposed yet)

**Problem.** `syscall.Environ` returns the package variable `envs`, set at initialization by `runtime_envs`, whose model returns arbitrary strings.
`Getenv`'s model reads the machine's `OsState.env`. In Go both read the same list.

**Minimal program** (runs without a panic in Go; not provable today):

```go
for _, e := range os.Environ() {
	if strings.HasPrefix(e, "ETCD_") { return }
}
if os.Getenv("ETCD_NAME") != "" { panic("unreachable") }
```

**Real program**: etcd's `flags.SetFlagsFromEnv`, which reads `os.Getenv` for each flag and then checks `os.Environ`; and `EtcdMain`'s `etcdEnvSet`.

**Change in this repository** (`fsExt` and its `syscall`):
1. `OsState` holds the launch environment as a list, `environ : List GoString`. `OsState.env` becomes a definition, Go's `copyenv` rule: for a
   non-empty key without `=`, the text after the first `=` of the first entry whose key it is, else `""`. Statements over `st.env` keep their
   text. They range over environments with finitely many entries, which every real one is.
2. One new operation, `EnvAt(i)`: the `i`th entry and whether there is one. `Getenv` is unchanged.
3. `syscall.Environ` gets a Go model over it, as `Getenv` has one over `envGet` (`models/syscall/model.go`): the non-empty entries, in order, later
   duplicates of a key left out, as `copyenv` blanks them. `runtime_envs` stays as it is, so a program with no OS extension still initializes.
4. An example in `examples/osfs/semantics/` beside `env_getenv.go`, with the measurement on configuration C.

**Change in Perennial** (the same general fix): its `syscall` overlay models `Environ` over a primitive `envAt`, by name `ExternalOp "os" "EnvAt"`, as
`Getenv` is modelled over `envGet`. Entry in `notes/perennial-changes.md`.

It is a change to trusted semantics, with no axiom. **Without it**, `EtcdMain` can test each `ETCD_*` name with `os.Getenv`; `verifyEnv`'s own read of
`os.Environ` then needs nothing, since its only effects are log lines and `Fatal`, which exits.

## 12. Temporary omissions

Variables whose initializers run in etcd's `main` and not in the model, and which are to be translated: the lines of class `temporary` in
`etc/omitted-inits.txt`, approved by coordinator-E (#102, 8044798399). An entry goes when its lines go (`etc/omitted-inits.py --check` wants an entry for each such line).

- **T1**: `logDropAttrs` (otel's `sdk/trace`, `span.go:305`) is a function that calls `global.Warn`. Translated code can name a function only
  of a package it imports, and importing `otel/internal/global` runs its initializer. That needs configurations and proofs for: `global` (six
  variables; four are `atomic.Value`s filled by functions of the package, and `globalLogger` calls `stdr.New`), `stdr.New` with
  `logr.New` and `funcr`'s formatter, `otel/log`, `otel/internal/errorhandler`, `auto/sdk` (five variables, two of them functions called).
- **T2**: `acceptHeader`, `contentTypeHeader` (grpc-gateway's `runtime`, `marshaler_registry.go:17-18`) are `http.CanonicalHeaderKey` of a
  constant. The function is `return textproto.CanonicalMIMEHeaderKey(s)`, which is translated and proved. Giving it a body adds a field to
  net/http's `Assumptions`, so the fingerprint of every axiom stated over that class moves (38 of the main trust base, measured 2026-12-24). The patch and the rows are
  prepared, for the next time those axioms are reviewed. A Go model of the two variables would leave the class alone, but goose's `[model]`
  tables do not reach packages in Go's module cache, and an assembled module model would copy the whole `runtime` package.
- **T3**: `typeFieldDesc` (protojson, `encode.go:179`) sets four fields of a new `filedesc.Field`. It needs protobuf's `internal/filedesc`
  imported, whose initializer has 19 variables and an `init` that decodes the editions' defaults.
- **T4**: `prefix` (protobuf's `internal/errors`, `errors.go:26`) picks one of two constants by `detrand.Bool()`. It needs `internal/detrand`,
  whose variable `randSeed` hashes the running binary, read through `os`.

## 13. Coming changes of the workload text (coordinator, 2026-12-24)

Two branches of d4's land before this work and touch the start path (#102, comments 8039758331 and 8040956494). The Go text is
the coordinator's, and is posted for approval again when they are on lean.

- **Quota**: `server.Config` gets a quota (`--quota-backend-bytes`; 0 is etcd's default; at most 8 GiB), so `Args` must pass the flag. In
  Lean (branch `p2-su-args/2026-12-24`), one more setting is:
  - `etcdmain/Defs.lean`: a constructor `quota` of `MainArg`, with its name, text and effect, as `catchUp` has; `ArgLaws.lean`: its case.
    The flag is already registered there (`embed/FlagDefs.lean`, an `Int64Var`); see below for its value's `Set`;
  - `dist/server/MainArgs.lean`: an element of `mainArgs`, best in the unconditional first part (passed always, 0 included): a condition in the
    list doubles the cases of `parsedCfg_mainArgs` and `applyArgs_mainArgs`. One more alternative in `mainArgs_ok`;
  - `embedCfg`: its `QuotaBackendBytes'`.
  - **To prove**: that `int64Value.Set` reads back `strconv.FormatInt`'s text (today's integer flags of `Args` are `uint64`s and `int`s).
- **Graceful stop**: `StopAfter`, a field of the deployment. etcd's main stops only on a signal, so on the `EtcdMain` path nothing can honour it without
  the decision on signals (section 3). Two defined choices until then: the path ignores `StopAfter` (the member keeps running, or crashes), or a member with
  `StopAfter` set always takes `MainLogger`. The first keeps both paths covered for every deployment, and is preferable if nothing waits for the
  member to stop; that is to be checked in d4's text once it is on lean.

## 14. Open obligation: rafthttp's timeouts under the axioms

Coordinator-E, #102 comment 8041764471, a hard condition. Ten axioms (six functions) receive `startCell` of `rafthttp.ConnReadTimeout` and `ConnWriteTimeout`, and are approved
for today's programs, where a call-graph check finds no load and there is no store. etcd's main keeps the variables' addresses in flag values. **Before any
top-level theorem runs etcd's main over these axioms**, settle mechanically the load (`durationValue.String` through `fmt`) and the store
(`durationValue.Set`): show that none of the six functions can format or set main's flag values, or give those values a `startCell` discipline of their own.
The packet that first proves `etcdmain.Main` over the axioms (piece "etcdmain") carries it. Details: `notes/axiom-review/rafthttp-timeouts/`.

## 15. The logger (decided 2026-12-24)

By zeldovich's ruling on printing and logging, the logger etcd's `main` builds is a weak model: `zap.Config.Build` returns `zap.NewNop()`'s logger and no error
(`TrustedCode/go_uber_org/zap.lean`; coordinator-E, #102 8046781140). What it hides: `notes/known-limitations.md`. `zapLoggerOk` and every logging spec stay as they are, so nothing is to
prove at the `Fatal` call sites. **`Args` must keep `--log-level=error`:** at `debug` the model would be wrong about branches of the program. The earlier designs (a real
logger at error or fatal level: branches `p2-su-zap`, `p2-su-zapfatal`) are dropped.

Left: `logutil.CreateDefaultZapLogger`, `embed.Config.setupLogging` and `SetupGlobalLoggers` over this model. `logutil`'s functions but `ConvertToZapLevel` are names only today, so the first two
need lines in `Code/go_etcd_io/etcd/client/pkg/v3/logutil.toml` (not proposed yet).

## 16. Open obligation: the 153 unapproved omissions

Frans approved the `new` lines of `etc/omitted-inits.txt` (#102, 8047631011). The 153 lines that are `OTHER` and `old` (packages whose initializers were already left
out of the deployment's earlier main, `examples/etcd/dist/server`; most say "translation not tried") are **not approved**. **Before any top-level theorem runs etcd's main**, each must be
revisited: its initializer translated, or its line given a reason of an accepted class (`goose`, `large`, `empty`) that was checked. This is a precondition of the final step, beside
section 14's; `grep -c '^OTHER.*| old |' etc/omitted-inits.txt` counts what is left.

A trusted change that enters the closure of `etcd_robust`, `etcd_robust_nocrash` or `k8s_robust` is shown to Frans before it lands. The logger's model (section 15) does, for all three:
the statements reach zap's class, which holds its body, and so do 20, 20 and 21 of their axioms. The one call in their programs' code is `clientv3.New`'s, made only when `Logger` is nil and
`LogConfig` is set; `newClient.spec` requires a `Logger` that is not nil (`clientCfgOk`), so the proofs never use the model.

## 17. Before a top-level theorem runs etcd's main

Everything that was accepted, or left open, only because no top-level theorem runs `etcdmain.Main` today. None of the theorems may run it before every entry is settled; the packet that makes one do so goes through
this list. An entry goes when it is settled, and only then. (`etc/omitted-inits.py --check` wants an entry for each `before-main` line of `etc/omitted-inits.txt`.)

Set by a reviewer:

- **B1**, rafthttp's timeouts (coordinator-E, #102 8041764471; section 14): settle mechanically the load (`durationValue.String` through `fmt`) and the store (`durationValue.Set` through `flag.Value`) of
  `ConnReadTimeout` and `ConnWriteTimeout`, under the ten axioms that receive their cells.
- **B2**, `expvar`'s initializer (coordinator-E, #102 8054344586): it publishes `cmdline` and `memstats` and registers `/debug/vars` on `http.DefaultServeMux`; the model does neither. Today nothing shows it. etcd's main
  serves its own `/debug/vars` on the client port (`embed/etcd.go:770`), which lists every published name, so the model's answer would lack two. Translate the initializer (689 lines of net/http with bodies and a
  specification of the mux), or show that no specification or client says anything of that answer.
- **B3**, `golang.org/x/net/trace`'s initializer (the same comment): it registers two handlers on `http.DefaultServeMux`. etcd's main serves its pages only at log level debug (`embed/etcd.go:741`): show that the level of `Args`
  excludes it, or translate it (1,219 lines).
- **B3b**, a second call of `promhttp.Handler()` in one process, at a member with a separate metrics address (`embed.serveMetrics`, `embed/etcd.go:873`; coordinator-E, #102 8093745918). The axiom `promhttp.Handler.implOk`
  uses up `embed.metricsRights`, so it covers the first call only. Go does not panic at the second. Cover it by a reviewed claim, or show that no covered member has such an address (B7's decision).
- **B4**, the other lines of `etc/omitted-inits.txt` with class `OTHER` and `old` (Frans, #102 8047631011): each translated, or given a reason of an accepted class that was checked.

Waiting for a person's decision:

- **B5**, signals: may one arrive (then all of `Etcd.Close` is to be proved), or is none delivered (then the statement says so)? Section 3.
- **B6**, `NOTIFY_SOCKET`: a trusted model of the send, or `EtcdMain` returns when it is set. Section 4, T5; section 7.
- **B7**, the metrics listener: with it, a failure to open it runs all of `Etcd.Close` on a running member. Sections 1 and 7.
- **B8**, the peer port: `embed` serves it through `timeoutConn` with a read timeout, which does not meet the contract of the `Serve` axiom until the fork changes it
  (`issues/etcd-peer-read-timeout-truncated-header.md`, on the branch of the `Serve` repair).

Missing from the model or the proof:

- **B9**, HTTP/1 clients of the client port: `cmux.HTTP1`'s spec has no proof and covers clients that send the HTTP/2 preface only, and an address has one protocol. A theorem about etcd's main must say that its client
  addresses serve gRPC clients only, or the protocol must cover both.
- **B10**, `grpc.EnableTracing`'s store: proved, at the deployed member too, with the approved rule (#102, A1; not landed): section 9.
- **B11**, `transport.NewTimeoutTransport`'s error must be readable: section 8.
- **B12**, trusted changes not asked for yet: the client's HTTP/2 preface (section 4, T2c), `GOMAXPROCS` and `NumCPU` (T8), and a bound on `runtime.FDLimit`'s result, which `configureClientListeners` subtracts from and
  converts to `int`.
- **B13**, the temporary omissions of section 12.
- **B14**, the coming fields of the deployment, quota and `StopAfter`: section 13.
- **B15**, the five packages with very large tables (`notes/axiom-review/omitted-tables/README.md`): that etcd's main reaches none of their readers rests on conditions 7-10 there, read in the source and in
  `Args`, not checked: no certificate, auto-TLS, discovery, config-file or tracing flag, `http://` client URLs, no subcommand. A change of `Args` must be checked against them. `NO_PROXY` is settled for the etcd and k8s deployments
  and for etcd's main by coordinator-E's answer (#102 8061829508): only trusted functions read the two tables (`etc/global-readers/run-table-readers.sh`); that run too rests on `Args`' flags.
- **B16**, four generated instances proved by `sorry`, which `embed`'s initializer (so `etcdmain`'s) reached: `Int64Counter_typed_pointsto` and `Int64Counter_into_val_typed`, and the same two of
  `Int64UpDownCounter`, of `go.opentelemetry.io/otel/metric`. They say how a value of the type is laid out in memory. The paths: `sdk/trace`'s initializer runs `var _ trace.Tracer = &tracer{}` (`tracer.go:25`), and a `tracer`
  holds an `observ.Tracer`, which has a field of type `Int64UpDownCounter`; `sdk/trace/internal/observ`'s runs `ErrQueueFull = otelconv.SDKProcessorSpanProcessed{}.AttrErrorType(...)`
  (`batch_span_processor.go:29`), and that struct holds an `Int64Counter`. Both types are interfaces with the methods
  `Add(context.Context, int64, ...AddOption)` and `Enabled(context.Context) bool`, and `Code/go_opentelemetry_io/otel/metric.toml` did not import `context`, so goose left them without a definition (an opaque type
  and `sorry -- axiomatized type`). Removal: add `"context"` to that file's `imports`. All eight synchronous instruments and the three callback types get their definitions; five types of the package stay opaque
  (`MeterConfig`, `AddConfig`, `RecordConfig`, `ObserveConfig`, `attrOpt`: a field of `attribute`'s type), and no initializer allocates one. It adds no axiom, model or omission, and needs no change to goose or to a proof written by
  hand. **Done on `p2-su-maininit` as a configuration change that waits for approval** (`/shared/tmp/ps2/p2-su-maininit/request.md`, item 2). The entry goes when that commit lands and
  `#print axioms etcdmain.wp_initialize'` shows no `sorryAx`.

## The client port (tried in Lean, 2026-12-24)

`StartEtcd` serves gRPC and HTTP on one client address, split by cmux. Tried in scratch with the statements of cmux's `Match`, `Serve` and `HTTP2`,
`lisServe`, `grpcServeTokLis` and `http.ServerServe_specOfP` of `p2-su-serve-fix`:

- **gRPC's side composes**: the listener of `Match(HTTP2())` gives `grpcServeTok` at the address's gRPC protocol, with no law about the clients.
- **HTTP's side cannot have an empty protocol.** `ServerServe_specOfP` asks `P.namesOnlyOk`, which makes the protocol admit every plain request that only
  names a resource, `GET /` among them. So the handlers of the client port do need a proof (`handlerOk`), even where no request can come.
- **It composes at another address**: a listener that delivers no connection is a listener of any protocol. So the HTTP server can be served at the plain
  protocol of an unused address, once its handlers are proved to answer every such request.
- **Missing law**: a gRPC client's first bytes are the HTTP/2 preface, `∀ cn W, grpcCliPI Svc cn W ⊢ ⌜cmux.prefaceOk W⌝`. With it `Match(HTTP1())` gets no
  connection. The existing `grpcCliPI_preface` is the converse. `cmux.HTTP1`'s spec is proved (2026-12-25, `p2-su-http1`), over `bytes.IndexByte`'s and pending a configuration approval.
- An alternative is to change the axiom: a case for a listener that delivers no connection, with no protocol and no handler. It is then a trusted statement
  about `(*http.Server).Serve` alone, and the handlers need no proof.

## StartEtcd's open laws (2026-12-25)

`embed.StartEtcd` and `etcdmain.startEtcd` are proved over the hypotheses of `etcdmain/StartEtcdLinked.lean`. The proof is for a configuration with no metrics URL
(`startMore.metrics`; the piece P12 is absent). Each hypothesis, and what would prove it:

| Hypothesis | What would prove it |
|---|---|
| `configurePeerListeners.law` | proved, for one peer URL (`embed.configurePeerListeners.wp_linked`) |
| `Etcd.servePeers.law` | P8: proved, for one peer URL (`embed.Etcd.servePeers.wp_linked`, `Stage1.newPeerHandler_linked`); its post says nothing of the new `close` |
| `Etcd.serveClients.law` | P9 to P11: proved at a member (`embed.Etcd.serveClients.wp_linked`, `Stage1.serveClients_linked`) over `embed.ServeClientsLaws`; the keepalive option is proved (`Stage1.serveClients_linkedKeepalive`) |
| `runtime.GOMAXPROCS.law`, `runtime.NumCPU.law` | a trusted statement or a Go model in Perennial: some integer comes back |
| `time.ParseDuration.spec` | Perennial has the name only |
| `transport.NewTimeoutTransport.specReadable` (from the member's `NewServer`) | its body translated, or a sharper form of its axiom |

`Etcd.Close.lawEarly` was in this table. It is proved, as `embed.Etcd.Close.specEarly` (2026-12-25, section "`Close` on a serving member").

**`FDLimit` (branch `p2-su-batch`, a proposal until approved).** `configureClientListeners` passes `limit - 150` to `netutil.LimitListener`, which makes a channel with
that capacity. The proof needs a limit below 2^32 + 150. The trusted model of `FDLimit` now returns a limit below 2^31, so `runtime.FDLimit.lawBound` is proved. **The
model has no run with a larger limit**, so a theorem about a program that calls `FDLimit` says nothing of one. That includes `etcd_robust`, `etcd_robust_nocrash` and
`k8s_robust`: each member runs `monitorFileDescriptor`. On Linux the limit is at most 2147483584: `setrlimit` refuses a hard limit above `fs.nr_open` (`kernel/sys.c`,
`do_prlimit`), whose greatest value is `INT_MAX` rounded down to a multiple of 64 (`fs/file.c`, `sysctl_nr_open_max`).

**Also in that branch**: `GitSHA` is in the `version` package's fact, so `print` takes no law of it; and the configuration lines that P3, P5, P9 to P11 and P14 need.

**`RegisterInterruptHandler`** is proved (`Proof/go_etcd_io/etcd/pkg/v3/osutil/Base.lean`). `osutil`'s package fact owns the list of handlers and both mutexes. For each
handler it holds the right to call it once; whoever takes `interruptExitMu`, which is never unlocked, may take these rights (`handlers_take`). What a handler's right asks
depends on `signalArrives`, which is `False` as long as `signal.Notify`'s axiom says that no signal comes. Under option A of section 3 it becomes `True`, and
`startEtcd` then has to prove that `Etcd.Close` may run once.

## The member that `StartEtcd` starts (2026-12-25)

`memberStart.law`, `hStart`, `hEr` and `hW` are proved for a member of the crash theorems' deployment: `Stage1.memberStart_linked` and `Stage1.serverStart_linked`
(`dist/crash/m1/MemberStartLinked.lean`), `embed.errReadable_ne_nil`, `etcdmain.serving_runs` and `etcdmain.serving_memberID` (`dist/crash/robust/MemberStart.lean`).
`W` is chosen by whoever proves `servePeers` and `serveClients`; `serverRuns` is persistent, so both can keep it.

**The data directory and a crash.** `startEtcd` lists the data directory before the ghost boot can run. `DataDirBridge`'s wand alone lends the directory's whole claim, and
a crash meanwhile would leave the crash invariant without it. So half of the claim is lent, with the member's slot still in its state from before the boot
(`crash/robust/DirLend.lean`, `crash/m1/DataDirLend.lean`, `crash/m1/MemberDirLendLinked.lean`):

- `memberGenL_start`: the generation's start gives the slot and the lent directory;
- `memberGenL_boot`: `memberStart.law` returns the directory at the first step of `NewServer`, and the boot runs there;
- `memberGenL_crash`: a crash while it is lent gives the next generation its slot.

**The facts the member needs** (`Robust.memberFm` and the theorem's hypotheses), and who gives them:

| Fact | Given by |
|---|---|
| `configRepr`, `memberDistFacts`, `clusterFacts`, the lower bound on the log, `authExpiryCap`, the right to revoke | the crash theorem's allocation, as for today's program (`crash/robust/ThmA.lean`) |
| `osSharedInv` and the lent directory | the generation's start, `memberGenL_start`, which `Stage1.etcdMain_linked` calls. `ThmA`, for today's program, still allocates the slot without lending |
| `threadTok`, the bounds on threads and receipts | the boot and adequacy |
| `EtcdVerifyOff` | the environment premise (`etcdVerifyOff_of_env`) |
| ten later credits | `startEtcd`'s own steps before it calls `embed.StartEtcd` (`startEtcd.wp_proof`), through `memberStart.law`'s premise |
| `http.noProxyEnv` | the wrapper that calls etcd's main: `server.EtcdMain` returns if `proxyEnvSet()`, as `MainLogger` does (branch p2-realmain, `etcdmain.go`, `func EtcdMain`), so no premise is needed. Until the Go change is here, a named row: `Stage1.wrapperGives` |
| `isPkgInit dist.server`, no variable `ETCD_*` | the same wrapper, which is in that package and returns if `etcdEnvSet()`; in `Stage1.wrapperGives` too |
| the cluster's text is not `Validate`'s default | proved from `WellFormed` (`clusterText_ne_default`) |

## etcd's `main` at the deployment's member (2026-12-25)

`Stage1.etcdMain_linked` (`dist/crash/m1/EtcdMainLinked.lean`) joins the pieces: from the member's crash invariant, `etcdmain.Main(args)` is safe and never returns, and a crash
at any time leaves the next generation's crash invariant. `args` is the program's name and the text of `server.Args`, without a metrics address
(`Stage1.memberFlags`). `Main`'s own body is proved (`etcdmain.Main.spec`): on amd64 `checkSupportArch` only makes a logger, and an argument `--name=value` is no subcommand, so
cobra's `rootCmd` does not run. That the flags meet `startEtcd`'s conditions is proved from `WellFormed` (`memberArgs_startMore`, `dist/crash/robust/StartMore.lean`).

**Its rows can be had together at a deployed member, but for the rows that `Stage1.mainNamed` names** (`EtcdMainStartLinked.lean`; "Can the start's statements be met?", below). The package state says
that no package of `grpcFixers` is initialized, for the store `grpc.EnableTracing = false`, and none is imported by `examples/etcd/dist/server` or `etcdmain` (section 9).
The Go hypotheses left are the fields of `etcdmain.MainLaws`.

The theorem is for any KV floor `g` of the member and any service table that the member serves (`Stage1.ServedAs`, `ServedTablesLinked.lean`).
`Stage1.etcdMain_plain`, `_maint` and `_snapshot` are its instances at the classes of deployment below. Not joined yet to the crash boot: next section.

## Joining etcd's `main` to the crash boot: the classes and the rows (2026-12-25)

**What each class gives the member.** `c` is the cluster's names, `mid` the member's id, `kf` the members' KV floors. In all, the client address is `m.client`.

| Class (who builds it) | Auth | Floor `g` | Table at the client address | Beside (`df`) |
|---|---|---|---|---|
| no maintenance, moveLeader or health client (`clusterStartDCC_R_lx`; `etcd_robust` with `NoMaint`, k8s) | on or off | `none` | `etcdSvcW (c.view auth) none mid` | none |
| with one of them (`etcdBootC_maint`), or with the read proxy (`bootWithReadProxy`) | off | `kf mid`, made by `kvFloorsFresh_alloc` | `etcdSvcMaintW c.view none mid (hashAnswerOk ..) (kvFloorSeen (kf mid))` | `liveDfAt` |
| direct maintenance clients (`etcd_robust_clientList`) | off | `none` (`noFloor`) | the same, at a floor nobody has seen | `liveDfAt` |
| backup client (`clusterStartDCC_maint_snapshot`; no theorem about a whole run uses it yet) | off, one voter | `kf mid` | `snapshotSvc kf c mid digest`: the same and `Maintenance/Snapshot` | `backupAt` |

Every class also has the fact of the member's health address (`withHealth`, `healthAddrAt`): a plain HTTP protocol with no floor, and one that promises the floor with one.
It is an address of its own, not the client address.

**The rows of `Stage1.etcdMain.law`, at the place where `ThmA` runs `MainLogger`** (`member_crash_boot_R_any_at_input`):

| Row | There? |
|---|---|
| `memberGenR` | **at the boot only**: `ThmA` puts it in the generation's invariant before the program's first step (see below) |
| `memberDistFacts`, `monoListLbOwn high`, `authExpiryCap`, `spenderRun`, `startBoth g` | yes (the row `Rg`) |
| the client address at the table (`grpcAddrAt`) | yes, from `memberDistFacts`' address fact, in all four classes |
| `configRepr`, `threadTok` | yes |
| `ownInitLb` | yes, but `ThmA` turns it into `startOver` first; `etcdMain` needs it before that. Its table must say that no package of `grpcFixers` is initialized, which is false at the member (section 9) |
| `embed.metricsRights` | the rights are allocated at the start (`Stage1.regKeys_allocPromhttp`), but prometheus's fact at their registry name is missing (below). `server.regQs` grows once the program imports `etcdmain`; the check of distinct names is then redone |
| `isPkgInit etcdmain` | missing until the program imports `etcdmain`. Its initializer's proof had the hypothesis `netutil.GetDefaultHost.spec` until 2026-12-26 |
| `argsSl`, the arguments' slice | missing: the wrapper's `Args` makes it |
| `wrapperGives`: `noProxyEnv`, no variable `ETCD_*` | missing: the wrapper's two checks. (`isPkgInit dist.server` is there.) `ThmA` knows only that `ETCD_VERIFY` and `GRPC_BINARY_LOG_FILTER` are empty |
| `DefaultLogLevel` read-only | given since `p2-su-loglevel/2026-12-25`: `logutil`'s package fact has it at `"info"` (`etcdmain.level_row`) |
| `lisAddrProto` at grpc's protocols | given since `p2-su-listenrev/2026-12-25` (approved, #102 8088818225): the client address gives it (`grpcAddrAt_lisAddrProto`) |
| the hypotheses `MainPremises`, `ServedAs` | yes for the callers of `ThmA` (`liveLaws` and `specAtMember_*` take the same facts); `ThmA` itself is over an abstract member disk, `etcdMain` over `Stage1.memberI` |
| the hypotheses `MainLaws` | missing: five ("The hypotheses left") |

That the rows marked "yes" from `memberDistFacts` to `startBoth` follow from the crash boot's invariant `memberPcViewAt`, at any floor, was checked in Lean, and the address rows in each
class (a scratch file, not in the repository).

**The theorem is cut in two for the join** (`EtcdMainLinked.lean`). The crash boot wants the crash part before the program's first step, but the package facts
and the arguments exist only later.

- `Stage1.etcdMain_boot`: `memberGenR` alone gives, after an update, `Stage1.mainBooted` (what the run needs of it) and `Stage1.mainCrash` (the crash part).
- `Stage1.etcdMain_run`: `mainBooted` and the other rows give the run.
- `Stage1.etcdMain_linked` is the composition, its statement unchanged.

The run part, the composition and its three instances take `MainLaws`, laws with no proof. The boot part takes none.

**What moves in `ThmA`'s proof** (`member_crash_boot_R_any_at_input`), for the join:

1. The allocation of the generation's slot (`inv_alloc Robust.memberRobustN`) is replaced by `Stage1.etcdMain_boot`. `mainCrash` goes to the crash handler, `mainBooted` into the row `Rg`.
2. `regKeys_alloc server.regQs` is replaced by `Stage1.regKeys_allocPromhttp`, and `server.wp_initialize'` by its `_first` form, from the empty package state.
3. `startOver_intro`, after `server.wp_initialize'`, goes away. `Rg` has `ownInitLb server.getIsPkgInit ∅` in place of `startOver`. `main` needs the package state: it sets grpc's
   logger and borrows `rafthttp`'s two timeouts, both by the holder of the state only. It ends the start itself. Nothing between that step and `MainLogger`'s call uses `startOver`.
4. The configuration at the call has the client plan's auth mode. `ThmA` already has `configRepr` for the one with `d`'s, and the flags are the same (`Stage1.memberFlags_auth`).

The theorem's statement does not need to change for these. But it is over any interface `I`, and the two parts are at `Stage1.memberI`. So the join is a theorem at `memberI` beside it, or
`ThmA` gets the lent directory and the run as hypotheses. The conclusions of the theorems above it (`clusterStartDCC_*`) stay.

**Where `metricsRights` comes from** (a gap until 2026-12-25). `regKeys_allocPromhttp` gives the rights at the run's registry name, and `metricsRights_of_reg` also needs
prometheus's fact at that name. `isPkgInit etcdmain` has it only at some name (`isPkgInitSome`), and `wp_initialize'` promises no more, because it also covers a package that was
initialized before. At the program's start nothing is initialized, so a theorem beside it can say more: `dist.server.wp_initialize'_first` (`dist/server/InitPromLinked.lean`) returns
prometheus's fact at the run's name. It follows the imports that run first: `dist.server`, `etcdstart`, `v3rpc`, which imports prometheus. `v3rpc`'s step is the generated
`wp_initialize'_ran`. No statement of a `wp_initialize'` or of a package fact changed. `Stage1.wrapperInit_metricsRights` then gives `embed.metricsRights` for `dist.server`'s initializer
followed by `etcdmain`'s. In the real program `etcdmain`'s runs inside `dist.server`'s, and `etcdstart`'s is no longer the first import to run: `InitPromLinked.lean` has to be redone for the
new order (next section). A later change of the two packages' imports has to be made there by hand too.

**On the crash side** nothing is missing: `ThmA` keeps the floors' stop rights and `spenderRest`'s outside, and gives the handler what `memberGenL_crash` takes.

**Health addresses.** `Member.health` becomes `--listen-metrics-urls`, which `Stage1.memberFlags` leaves out (`startMore.metrics`). A deployment with health clients
lacks: `embed`'s `serveMetrics` with an address, whose mux also has `/metrics`; the right to listen there (`healthAddrAt`); and the
claim of the KV floor **before** the member is ready, because its health answers promise the floor (`memberHealth_floor`). `clientMember_of_memberUp` claims
it only at readiness, so `Stage1.clientFrom` would take `startClaimed` in place of `startBoth`. The health endpoints of the client port promise no floor. So a health deployment is
in the second class, but `etcdMain_maint` does not cover a member started with that flag.

One way around is a wrapper that does not pass the flag. `etcdMain_maint` then covers the member (once it is meaningful, see above), and the health client's specifications allow it to get no answer. What is lost is any
check of the health address on the boots that run etcd's `main`. The wrapper chooses at random at every boot between `MainLogger` and etcd's `main` (`MainDeploymentLogger` on branch
`p2-realmain`), and a member that boots by `MainLogger` still serves the address and is still checked. Whether that is acceptable is a person's decision.

## The program with etcd's `main` in it: measured, and the plan (2026-12-25)

The wrapper of branch `p2-realmain` (`2a6decb1ea2`, not approved: `Args`, `etcdEnvSet`, `EtcdMain`, and `MainDeploymentLogger`'s random choice between `MainLogger` and `EtcdMain`) was
translated and the whole tree built around it, on top of `d597963b018`. Two theorems were replaced by temporary axioms to measure the rest, `netutil.GetDefaultHost.spec` and the proof of
`MainDeploymentLogger`, whose body changed. Nothing of the measurement is committed.

**What the import of `etcdmain` changes.**

- Configuration: nothing. No new TOML line, no `sorry` in the translation; only `dist/server`'s two files change.
- No other package's fact changes. `dist.server`'s stays `True` and its imports, but is stated at `HasLC.hasLC` only, as `etcdmain`'s is.
- `PkgTable`: 245 packages become 333, none goes. `server.regQs`: 15 entries become 16, equal to `etcdmain`'s; `server_regQsOk` still holds.
- `server.wp_initialize'` and its two variants get the premise `netutil.GetDefaultHost.spec` (`embed`'s `init` calls it). It must not reach a top-level statement: T4, an axiom (+1) or a Go model (0).
  Since 2026-12-26 it is no premise: the axiom `netutil.GetDefaultHost.implOk` (2026-12-26, `p2-su-gdh`; waits for E on its assumption, the netlink replies are the kernel's).
  Its users are `AdequacyMember`, `BootBad`, `bootonly/BootOnlyRobust` (twice) and `ThmA`.
- `InitPromLinked.lean`: the imports run in the order `storage/wal`, `features`, `etcdhttp`, `etcdserver`, `config`, `featuregate`, `types`, `zap`, `primitive`, `net/http`, `net`,
  `etcdstart`, `deployment`, `etcdmain`, `time`, `strings`, `strconv`, `os`. The proof regenerated for this order builds.
- Trust base: no existing axiom changes or goes. New: `GetDefaultHost` (above) and the opaque `os.signal.Notify.impl`, which etcd's signal handling uses.
- `etc/omitted-inits.py` takes `dist/server` as the earlier main (`OLD_MAIN`), which then contains etcd's main: 79 lines of its list no longer agree. Smallest change, tried without keeping it (334 items, 0 problems, the list unchanged): keep `dist/server` as the reference, and leave out its import of
  `etcdmain` when the closures of the earlier main are computed, on the Go side and on the Lean side.

**The proof, in order.**

Steps 1 to 3 are proved on branch `p2-su-wrapper/2026-12-25`, which has the Go of `p2-realmain` as a proposal: `server.Args.spec` for a member with no health address
(`Args.specHealth` is the other case, not proved), `etcdEnvSet.spec`, `EtcdMain.spec` over `mainRuns`, and `mainRuns_of_Main` from `etcdmain.Main.spec`. A check of `NOTIFY_SOCKET` would be
one conjunct of `mainEnvOk` (`dist/server/MainEnv.lean`) and one case in `EtcdMain.wp_proof`. On that branch `MainDeploymentRun` and `BootBad` do not build, nor what imports them.

1. `Args(c)` is the text of `etcdmain.mainArgs c ps`. `time.Duration.String` must be known to return `time.durationText` of a duration that is not negative.
2. `etcdEnvSet`: a loop over `os.Environ`. When it returns false, every variable `ETCD_*` reads empty (`envOf_mem_envList`).
3. `EtcdMain`: returns only when one of the three checks fails, because `etcdmain.Main` does not return.
4. The random choice in `MainDeploymentLogger`: a case split, with a hypothesis for the call of `EtcdMain` beside the one for `MainLogger`.
5. The package state: `EtcdMain` needs `ownInitLb`, which `ThmA` gives up (`startOver`) before the call. The specs of `MainDeployment` and `MainDeploymentLogger` take it, and the branch of
   `MainLogger` gives it up itself.
6. The crash invariant: a member may crash under one path and recover under the other, so both are at `Stage1.memberI`. `ThmA` is over any interface, so the join is a theorem at `memberI`,
   or `ThmA` takes the boot and the run as hypotheses.

Steps 4 to 6 needed the decision about `EnableTracing` (#102, A1: approved, not landed). With it `etcdstart` does not fix the variable, so the member keeps the package state that `etcdmain.Main`'s store
needs, and the branch of `MainLogger` has `tracingOff` from `startOver`.

**The premises of `Stage1.etcdMain_run`, and what `ThmA` has at the call.**

| Premise | At that point |
|---|---|
| `mainBooted` | from `Stage1.etcdMain_boot`, in place of the slot's `inv_alloc`; `mainCrash` goes to the crash handler |
| `wrapperGives` | from the wrapper's checks (`proxyEnvSet`, `etcdEnvSet`) |
| `isPkgInit etcdmain` | from `isPkgInit server` |
| `ownInitLb` | there, before `startOver` (step 5) |
| `threadTok`, `configRepr` (at the client plan's auth mode, `Stage1.memberFlags_auth`) | there |
| `DefaultLogLevel` read-only | given: a conjunct of `logutil`'s package fact (approved, #102, comment 8083570616) |
| `argsSl` | from `Args` (step 1) |
| `memberDistFacts`, `monoListLbOwn high`, `authExpiryCap`, `spenderRun`, `startBoth g` | there (the row `Rg`) |
| `lisAddrProto` at grpc's protocols | given since `p2-su-listenrev/2026-12-25` (approved, #102 8088818225): the client address gives it (`grpcAddrAt_lisAddrProto`) |
| `grpcAddrAt` at the client address | from `memberDistFacts` |
| `embed.metricsRights` | `Stage1.regKeys_allocPromhttp` and `server.wp_initialize'_first`, in place of `regKeys_alloc` and `wp_initialize'` |
| `MainPremises`: `wf`, `steps`, `env`, `fips`, `mux`; `hL`, `threadBound` | hypotheses of `ThmA` |
| `MainPremises`: `cret`, `mode`, `leasePrefix`, `start` | hypotheses of `ThmA`'s callers, as for `liveLaws` |
| `ServedAs` | `Stage1.servedAs_plain`, `_maint` or `_snapshot`, by class |
| `MainLaws` | five missing: `handleInterrupts`, `notifySystemd`, `gomaxprocs`, `numCPU`, `compact`. (`timeoutTransport` and `serveClients` are linked to axioms, approved on #102. `urlsString` is proved (approved, #102 8093745918). `sprintfEnabled` is gone with etcd's changed log line: `p2-su-gatelog/2026-12-25`, proposed, not approved) |

**What differs with the choices that are open.**

| Choice | If yes | If no |
|---|---|---|
| `Args` passes `--listen-metrics-urls` (the Go does when `Health` is set) | a health deployment needs `serveMetrics`, the right to listen at the health address, the floor claimed before readiness, and the full `Etcd.Close`. Until then only `Health = ""` is covered | `etcdMain_maint` covers it, with no check of the health address on the boots that run etcd's `main` |
| the wrapper returns when `NOTIFY_SOCKET` is set | one check more in `EtcdMain`, one conjunct more in `wrapperGives`; `notifySystemd` can be proved | a trusted model of the send (+1) |
| signals may arrive | an extension, and the full `Etcd.Close` with `EtcdServer.Stop` | a small proof of `HandleInterrupts`; the assumption is written down |

## What `serveCtx.serve` builds before it serves (2026-12-25, P9 to P11)

Proved and linked (`v3client/Link.lean`, `embed/Link.lean`): `v3client.New` with all it calls, `RegisterElectionServer`, `RegisterLockServer`,
`serveCtx.createMux` and `createAccessController`. `NewElectionServer` and `NewLockServer` take any client, so they apply to `New`'s.

**The in-process client is described weakly.** `v3client.inProcClient` says what each API object is and what it is built over: the adapter, the server. It does not say what
a call through it does, so it is not `lockClientOk`, which the lock and election handlers need. That is enough as long as no program of the deployment calls these services.

**grpc's service table needs nothing for the lock and election services.** `grpcServes` asks for a handler's specification only at the names the table has. The deployment's
table `etcdSvcW` has none of their seven methods, so the right to serve what `v3rpc.Server` registered gives the right to serve all
(`grpcServes_lockElection`, `dist/LockElectionServices.lean`; in general `grpcServes_append`). `Cluster`, health and, with auth off, `Auth` are already registered with no
entry. No program of the deployment can call a method that has no entry; the theorem says nothing of a client outside the deployment. The table's own entries are unchanged.

**Missing for the HTTP server:**

- `configureHTTPServer` and `&http.Server{...}`: `http.Server` is an opaque type here, because `Code/net/http.toml` does not import `log` (its field `ErrorLog`).
  Branch `p2-su-serve-fix` has the line, not approved.
- `httpSrvCfgOk` asks that the error log discards. Perennial's `log.New.spec` does not say so of `log.New(io.Discard, ...)`: its post hides `isDiscard`.

`serve` has to give `createMux` an empty map of user handlers (`cfg.UserHandlers` empty, no profiler, no debug log level), no gateway, and a handler that is not a nil `HandlerFunc`.

## `Close` on a serving member (2026-12-25, p2-su-close: a map, no proof started)

**What is proved**: `embed.Etcd.Close.specEarly`, for the call by `StartEtcd`'s deferred function when there is no server yet. It is linked, so
neither `StartEtcd` nor `etcdMain_linked` assumes anything about it. The states it covers:

| What failed | `Peers` | `sctxs` | `Clients` | `Server`, `errc` |
|---|---|---|---|---|
| a peer listener | nil (`configurePeerListeners` returns nil) | nil | nil | nil |
| the client listener | open, `close` a function or nil | nil | nil | nil |
| `PeerURLsMapAndToken`, `parseCompactionRetention`, `NewServer` | the same | one, `serversC` closed by the deferred function | open | nil |

Its premise is that `ETCD_VERIFY` is unset (`etcdVerifyUnset`). `Close` ends with `verify.MustVerifyIfEnabled`. With `ETCD_VERIFY=all` or `storage_wal`
it opens the data directory's database, and it may exit or panic. `etcdMain_linked` takes the fact from the environment it already assumes.

**Who would call the full form**: the deferred function when `serveMetrics` fails, and the signal handler. Under today's restrictions (no metrics address,
no signal) nobody does.

The steps, in Go's order (`server/embed/etcd.go`, `Close` and `stopServers`):

| # | Step | Have | Missing | Waits for |
|---|---|---|---|---|
| 1 | the log fields, `GetLogger`, `Info` | proved in the early form. `GetLogger.spec` reads the logger once the `Etcd` is shared | nothing | |
| 2 | `closeOnce`: close `stopc` | `embed.isStopc`; the `Once` rule, as in the early form | the right to close `stopc` is not kept: `etcdShared_init` puts the channel in `isStopc` and gives nothing back for it. The spec of `StartEtcd` must return it | |
| 3 | `timeout = e.Server.Cfg.ReqTimeout()` | `srvCfgIs` | reading `Cfg` from a running server | |
| 4 | for each `sctx`: receive from `serversC` until it is closed | `isNoServers`, for a channel nothing was sent on | a protocol for `serversC`: `serve` sends at most one `servers` for our one insecure address, with the right to stop both servers, then closes it | P11 (`serveCtx.serve`) |
| 4a | `ss.http.Shutdown(ctx)` | nothing: the server is given up to the `Serve` axiom | a trusted spec of `(*http.Server).Shutdown`, and a `Serve` axiom that leaves the caller a right to shut down. It closes cmux's listener, so `m.Serve` and then `serve` can return | the `Serve` axioms (T2a) |
| 4b | goroutine: `ss.grpc.GracefulStop()`; at the timeout `ss.grpc.Stop()`, then wait for the goroutine | a draft for `GracefulStop`, not asserted (`Spec/.../dist/GracefulStopDist.lean`), and the spec plan's two specs | trusted specs of both, sound when called together. `Stop` does not wait for the handlers, so after a timeout it cannot give back what they hold | T2b, a review |
| 4c | `ss.secure && ss.http != nil`: `Stop` only | | not reached: no TLS in `Args` | |
| 5 | `sctx.cancel()` | proved in the early form (`cancelOk`, any number of calls) | keeping it from `serveClients` to `Close` | |
| 6 | `e.Clients[i].Close()` | `lisClosable`, any number of calls | the same | |
| 7 | `metricsListeners[i].Close()` | `lisClosable`, once the listener is made; `http.Serve`'s axiom allows another thread to close it (`Proof/net/ListenerServe.lean`) | `createMetricsListener`, `serveMetrics` past its empty case | whether `Args` has a metrics address (P12) |
| 8 | `tracingExporterShutdown` | nil: no tracing (`startCfgOk.noTracing`) | nothing | |
| 9 | `e.Server.Stop()` | `EtcdServer.Stop.spec`, proved and linked, with authentication off. One call. It takes `srvStopRightG` and all the store's readers (`srvStopReq`) | the stop of a member **that served**: gRPC handlers, and the peer handlers, which still run at this step, hold readers. After it the backend is closed under a peer request that is still running (`issues/etcd-read-after-backend-close-panic.md`) | d4's stop work: branch `d4-stop-m2/2026-12-24` allows authentication on, but stops a member before it serves only; the etcd fork's fix (`683d2a83b`, waits for Upamanyu) |
| 10 | for each peer: `close(ctx)`, which is `srv.Shutdown(ctx)`, then `m.Close()` | `cMux.Close` proved; nil and "returns" cases in the early form (`closeFnOk`) | `Shutdown`, as in 4a. `servePeers`' post must give `closeFnOk` of the new closure | P8, T2a |
| 11 | `e.wg.Wait()` | `embed.ownHandlers_Wait`: gives the whole right to send on `errc` | `Close` must receive `ownHandlers`. `StartEtcd` keeps it to itself today | |
| 12 | `close(e.errc)` | `embed.errc_close_au`. Used once: a second `Close` panics (`nonissues/etcd-embed-close-twice.md`) | nothing | |
| 13 | deferred: `Info`, `MustVerifyIfEnabled`, `Sync` | proved in the early form | nothing | |

**What only partial correctness hides**: steps 4 and 11 wait for goroutines. The proof does not show that they end. By reading, step 4 waits as long as the
member is not ready, because `serve` waits for `ReadyNotify` or `StoppingNotify` before it sends, and the server is stopped only at step 9. etcd's main
installs its signal handler after `startEtcd` has returned, so after that wait. A program that embeds etcd can meet it.

**By caller**:

- *`serveMetrics` fails*: the deferred function first calls `sctx.close()`, while `serve` may still send: the panic of
  `issues/etcd-embed-metrics-listen-send-on-closed.md`. No spec of `Close` can hide it. The fork needs the fix (metrics before clients) first.
- *a signal*: `StartEtcd` succeeded, so step 4 finds servers. Whether signals are modelled is open (section 3). If they are, `startEtcd` must hand the
  right to one `Close` to `RegisterInterruptHandler`.

**Shape of the statement**: `Close` takes one exclusive resource, `embed.ownEtcdServing`, that `StartEtcd` returns: the rights of steps 2, 5, 6, 9, 11, and,
through the channel of step 4, those of 4a and 4b. Then `Close` is called at most once, which steps 9 and 12 need.

**What could start now, without a decision**: steps 2 and 11 (`StartEtcd`'s post keeps `ownHandlers` and the right to close `stopc`) and the protocol of
`serversC` over an abstract right to stop. The rest waits, in this order: the `Serve` axioms' form; the metrics and signal decisions; d4's stop of a
member that served, with the fork fix.

## Can the start's statements be met? (2026-12-25, p2-su-audit)

After `ownRaftTimeouts` (a precondition of `Main` that contradicted `rafthttp`'s package fact), an audit of every statement of the start-up work, at 1dd150d2332 and then with p2-su-peers. Two questions:
can the premises of a statement hold together, and is a law that is taken as a hypothesis true? Found: **one false law, `etcdmain.storeTracing.law` (proved since, with #102's rule for the variable (A1), below), and one false hypothesis,
of `etcdmain.initMain.wp_of`** (repaired). No other empty statement.

**Checks that run with the build** (a row added to a precondition breaks them until it is derived, or named with its reason; with `ownRaftTimeouts` put back, each fails):
- `etcdmain.initStart.wp_of` and `etcdmain.initMain.wp_of` (`etcdmain/MainStartLinked.lean`): after `etcdmain`'s initializer, `startEtcdOrProxyV2(args)` and `Main(args)`, by their own specs.
- `Stage1.mainRows_of_boot` (`crash/m1/EtcdMainStartLinked.lean`): the preconditions of `Stage1.etcdMain_boot` and `Stage1.etcdMain_run`, one derivation from the crash boot's invariant and
  what the initializers leave. `Stage1.initsGive_of_inits`: the initializers leave that, at a deployed member's state.
- `Stage1.deployedRun` (same file): these together, the crash boot, `dist.server`'s initializer, `etcdmain`'s, then `Main`. `Stage1.deployedMain.wp_of` and `Stage1.deployedStart.wp_of`:
  `Main.spec` and `startEtcdOrProxyV2.spec` at the same state.
- `crash/m1/EtcdMainLawsLinked.lean`: the premises of each law, at the same state (below). With an ownership of `grpc.EnableTracing` added to a law, its check fails.

They are not full checks, because some rows are named there and not derived:

| Named row | Who would give it | State |
|---|---|---|
| no proxy variable, no variable `ETCD_*` | the wrapper's check | a program to write; an empty environment meets it |
| the arguments' slice | the wrapper | a program to write |
| `configRepr` | `server.ConfigOf`'s spec | proved for today's program |
| `lisAddrProto` at grpc's protocols | the client address (`grpcAddrAt`) | given since `p2-su-listenrev/2026-12-25` (approved, #102 8088818225): the client address gives it (`grpcAddrAt_lisAddrProto`) |
| `netutil.GetDefaultHost.spec` | the axiom `netutil.GetDefaultHost.implOk` (2026-12-26, `p2-su-gdh`; waits for E on its assumption, the netlink replies are the kernel's) | no premise any more |

### The statements

"Derived": from the crash boot and the initializers in Lean, but for the named rows. "On the path": the statement is applied inside the proof of `Stage1.etcdMain_run` (found by a search of the
constants that the proof uses), so its precondition is proved there from resources that are derived. This argument needs that no law before it in the proof has a contradictory
postcondition.

| Statement | Precondition | How |
|---|---|---|
| `Stage1.etcdMain_boot` | derived | `Stage1.mainRows_of_boot`; no named row |
| `Stage1.etcdMain_run` | derived but for the named rows | `Stage1.mainRows_of_boot`. Its hypothesis `MainLaws` is five laws; three are about functions with no body in the model ("The hypotheses left", below) |
| `MainPremises`, `Stage1.mainBooted` | `mainBooted`: derived; `MainPremises`: read only | the premises are those of the landed crash theorems, taken together there |
| `ServedAs` | derived | `Stage1.servedAs_plain`, `servedAs_maint`, `servedAs_snapshot` |
| `wrapperGives` | named | the environment row above |
| `Main.spec`, `startEtcdOrProxyV2.spec` | derived | `initMain.wp_of`, `initStart.wp_of`; the pure premises by `mainArgs_startPremises` |
| `newConfig`, `AddFlags`, `configFromCmdLine`, `config.parse`, `SetupGlobalLoggers` | derived | on the path. `raftTimeouts` are two `startCell`s and share the package state |
| `startEtcd.spec`, `StartEtcd.spec`, `memberStart.law`, `afterStart.law` | derived | on the path. `main` ends the start itself (`startOver`) and gives the package state up for it: no statement has both |
| `serveClients`, `servePeers`, `configurePeerListeners`, `configureClientListeners`, `serve`, `newServeCtx` | derived | on the path |
| `etcdmain`'s two `init` functions (full ownership of the flags' variables) | derived | applied in `wp_initialize'_res` to variables just allocated. `etcdmain`'s package fact names none of them |

### The laws taken as hypotheses

A law is false in the model if its function stores to a variable that a package fact holds read-only: such a store makes every postcondition provable (`wp_writesTo`, kept outside the repository).
A search of the translations for every store to a package variable outside an initializer gives, on `main`'s path, `EnableTracing`, `rafthttp`'s two timeouts, `interruptHandlers`, `raftLogger`,
`raftStatus`, zap's two global loggers, grpclog's logger, and the metrics' reporters. **Only `EnableTracing` was read-only in a package fact**, and it is not any more. The search sees no store through a pointer.

| Law | Verdict |
|---|---|
| `etcdmain.storeTracing.law` | **proved** (`etcdmain.storeTracing_law_holds`), with a changed text: the package state says that no package of `grpcFixers` is initialized. As stated at the audit it was false (Lean) |
| `osutil.HandleInterrupts.law`, `etcdmain.notifySystemd.law` | read only: no store to a package variable, and the post is `True` |
| `runtime.GOMAXPROCS.law`, `runtime.NumCPU.law` | read only: translated by name; the post says that some value is returned. "The hypotheses left", below, says why that is not enough |
| `featuregate.sprintfEnabled.law` | true of Go, **false of Perennial's `fmt`** (by reading). Gone: `p2-su-gatelog/2026-12-25`, proposed, not approved |
| `types.URLs.String.law` | **proved** (`types.URLs.String.wp_proof`), with a changed text: for plain URLs. As stated at the audit it owned nothing of a URL's `User`, which `URL.String` reads |
| `slices.Compact.spec` | read only: agrees with Go's text, the cleared tail and the capacity included |
| `transport.NewTimeoutTransport.specReadable` | the statement that the axiom `transport.NewTimeoutTransport.implOk` gives (approved, #102 8088818225) |
| `embed.grpcServeStop.law` | the statement of the axiom `grpc.Server.Serve.wp_proof` (approved, #102 8088818225) |
| `embed.grpcPreface.law` | the statement of the axiom `grpcCliPI_first` |
| `httpServe` | read only: `Serve` over a listener that gives no connection; the post is `True` |
| `HandleVersion`, `HandleDebug` | **proved** (`etcdhttp.HandleVersion.wp_proof`, `etcdhttp.HandleDebug.wp_proof`; the second over the trusted `serveVars`, of which nothing is claimed; approved, #102 8093745918) |
| `HandleMetrics` | **proved** (`etcdhttp.HandleMetrics.wp_proof`) over the axiom `promhttp.Handler.implOk` (reviewed and approved, #102 8093745918): promhttp's panic is excluded by `metricsRights` |
| `netutil.GetDefaultHost.spec` | the axiom `netutil.GetDefaultHost.implOk` (2026-12-26, `p2-su-gdh`; waits for E on its assumption, the netlink replies are the kernel's); some string and some error |

### The premises of the laws at a deployed member

From the state that the two initializers leave (`Stage1.initsGive`), each call is safe by the law itself, given the object it works on. In Lean, one theorem for each law that is still a hypothesis, `Stage1.deployed_*`.
No law has a premise that a package fact of the closure contradicts. This says nothing about the truth of the laws, which is the table above.

| Law | Package premise | Premise with a name |
|---|---|---|
| `GOMAXPROCS`, `NumCPU` | `runtime` | none |
| `GetDefaultHost` | `netutil` | none |
| `NewTimeoutTransport` | `transport` | no TLS (pure) |
| `HandleInterrupts`, `notifySystemd` | `osutil`; `etcdmain` | the logger |
| `Sprintf` of the feature gates | `fmt` | the gates' map, the argument slice |
| `(*grpc.Server).Serve`, then `Stop` | `grpc` | the right to serve on the listener |
| `(*http.Server).Serve` with no connection | none | the server, its listener |
| `slices.Compact` | none | the slice |
| grpc's preface | none, and no call | none: it is the axiom `grpcCliPI_first` |

### What the closure of `dist.server` adds

Four packages that are not among `etcdmain`'s 329. **None fixes a variable or a row of the package table today**, for the fact of each is `True`:

| Package | Its fact | Fixes |
|---|---|---|
| `examples/lib/etcdstart` | `True` | nothing. It must not: with `tracingOff` as its fact, `main`'s store would have no proof at a member |
| `examples/etcd/dist/server` | `True` | nothing |
| `examples/etcd/dist/deployment` | `True` | nothing |
| `github.com/goose-lang/primitive` | `True` | nothing |

### The package state at a deployed member

`dist.server` imports `etcdstart`, so it is initialized when `main` starts. It does not import `etcdmain` on this branch; the checks run its initializer and then `etcdmain`'s. When the Go change lands, the
second runs inside the first, and the checks take the one initializer.

| Premise on the package state | After `dist.server`'s initializer |
|---|---|
| `ownInitLb g σ0` at a table with all the facts | holds (`Stage1.initsGive_of_inits`), if the program keeps the package state for `main`. Today's program ends its start (`startOver`) before `MainLogger`; one that calls `main` must not |
| `ownInitLb (pkgInitOff grpcFixers g) σ0`, for `EnableTracing`'s store | holds (`Stage1.initsGive_of_inits`): neither closure has a package of `grpcFixers` (`Stage1.server_pkgInit_off`, `etcdmain.pkgInit_off`). `etcdstart` cannot be one, as long as `dist.server` imports it (`Stage1.server_not_off`) |
| `rafthttp`'s two `startCell`s, five seconds | hold: from `rafthttp`'s fact, whoever initializes it first. `etcdserver`'s initializer reads one and gives it back |
| grpclog's logger (`SetLoggerV2`) | holds: at any table |
| `DefaultLogLevel` | `logutilInit` has it at `"info"`, whoever initializes `logutil` first |
| `embed.metricsRights` | holds, at the registry name of the program (`Stage1.wrapperInit_metricsRights`) |
| `etcd_dist.noProxyEnv` | has `startOver`, so it cannot stand beside the package state. `wrapperGives` takes `http.noProxyEnv`, which has not |

No other variable has the problem that `EnableTracing` had.

## The join (2026-12-25, `p2-su-wrapper/2026-12-25`, proposal)

The crash theorems over the program whose member may run etcd's own `main`. All paths are below `Proof/github_com/mit_pdos/etcd_grove/examples/`.

What is proved, from hypotheses:

- `etcd_safe_of` (`etcd/dist/crash/m1/EtcdSafeOfLinked.lean`) and `k8s_robust_of` (`k8s/dist/crash/RobustOfLinked.lean`): the two crash theorems, from
  `Skel.distMainBranch.law` (the branch that runs `server.EtcdMain`). Until 2026-12-26 also from `distDefaultHost.law` (`embed`'s `init()`), which the axiom `netutil.GetDefaultHost.implOk` replaced.
- `distMainBranch_of` (`etcd/dist/crash/m1/MainBranchHoldsLinked.lean`): that law, from
  - `distMainLaws.law`: `etcdmain.MainLaws` at every member;
  - `distMainBranchHealth.law`: the branch at a member with a health address.

  The store to `grpc.EnableTracing` is proved, by the proposed rule A1 of #102. The right to listen at the client address is a theorem, `grpcAddrAt_lisAddrProto`, proposed and
  waiting for the reviewers.

What is not proved, and does not build on the branch:

- `etcd_safe` and `k8s_robust`: their proofs name proofs of the two laws, which do not exist.
- The no-crash theorems (`etcd_kv_safe_nocrash`, `k8s_safe_nocrash`, `etcd_safe_nocrash`). Their own boots need `EtcdMain.atShare.law`; or they follow from the
  crash theorems. Not decided.
- The scaffold theorems `etcdBootCOff_viaSlot`, `_comp` and `_img`, and what imports them: theorem A now takes the branch.

### The hypotheses left (an audit by reading, 2026-12-25)

`distMainLaws.law` is stated for what `Stage1.etcdMain_run` has: a member of a well-formed deployment, `threadBound = etcdThreads`, a service the member serves.

| Law | Of Go | In the model, as the tree is | What a proof needs |
|---|---|---|---|
| `sprintfEnabled` | true | **false**: `printValue` of the `atomic.Value` calls `reflect.Value.Field`, which is stuck in range; then `fmtsort.Sort` is stuck on a map | models of both in Perennial, or another log line in etcd. **The second is done** (`p2-su-gatelog/2026-12-25`, proposed, not approved): `SetFromMap` logs `f.String()`, and nothing takes the law |
| `gomaxprocs`, `numCPU` | true | no body | a Go model in Perennial (drafted) |
| `compact` | true | no body | goose's guard change (`notes/perennial-changes.md`) |
| `serveStop` | true | the axiom `grpc.Server.Serve.wp_proof` with one `Stop` (proposed) | **linked**, 2026-12-26; the reviewers |
| `preface` | true with no proxy and no TLS | the axiom `grpcCliPI_first`, word for word | **linked**, 2026-12-26 (its docstring and `notes/audit.md` record coordinator-E's approval, #102) |
| `httpServe` | true | the axiom `http.ServerServe_noConn_implOk`, word for word (proposed) | **linked**, 2026-12-26; the reviewers |
| `timeoutTransport` | true | the axiom `transport.NewTimeoutTransport.implOk` with an error that can be read (proposed) | **linked**, 2026-12-26; the reviewers |
| `handleInterrupts` | true if no signal comes | body; `signal.Notify`'s axiom says that none comes | a proof; whether signals come is not decided |
| `notifySystemd` | true | body, but `net.DialUnix` has none | an empty `NOTIFY_SOCKET`, or a model of the unix socket: not decided |
| `distDefaultHost.law` | true if the kernel's messages are well formed | the axiom `netutil.GetDefaultHost.implOk` (2026-12-26, `p2-su-gdh`; waits for E on its assumption, the netlink replies are the kernel's), over a trusted body | **gone**, 2026-12-26; E |
| `distMainBranchHealth.law` | true | not provable: it runs all of the above | the rows above; `serveMetrics`; the second `HandleMetrics`, which finds the two metrics registered; requests for `/metrics` |

**No body** means that no package's `Assumptions` says what the function runs, and the law is for every `go.Semantics`. One that makes the function panic refutes it (the argument of
the pin gate, `etc/pin-check.py`; not shown in Lean for these). So such a law can be had neither as a theorem nor as an axiom before the function has a body, translated or trusted.

Four of them have one since 2026-12-26 (`p2-su-bodies-land`; reviewed and approved, #102 8093745918): `types.URLs.String` and `etcdhttp.HandleVersion` are translated and proved;
`etcdhttp.HandleDebug` is proved over a trusted `serveVars`, of which nothing is claimed; `etcdhttp.HandleMetrics` over the axiom `promhttp.Handler.implOk`. `serveClients` is no field any more:
it rests on axioms, all approved (`grpc.Server.Serve.wp_proof`'s new form in 8088818225, `http.ServerServe_noConn_implOk` at step 14 of the landing order).

**What each waits for** (2026-12-26, on `p2-su-wrapper`; five fields). No field waits only for a proof that nobody has written.

| Law | Waits for |
|---|---|
| `gomaxprocs`, `numCPU` | Perennial: a Go model of each (drafted, `notes/perennial-changes.md`). Then theorems, with no axiom |
| `compact` | Perennial: goose's guard. Then a theorem |
| `handleInterrupts` | the choice whether a member gets signals. If none: a proof over the axiom `os.signal.Notify.implOkQuietSigs`, which rabia's theorem has already |
| `notifySystemd` | the choice about `NOTIFY_SOCKET`. If it is unset: a proof |

`serveStop` and `timeoutTransport` are no fields any more (2026-12-26): each is an axiom in a stronger form, approved (#102 8088818225; `ede35e8744b`, with
`grpcsync.Event.Fire` translated by `b56cb0c4dea`; `289b51b42d8`). Requests: `/shared/tmp/ps2/p2-su-peers/{serve-stop,timeout-transport}/request.md`. None has landed
on `lean`.

Outside `MainLaws`: `distMainBranchHealth.law` (all of the above, the choice
about `--listen-metrics-urls`, and proofs that nobody has written).

`etc/goose.py --check` fails on this branch for the project `etcd`: `SetFromMap` is translated from a patched local copy, and the fork's commit does not exist yet.
Regenerating etcd before that must use the copy named in `/shared/tmp/ps2/p2-su-peers/gate-log/request.md`.

**The same holds of the crash theorems themselves**: the program runs these functions, so `etcd_robust.spec` and `k8s_robust.spec` over it cannot be proved until they have bodies.
(`sprintfEnabled`'s call was on every run of `etcdmain.Main`: the member's command line sets `--feature-gates`.)

For the health branch: `healthProtoOf.req` admits a request for any path, so `/metrics` must be safe to serve, with every collector of the registry. With `req` cut to the health
paths, which is all that our clients ask for, the handler of `/metrics` would need nothing. Not tried.
