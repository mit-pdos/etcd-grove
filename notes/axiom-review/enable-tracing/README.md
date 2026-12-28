# `grpc.EnableTracing = false` in etcd's main: is it a race?

`startEtcdOrProxyV2` stores `false` in the package variable (`server/etcdmain/etcd.go:44`). grpc (v1.84.0) reads it without synchronization in three functions:
`NewServer` (`server.go:733`), `(*Server).handleStream` (`server.go:1547`), `(*clientStream).newAttemptLocked` (`stream.go:579`).

The first section is about the race. The second, "The other axioms that state the package fact", is about which axioms need the premise that the variable is `false`.

**Answer: no. In etcd's binary nothing can read the variable concurrently with this store, so upstream's code is not buggy here.** The store is also
redundant: the variable is false already.

**Measured at the store itself** (`measure.sh`; go1.27.3, linux/amd64, etcd at the pin, 3 runs): the process has **one goroutine**, main's.
None of the three functions has run, nor `NewClient`, `Invoke`, `NewStream` or `Serve`. Of grpc's root package only initializers and four functions they
call have run (`WaitForReady`, `MaxCallRecvMsgSize`, `MaxCallSendMsgSize`, `parseServiceConfig`). What runs before the store is the package initializers and `checkSupportArch`, which builds a
logger and looks at `GOARCH`. Every use of grpc therefore comes after the store, in main's goroutine or one it starts later, and `go` orders them.

**What the measurement does not cover.** It is of runs, not of all executions: an initializer that starts a goroutine only under some environment variable
would be missed. The static check (`etc/global-readers -vars google.golang.org/grpc.EnableTracing` from the package initializers) does not settle it. It reports all
three functions, through calls of function values it cannot tell apart (`sync.Once.Do` and the like), and none of those paths was seen to run.
`runtime.NumGoroutine` does not count the runtime's own goroutines.

**The other two stores** are of `true`:

- `embed/config_logging.go:234`, in `SetupGlobalLoggers`: only when `LogLevel == "debug"`. `Args` gives `--log-level=error`. Its one caller is `etcdmain/etcd.go:72`, before
  the server starts.
- `etcdmain/grpc_proxy.go:194`, in `startGRPCProxy`: the `grpc-proxy` subcommand with `--debug`. `Main` takes it only when the first argument is `gateway` or `grpc-proxy`, and `Args`'s is a flag.

Both by reading. A program that embeds etcd and calls `SetupGlobalLoggers` at debug level while it already uses grpc would race; etcd's binary does not.

# The other axioms that state the package fact

grpc's package fact `grpcInit` says that `EnableTracing` is read-only and `false` from initialization on. The conversion (A1, approved, #102 8088818225) gives this up until the end of the program's start.
Three axioms whose Go function reads the variable then gain a premise: `ClientConn.Invoke`, `ClientConn.NewStream`, `Server.Serve`. In 21 others the fact is a premise, so they
get stronger. **Does one of the 21 read the variable, so that it needs the premise too? No**: neither check below reaches a read (2026-12-25; grpc v1.84.0, go1.27.3, the pins of the repository).

**Readers.** The program has exactly the three of the first section, `NewServer`, `handleStream` and `newAttemptLocked`. `global-readers -list` prints every function of the program that may load a variable; it gives
these in all four programs, and a text search of grpc's source agrees.

**The Go check** (`etc/global-readers/run-enable-tracing.sh member|k8s|etcdmain|quepaxa`; outputs beside this file). From each axiom's Go function, for any arguments, with the goroutines it starts: does it reach a function that
loads the variable? It covers what the Lean side cannot see: the bodies behind the axioms. It uses the mode `-values`: a call of a function value enters only what that value can be, traced from where it is made
(`values.go` has the rules and the assumption). The plain mode reports 16 of the 17 functions, all through `sync.Once.Do` and `sync.OnceFunc`, which it takes to run every function given to any `Once`.

One cut: `bootstrap` reaches `newAttemptLocked` through `v3discovery.JoinCluster` (`member-bare.txt`, run with `BARE=1`; a real path), only without a WAL, for a new cluster with discovery endpoints (`etcdserver/bootstrap.go:463`,
`config/config.go:323`). The axioms exclude it.

- **A fresh start** (`wp_proof_dist`, `wp_proofOne`, `wp_proofUnserved`): the premise `bootCfgFresh` has `cfg.DiscoveryCfg'.ConfigSpec'.Endpoints'.len = W64 0`, and the proved `config.ServerConfig.ShouldDiscover.spec` says that
  `ShouldDiscover` answers `true` only when that length is not 0.
- **A restart** (`wp_proofRestart`): there is a WAL, but that alone is not enough. The fork discards a WAL in which nothing was saved and sets `haveWAL = false` (`bootstrap.go:77-100`), and a new cluster with discovery endpoints would
  then reach `JoinCluster`; the contract does not exclude such endpoints. It cannot happen, because the contract's premises give `0 < σ.commit`, in both of its cases (`0 < bootLen ≤ σ.commit`; in the `.snap.db` case `i < σ.b ≤ σ.commit`).
  `Proof/go_etcd_io/etcd/server/v3/etcdserver/RestartSavedLinked.lean` proves, from the contract's pure premises and its files' rows and with the proofs of the two functions, that `wal.Exist` answers `true`
  (`wal.Exist.wp_restartContract_linked`, `..._recover_linked`) and `wal.Unsaved` answers `false` (`wal.Unsaved.wp_restartContract_linked`, `..._recover_linked`; through `wal.Unsaved.wp_filesFw`). They rest on Lean's three axioms and
  `fmt.SscanfWalName.implOk`, not on `bootstrap.wp_proofRestart`. **By reading only**, two points: `bootstrap` calls the two probes with
  `cfg.WALDir()`, which is `DedicatedWALDir'` when that is not empty (`config.ServerConfig.WALDir`'s spec); and `JoinCluster` is called only at `bootstrap.go:465`, in `bootstrapNewClusterNoWAL`, that is without a WAL
  (with one, `bootstrapClusterWithWAL` warns that discovery is ignored, `bootstrap.go:493`).

**The Lean check** (`Walk.lean`, `walk.txt`). From each axiom's statement, through definitions, instances, classes and translated Go bodies, following a function's name to its body: does it reach `EnableTracing`, or grpc's
`newTrace` or `newTraceEventLog`? `signs.txt` (`etc/polwalk.py`) says on which side of the statement the fact stands.

**What is kept apart.** All 24 axioms mention the variable's address, because the fact names it. The walk separates one mention and no more: the one inside the definition of `grpcInit`. The rest of `grpcInit` is followed, and any other
way to the variable counts. The reason is that `grpcInit` runs nothing: it says what the variable holds. In all 24 it occurs only negatively, that is as a premise. The walk therefore shows that no *body* in Lean that an axiom's statement
reaches reads the variable, not that the statement never mentions it. In fact no translated body reads it at all: only `grpcInit`, the two stores (`SetupGlobalLoggers`, `startEtcdOrProxyV2`) and grpc's initializer name it. Our model of grpc
leaves out `NewServer`'s read.

| axiom | Go function (all: no load reached) | functions followed | Lean: constants, of them Go bodies (all: only the fact) | result |
|---|---|---|---|---|
| `context.WithCancelValCtx.wp_core` | `context.WithCancel` | 11751 | 12374, 2592 | no read |
| `txnRequestStringer.String.implOk` | `txnRequestStringer.String` | 11757 | 19983, 3899 | no read |
| `AlarmMember.String.implOk` | `AlarmMember.String` | 11751 | 19699, 3899 | no read |
| `RangeRequest.String.implOk` | `RangeRequest.String` | 11751 | 19734, 3899 | no read |
| `bootstrap.wp_proof_dist` | `etcdserver.bootstrap` | 14244 | 50919, 7248 | no read, given no discovery endpoints (its premise, `ShouldDiscover` proved) |
| `bootstrap.wp_proofOne` | the same | 14244 | 50547, 7248 | the same |
| `bootstrap.wp_proofUnserved` | the same | 14244 | 50566, 7248 | the same |
| `bootstrap.wp_proofRestart` | the same | 14244 | 52534, 7248 | no read, given a WAL that is kept (from its premises) |
| `storage.NewBackendQuota.wp_proof` | `storage.NewBackendQuota` | 11771 | 41974, 6378 | no read |
| `txn.WarnOfExpensiveRequest.implOk` | `txn.WarnOfExpensiveRequest` | 11763 | 40795, 6422 | no read |
| `txn.WarnOfFailedRequest.implOk` | `txn.WarnOfFailedRequest` | 11761 | 40795, 6422 | no read |
| `auth.authStore.AuthInfoFromTLS.implOk` | `authStore.AuthInfoFromTLS` | 11756 | 28542, 4384 | no read |
| `auth.redactToken.implOk` | `auth.redactToken` | 25 | 28085, 4384 | no read |
| `auth.tokenSimple.genTokenPrefix.implOk` | `tokenSimple.genTokenPrefix` | 11756 | 10199, 2369 | no read |
| `auth.newTokenProviderJWT.implOk` | `auth.newTokenProviderJWT` | 11785 | 28089, 4384 | no read |
| `v3rpc.logUnaryRequestStats.implOk` | `v3rpc.logUnaryRequestStats` | 11767 | 46991, 7370 | no read |
| `grpc.WithKeepaliveParams.wp_proof` | `grpc.WithKeepaliveParams` | 11761 | 15179, 2034 | no read |
| `EtcdServer.monitorClusterVersions.implOk` | `EtcdServer.monitorClusterVersions` | 13431 | 52108, 7248 | no read |
| `EtcdServer.monitorStorageVersion.implOk` | `EtcdServer.monitorStorageVersion` | 12464 | 53664, 7248 | no read |
| `EtcdServer.leaseTimeToLive.implOk` | `EtcdServer.leaseTimeToLive` | 13126 | 57646, 7248 | no read |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | the same | 13126 | 57645, 7248 | no read |

The counts of functions are those of `member`; `k8s` and `etcdmain` have the same result. None of the 21 is a pure law.

**Controls.** Go: `NewServer`, `Serve`, `Invoke`, `NewStream`, `kVClient.Range` and `watcher.Watch` are reported in every etcd run. Lean: `etcdmain.Main`, `embed.StartEtcd` and `SetupGlobalLoggers` are reported, through their
bodies. **The Lean check does not report `Invoke`, `NewStream` or `Serve`** beyond the fact: their bodies are not in Lean. So for the 21 too, the Lean check says nothing about the axiom's own Go function; only the Go check does.

**QuePaxa.** The proposal did not scan it. Of the 65 axioms in the modules of its top-level theorem, 9 state the fact:

- `Invoke` and `Serve`, which gain the premise, and `genTokenPrefix`, one of the 21;
- `raxos.msg.pb{ProposerMessageT,DecideRequestT,DecisionsT}_reqReg` and `pb{RecorderResponseT,DecideResponseT,EmptyT}_repReg`. They are equations that say what an opaque registry holds for a message type, about no function. The fact is inside
  the registered predicate (`PerTypeConsensusDefs.lean`, `isPkgInit raxos/replica/src`), so it stands on both sides (`signs.txt`: `+ -`) and these axioms do not get stronger but *change*. No read is involved.
  They are listed here for a review of their own.

The run `quepaxa` starts from the Go functions of its other axioms: none reaches a load, and the controls, with `consensusClient.ESP`, do.

**Read, not checked:** which Go function an axiom is about; the guard of the cut and the premises that exclude it; the choice of what is kept apart. **Not seen:** a load by reflection, `unsafe` or assembly.
