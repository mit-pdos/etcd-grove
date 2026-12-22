# Proving the gRPC model's specs (mit-pdos/etcd-grove#81): plan and estimate

2026-12-02, zeldovich-proving-3 (track `grpc`). **A plan only: no proof starts until Upamanyu answers
on #81.** Read against `lean` at `de24f13884` and quepaxa's branches `quepaxa-port/2026-12-02` (which
merges `quepaxa-dial`, `-qp-srv`, `-qp-msg` and `quepaxa-conv`). It takes over the remaining stages of
`notes/phase7-endstate.md` (S3.2, S3.3, W5, S2d's rest), whose architecture it keeps. S3.1 (the call
library, `InvGrpcCallLib.lean`) and S3.4 (the stream interceptor) have landed. Nobody has started
S3.2: no branch exists, in flight or abandoned. Where the estimates differ from that note's, this
plan's are the newer ones.

## 0. The finding that sizes everything: none of the model's call path is translated yet

`Code/google_golang_org/grpc.toml` translates the `grpc` package names-only (`translate = ["!*", …]`).
It translates with bodies only:
- the frame writers;
- `createHeaderFields` and its helpers;
- the error variables;
- the option closures;
- the server's construction (`NewServer`, `RegisterService`).

The call path itself is not translated: `model_transport.go`, `model_clientconn.go`, `stream.go`,
`call.go`, the rest of `server.go` (`Serve`, `handleRawConn`, `processRPC`), and `rpc_util.go`. So the
axioms are not "axioms over translated code". The first step is translating it.

**Experiment (2026-12-02, worktree `grpc-plan`, reverted).** I set `translate = ["*"]`, dropped the
package's `[[skip]]` variables (and `internal`'s), and marked the model's six choice points `trusted`.
`etc/goose.py --project etcd` then **accepts the whole package**: no unsupported construct, and about
25k lines of GooseLang. That includes:
- `select`, goroutines, `sync.Cond`, atomics;
- the `recvQueue`, the reader goroutine;
- the retry loop, `processRPC`.

The choice points are `modelChoose`, `modelChooseN`, `modelChooseLength`, `modelChooseMessage`,
`modelChooseAddr` and `modelNoteDial`. `models/README.md` already describes them as the model's only
hand-written GooseLang bodies.

A VM compile of `Code.google_golang_org.grpc` with a stub `TrustedCode` fails only on packages the
config does not import yet:
- `compress/gzip` (in `rpc_util.go`'s gzip helpers);
- `net/url`, `x/net/trace`, `internal/binarylog`, `anypb`, `internal/serviceconfig`, `backoff`, ….

That is configuration: import them names-only, or, for gzip, a `MODEL:` edit dropping code the model
already declares `NotModelled`. There is no translator gap.

**Cost:** `Code.google_golang_org.grpc` has 10,749 importers (`etc/importers.py --count`). Every
change to the translation rebuilds the tree, so the translation lands once, early, as its own branch.

## 1. The trusted items (lean, plus quepaxa's)

The main tree has 22 axioms under `Proof/google_golang_org/grpc/**` (the issue's "32" counts some of
the opaques below too). It also has 12 trusted opaque definitions in the family (`InvGrpc*.lean`,
`Proof/context/LibKeys.lean`). quepaxa adds 2 more.

| # | item | kind | what it says | model code | group |
|---|---|---|---|---|---|
| 1 | `grpc.Server.Serve.wp_proof` | axiom | the server serves `Svc` on `lis`: every call runs Go's handler under the entry's spec, replies meet `grpcSrvPI` | `server.go` `Serve` → `handleRawConn` → `serveStreams`; `model_transport.go` `serverTransport.HandleStreams`/`operateHeaders`/`WriteStatus`/`Write`; `handleStream` → `processRPC`/`processStreamingRPC` | S |
| 2 | `grpc.ClientConn.Invoke.wp_proof` | axiom | the chain over an invoker meeting `grpcInvokerOk`/`grpcInvokerDone` | `call.go`; `stream.go` `newClientStream`, `withRetry`, replay, `csAttempt.*`; `model_clientconn.go` `getTransportConn`/`dialAddr`; `model_transport.go` client stream, `reader`, `recvQueue`; `rpc_util.go` parser | C |
| 3 | `grpc.ClientConn.NewStream.wp_proof` | axiom | interceptor dispatch over a streamer meeting `grpcStreamerOk`, `cliStreamIs` | `stream.go:255` and the stream branch of `newClientStream` (watcher goroutine), `cs.Context()` | St |
| 4 | `grpc.NewClient.wp_proof` (quepaxa widens it) | axiom | a `grpcConn` at the target's addresses with the options' facts | `clientconn.go:122-190`, `initParsedTargetAndResolverBuilder`, `initAuthority`, the chain builders | D |
| 5 | `grpc.ClientConn.Close.wp_proof` | proved (2026-12-22, #102 item 12; `ClientConn__Close.lean`, `CloseLinked.lean`) | returns `nil` or `ErrClientConnClosing`; `grpcConnClosed` | `clientconn.go:633-658` (`closeStream` on each stream) | C |
| 6 | `grpc.ClientConn.Target.wp_proof` | axiom | returns a string | `return cc.target` | D |
| 7 | `grpc.WithKeepaliveParams.wp_proof` | axiom | an option of kind `.keepalive` | `dialoptions.go:583` (a `logger.Warningf` below the minimum) | L |
| 8, 9 | `grpcConn`, `grpcConn_persistent` | axiom (IProp + law) | the ClientConn | the `ClientConn` struct, `cc.mu`, `idleMu`, the resolver wrapper | D |
| 10 | `grpcResolverAt` | axiom (IProp) | the builder resolves `scheme` to `addrs` for good | `model_clientconn.go` `ccResolverWrapper`, `exitIdleMode` | D |
| 11 | `grpcWrotePeer` | axiom (Prop) | a peer the transport wrote prints | `model_transport.go:240` | C |
| 12 | `grpcStatsHandlerOk` | axiom (Prop) | a stats handler adds no value under etcd's keys and lets every call run | the server's stats calls in `processRPC`; made by `otelgrpc.NewServerHandler`'s axiom | S |
| 13 | `grpcProtoCodec` | axiom (Prop) | a codec is protobuf's | `encoding/proto` `codecV2` | K |
| 14 | `grpcSrvAtLis` | axiom (IProp) | the server bound to its listener, certified by `etcd_noRefusal` | intended `grpcSrvNew … ∗ netListenerAt` | S |
| 15, 16 | `grpclog.SetLoggerV2.wp_proof`, `grpclog.initFuncsOk` | axiom | `SetLoggerV2` of a non-component logger returns; `init.0` returns | `grpclog/loggerv2.go`, `newLoggerV2` (`os.Getenv`, `strconv.Atoi`, `internal.NewLoggerV2`) | L |
| 17-19 | `metadata.{FromIncomingContext, FromOutgoingContext, AppendToOutgoingContext}.wp_proof` | axiom | the metadata at grpc's keys | `metadata/metadata.go` | L, S |
| 20 | `peer.Peer.String.wp_proof` | axiom | `String` of a peer grpc wrote returns | `peer/peer.go:46` (`strings.Builder`, `fmt.Fprintf`) | L |
| 21, 22 | `promSrvMetrics`, `promSrvMetrics_persistent` | axiom | go-grpc-prometheus's metrics | not grpc: go-grpc-prometheus | out |
| 23, 24 | `grpcCliPI`, `grpcSrvPI` | opaque | the connection protocols | replaced by the defined `grpcCliP`/`grpcSrvP` (W5) | W5 |
| 25-27 | `grpcConnOptsRaw`, `credsYieldRaw`, `grpcConnClosedRaw` | opaque | the ClientConn's options, credentials log, closed flag | as for `grpcConn` | D, C |
| 28-31 | `grpcReqModelOf`, `grpcRepModelOf`, `streamReqModelOf`, `streamRepModelOf` | opaque | the per-type message registries | the codec's boundary | K |
| 32 | `grpcRepliesFit` | opaque Prop | every reply marshals (premise of 5 top-level statements) | `processRPC`'s `sendResponse` → codec | K |
| 33, 34 | `noRefusalAt`, `noOtherRefusalAt` | opaque | etcd's server never refuses | etcd's claim, not grpc's | out |
| 35, 36 | `metadata.transportMDRaw`, `peer.transportPeer` | opaque | the MD and peer grpc's server transport made | `serverTransport.operateHeaders` | S |
| q1 | `grpc.ClientConn.exitIdleMode.wp_proof` (quepaxa) | axiom | on a fresh connection, no error | `model_clientconn.go:158-191` | D |
| q2 | `grpcConnFresh` (quepaxa) | opaque | the connection before any call | exclusive ownership before the invariant | D |

`grpc.Dial` (on `quepaxa-qp-msg`) is no longer an axiom on `quepaxa-port`: `Dial`, `DialContext`,
`WithInsecure`, `withDefaultScheme` and `WithLocalDNSResolution` are proved there from `NewClient` and
`exitIdleMode` (7c9851df45). The generic stream wrappers' axioms are theorems already (prove-grpcext).

Groups:
- **L**: the leaves;
- **D**: the dial side;
- **C**: the client call;
- **S**: the server;
- **St**: streams;
- **K**: the codec boundary;
- **W5**: the protocols defined;
- **out**: not retired by #81 (other libraries, or etcd's own claims).

## 2. The groups: what each needs, and whether its spec is provable as stated

### G0. The translation (prerequisite of everything but L)

- `grpc.toml` translates every function, with no `[[skip]]`, and the six choice points are
  `trusted`. Their bodies go in `TrustedCode/google_golang_org/grpc.lean` (any bool, any index below
  `n`, any length, any string, any index, a no-op note), each with its docstring. These bodies are
  the README's claim, written down.
- The imports are widened. `compress/gzip` is either imported names-only (its functions are never
  reached: compression panics `NotModelled`) or removed by a `MODEL:` edit, with `grpcdifftest`
  rerun.
- The unskipped package variables get their initializers proved (`etc/gen-init.py`'s `SPECIAL`).
- One full rebuild (10.7k modules).
- **Size: 1-1.5 helper-sessions, 3 VM builds** (compile loop, then full build and gates). Not
  trusted beyond the six choice points.

### L. The leaves (cheap; no transport)

| item | needs | provable as stated? | size |
|---|---|---|---|
| `grpclog.initFuncsOk` | `init.0` = `SetLoggerV2(newLoggerV2())` translated: `os.Getenv` (spec in `Proof/os/Getenv.lean`), `strconv.Atoi`, `strings.EqualFold`, `internal.NewLoggerV2` (log.New over `io.Discard`/`os.Stderr`: Perennial's `log` specs) | yes | 0.5 |
| `grpclog.SetLoggerV2` | its body writes `internal.LoggerV2Impl`/`DepthLoggerV2Impl` | **check**: the spec's pre is `True`, but the write needs the two cells. They come either from the package fact (an invariant holding them, which is sound only if no other code writes them) or from the caller. The only caller is k8s's `etcd3` package init, which is single-threaded, so a pre with the cells is easy to meet there. If the pre must change, it is a ledger entry (not a top-level statement). | 0.5 |
| `WithKeepaliveParams` | body plus `internal.KeepaliveMinPingTime`'s initializer; a `componentData.Warningf` spec (with grpclog's) | yes | 0.25-0.5 |
| `metadata.FromOutgoingContext` | `metadata.go` over Perennial's `ctxValue` and the `LibKeysChain` vocabulary (`outMD`, `outgoingHeld`, defined) | yes | 0.5 |
| `metadata.AppendToOutgoingContext` | same, plus `context.WithValue` at the struct key `mdOutgoingKey{}` (see "Perennial", §4) | yes, given `WithValue` | 0.5 |
| `peer.Peer.String` | `strings.Builder`, `fmt.Fprintf("%s")`, `Addr.String()` of the transport's addresses (`grpcPeerBuf`) | yes, if Perennial's `fmt` gives `Fprintf` of `%s` | 0.5 |

**L in total: about 2.5-3 sessions; retires 7 axioms.** It needs G0 only for `WithKeepaliveParams`'s
initializer. grpclog, metadata and peer are separate packages, each with its own `.toml`.

### D. The dial side: retires `NewClient`, `Target`, `grpcConn` (+persistent), `grpcConnOptsRaw`, `grpcResolverAt`, quepaxa's `exitIdleMode` and `grpcConnFresh`, and etcd's `etcdResolver_grpc`

- **Invariant.** The `ClientConn`'s write-once fields are `↦□` (`dopts`, `target`, `authority`,
  `parsedTarget`, `resolverBuilder`, `ctx`/`cancel`, `csMgr`). A lock invariant on `cc.mu` covers
  the streams map, `idle`, the resolver wrapper and `activeCalls`. `idleMu` and the wrapper's `ccr.mu`
  cover `addrs`, `err`, `notify` and `closed`. It also has:
  - a monotone ghost "closed" flag (gives `grpcConnClosedRaw`);
  - a ghost log of what the per-RPC credentials returned (gives `credsYieldRaw`);
  - the resolver's addresses ⊆ the `addrs` fixed at `NewClient`.

  `grpcConnFresh` is exclusive ownership before the invariant is allocated. `dopts` is written only
  inside `NewClient`, so quepaxa's `dopts.block ↦□ false` fits.
- **`grpcResolverAt` defined** as the builder's contract:
  - `Scheme()` returns the scheme;
  - `Build` may be called again after idleness;
  - every `UpdateState`/`NewAddress`/`ReportError` reports addresses within `addrs`, and a config
    parsed by `cc.ParseServiceConfig` (the model's `UpdateState` panics on any other);
  - `Close`/`ResolveNow` return.

  Then client/v3's `etcdResolver_grpc` is proved over the translated `resolver/manual`, and the
  passthrough resolver is translated.
- **Missing.** `url.Parse` is not translated (`Code/net/url.toml` has only the escape helpers):
  translating and proving it is about 1 of the sessions below. Also needed: the package fact that
  `globalDialOptions`/`globalPerTargetDialOptions` stay empty, and `resolver.Get`'s registry fact
  (passthrough registered).
- **Provable as stated:** yes, including quepaxa's widened `NewClient` and `exitIdleMode`.
- **Size: 3-4 sessions.** Best value per cost: it touches no transport and retires 9 items across
  etcd, k8s, quepaxa and the driver.

### K. The codec boundary: `grpcProtoCodec`, the four registries, `grpcRepliesFit`

`Invoke` and `Serve` marshal through `encoding/proto`'s `codecV2`, which calls protobuf-go's
`proto.Marshal`/`Unmarshal` (reflection: never translated). The main tree already has protobuf's
boundary for that:
- `proto.MarshalPb.wp_proof` and `proto.UnmarshalPb.wp_proof`, over the registry `pbModelOf`
  (`InvProto.lean`);
- per-type `pb*C_reg` registrations; quepaxa-port uses these too.

grpc's own registries (`grpcReqModelOf`, …, keyed by role, with `send`/`recv` resources) are an
older interface to the same thing.

K is the same work as stage S4 of #37 (the protobuf boundary, coordinator-E's track): "with phase 7
S2, grpc's codec premises derived from `PbCodecOk`; retires the `pb*T_reg`". It is done once, in
agreement with #37:
- K-a's statement is written against `pbModelOf`, so it carries over unchanged when #37's S3 turns
  `pbModelOf` registrations into the proved `PbCodecOk`.
- Over #37's S3, the per-type registrations become theorems with no change here.

**Decision wanted (K-a or K-b):**
- **K-a (recommended): no new kind of axiom.** Prove `codecV2.Marshal`/`Unmarshal` from
  `proto.MarshalPb`/`UnmarshalPb`, and define grpc's four registries from `pbModelOf` (the role
  split and the resources made from the `PbTypeC` instance). The ~32 per-type `pb*T_reg` axioms of
  etcd and the gRPC driver then become `pb*C_reg` registrations. That is a re-keying of trusted text,
  reviewed with the `axiom` skill. They become theorems later by pbgen, as in #82 and #37.
  `grpcProtoCodec c` becomes "`c` is `codecV2`, or a `CustomCodec` over it", which etcd's
  `v3rpc.codec_proto` meets.
- **K-b:** W3's planned axioms for `codecV2.Marshal`/`Unmarshal` over grpc's registries: new
  axioms, which need approval and review.
- **`grpcRepliesFit` (opaque `Prop`)** is a premise of 5 top-level statements: etcd dist
  (`EtcdEnv`), putget, putgetk, k8s dist, k8s all. Over the model, `Serve`'s proof needs content
  in the `⌜grpcRepliesFit⌝` arm of `grpcServeTok`. So the opaque must become a definition: "every
  reply a handler of the served table returns encodes below `grpcReplyMax`", which is what its
  docstring says. **The statements' text does not change, but a top-level premise goes from trusted
  text to a definition: this is for Upamanyu to approve.** The definition is checked, not trusted,
  so it shrinks the trust. Proving it of etcd stays impossible (it is false under one workload,
  `issues/etcd-txn-keysonly-reply-alloc-panic.md`), and that is unchanged.
- **Size: 2-3 sessions plus one `axiom` review** (K-a's re-keying).

### C. The client call: retires `Invoke`, `Close`, `grpcWrotePeer`, `credsYieldRaw`, `grpcConnClosedRaw`

- **Steps:**
  1. The client transport stream and its `reader` goroutine, the `recvQueue`, `getTransportConn`
     and `dialAddr`, `Close`.
  2. `clientStream`: `withRetry`, the replay buffer, commit, `SendMsg`/`RecvMsg`/`CloseSend`,
     `csAttempt.*`.
  3. `invoke` meets `grpcInvokerOk`/`grpcInvokerDone`.
- **Over:** S3.1's call library (`call_*`, `callHead_open`, the parse laws of `grpcCliP`/`grpcSrvP`).
- **Missing:**
  - `net.Dialer.DialContext` has no spec in `Net/`. That is this repository's net model, and a new
    trusted spec there, unless the model dials through `net.Dial`. Prefer a `MODEL:` edit to
    `DialTimeout` if grpc-go's observable behavior allows it; check with `grpcdifftest`.
  - `context.WithValue` with struct keys (`rpcInfoContextKey{}`, `peerKey{}`, §4).
  - The insecure credentials' `ClientHandshake`/`Info` translated.
  - `resolver.Address.Equal`'s interface comparisons (etcd's addresses carry no attributes).
  - Backoff through `math/rand` (reached by `WaitForReady(true)`).
  - `sync.Pool` and atomics for `mem` buffers (Perennial has both).
- **Provable as stated:** yes, per phase7-endstate §2 (R1 and R2 are fixed in the specs).
  `Invoke`'s bare `io.EOF` after a failed replay (grpc/grpc-go#9443) must fall in `grpcInvokerOk`'s
  error arm (`clientErrTys`); this is checked first, on paper.
- **Size: 7-10 sessions** (1: 3-4; 2 and 3: 4-6).

### S. The server: retires `Serve`, `grpcSrvAtLis`, `grpcStatsHandlerOk`, `metadata.FromIncomingContext`, `transportMDRaw`, `transportPeer`

- **Server transport.** `HandleStreams` (one stream per connection), `operateHeaders` (the incoming
  MD and the peer: `transportMDRaw` defined as a frozen map `↦$□` with the fields' contents,
  `transportPeer` from `RemoteAddr`/`LocalAddr`), the refusal path, `writeHeaderBlock`, `WriteStatus`,
  `Write`, `drainReads`. Over `grpcSrvP` and the slot library (`depSlot_claim`, `_takeRefused`).
  **3-4 sessions.**
- **`Serve` → `handleRawConn` → `serveStreams` → `handleStream` → `processRPC`.** Against
  `callRunOk` with `wrapUnary_callRunOk` (from `grpcRunOkMd`/`grpcRunNRMd`), `Unimplemented` for a
  name with no entry, the `serveWG`/`quit` events, the per-connection goroutines (thread tokens:
  `notes/bounds-plan.md`), the run context (`peer.NewContext`, `NewIncomingContext`: `WithValue`).
  **4-5 sessions.**
- **`grpcSrvAtLis`.** Defined as its intended reading, `grpcSrvNew gs … ∗ netListenerAt lis addr`.
  That changes what `etcd_noRefusal`'s post means: a fresh `axiom` review of `etcd_noRefusal`.
  `noRefusalAt`/`noOtherRefusalAt` stay etcd's claims (decision E's remainder), not #81's.
- **`grpcStatsHandlerOk`.** Defined as the contract `processRPC` needs of a stats handler: `TagRPC`
  returns a context adding no value under etcd's keys, and `HandleRPC` returns. It becomes what
  `otelgrpc.NewServerHandler`'s axiom (not in #81) promises, so a fresh review of that axiom.
  **0.5-1 session.**
- **`metadata.FromIncomingContext`** over the defined `transportMDRaw`. **0.5 session.**
- **Provable as stated:** yes. One check: the docstring of `Serve` claims "one run per deposit"
  under transparent retry. It holds of the model (a refused, undispatched first attempt only).
  The proof will show whether `grpcServeTok` needs `grpcSrvNodup` beyond what it has.
- **Size: 8.5-11 sessions.**

### St. Streams: retires `NewStream` (client) and the stream half of `Serve`

- **Client:** `newClientStream`'s stream branch, the watcher goroutine, `cs.Context()`, `cliStreamIs`,
  against `grpcStreamerOk`.
- **Server:** `processStreamingRPC` with the stream chain, `streamRun_callRunOk`.
- Also: the go-grpc-prometheus `StreamServerInterceptor` fix (latent-false, `notes/audit.md:394`) if
  the prom-mw track has not done it.
- **Size: 3-4 sessions.**

### W5. The protocols defined: retires `grpcCliPI`, `grpcSrvPI`

- `grpcAddrAt` points at `grpcCliP`/`grpcSrvP`, and the opaques are deleted. Decision A's claim (no
  program but grpc's transport reads or writes a grpc address) goes into `models/README.md`.
- One technical mismatch: the call library is stated at `HeapGS HasLC.hasLC`, but `grpcAddrAt` is
  generic in `hlc`. Either generalize the library or specialize `grpcAddrAt` (internal).
- Bridges: `callHead_relay`/`grpcCliP_relay` exist.
- **No user-facing statement changes:** `grpcAddrAt` is sealed, and `grpcCliPI` appears outside
  grpc only in comments.
- **Size: 1-2 sessions plus one `axiom` review** of the claim.

### Not retired by #81

- `promSrvMetrics` (go-grpc-prometheus, prom-mw track).
- `noRefusalAt`/`noOtherRefusalAt` (etcd's server claims).
- `otelgrpc.NewServerHandler` (otel track).
- The protobuf boundary (`proto.MarshalPb`/`UnmarshalPb`, `pbModelOf`, the registrations), until
  pbgen covers the messages (#37 for etcd, #82 for quepaxa).

## 3. Statement changes

**No top-level statement of etcd, k8s or quepaxa changes its text.** Four pieces of trusted text change
meaning, each going to Upamanyu (first) and to a fresh `axiom` review:

1. **`grpcRepliesFit`** (K): opaque to definition. It is a top-level premise of etcd dist, putget,
   putgetk, k8s dist and k8s all. The text is the same, and the meaning becomes the checked form of
   its docstring.
2. **`grpcSrvAtLis`** (S): axiom to definition, which `etcd_noRefusal`'s axiom then produces.
3. **`grpcStatsHandlerOk`** (S): axiom to definition, which `otelgrpc.NewServerHandler`'s axiom then
   produces.
4. **The per-type registrations** (K-a): `pb*T_reg` (grpc's registries) re-keyed as `pb*C_reg`
   (protobuf's `pbModelOf`). There are about 32 for etcd and 4 for the driver's `StringValue`;
   quepaxa's are already `pb*C_reg` or `*T_reqReg`/`*T_repReg` (#82).

Non-top-level spec changes that may appear go to the ledger (`notes/specs-only/ledger.md`) before any
edit:
- `grpclog.SetLoggerV2`'s pre: the logger cells.
- Any `grpcInvokerOk` arm the proof shows too strong (the `io.EOF` of grpc-go#9443).

quepaxa's specs (`NewClient` widened, `exitIdleMode`, `Serve`'s wildcard form) are provable as stated.

## 4. Missing in Perennial and in this repository's net model

- **`context.WithValue` with a struct key.** grpc uses `rpcInfoContextKey{}`, `peerKey{}`,
  `mdIncomingKey{}`, `mdOutgoingKey{}` and `streamKey{}` on both sides. This repository covers only
  pointer keys, by the local axiom `context.WithValue.wp_proofPtr`. The general body waits on
  Perennial's reflection S0.5 (`reflect-s05`; `notes/perennial-changes.md`, the `WithValue` entry). If
  it is not in by the time C/S need it, the choice is between waiting and an interim
  `WithValue.wp_proofStructKey` axiom: a new axiom, for Upamanyu. Every group but D and the L
  leaves without `WithValue` hits this.
- **`net.Dialer.DialContext`**: no spec in `Net/` (ours, not Perennial's).
- **`url.Parse`**: `net/url` is not translated (ours, `Code/net/url.toml`).
- `fmt.Fprintf` with `%s`: check the pinned Perennial's `fmt` (for `peer.String`).
- Present in the pin and used: `sync` (Mutex, Cond, WaitGroup, Once, Pool, atomic), `time` (`NewTimer`,
  `AfterFunc`), `context` (`WithCancel`, `WithDeadline`, `WithTimeout`, `Value`), channels and
  `select`, `log`, and the net extension's `Conn.Read`/`Write`/`Close`, `Listener.Accept` and
  `Dial`.

Each gap is recorded in `notes/perennial-changes.md` when its group starts. None is changed in Perennial
for this proof's sake.

## 5. Order, size, builds

| order | group | sessions | prereq | retires | value |
|---|---|---|---|---|---|
| 1 | G0 translation | 1-1.5 | none | (enables all) | needed by all |
| 2 | L leaves (parallel with G0) | 2.5-3 | `WithValue` for `AppendToOutgoingContext` | 7 | cheap; k8s (grpclog), client/v3 (peer), auth (metadata) |
| 3 | D dial side | 3-4 | G0 | 9 (incl. quepaxa's 2, `etcdResolver_grpc`) | every client: etcd, k8s, quepaxa, driver |
| 4 | K codec | 2-3 | G0; decision K-a/K-b; review | 6 (incl. `grpcRepliesFit` as a definition) | needed by C and S |
| 5a | S server | 8.5-11 | G0, K, `WithValue` | 6 | every server: etcd, k8s, quepaxa, driver |
| 5b | C client call (parallel with 5a) | 7-10 | G0, D, K, `WithValue`, `DialContext` | 5 | every client |
| 6 | St streams | 3-4 | 5a, 5b | 1 (+ the stream half) | etcd watch/lease, driver |
| 7 | W5 | 1-2 | 6 | 2 | the family's last trusted text |

- **Total: 28-38 helper-sessions** (one session is an agent's working day).
- **Elapsed:** with 2-3 helpers in parallel (L ∥ G0 ∥ D, then 5a ∥ 5b), about 12-16 working days
  of the track, excluding the review rounds and Upamanyu's decisions.
- **VM builds:**
  - about 4-6 targeted builds (`lean-check`, module leaves) per session, so 120-200 in all;
  - one full build plus `etc/gates.sh` per landing: 8-10 landings (G0, L, D, K, S in two, C in two,
    St, W5);
  - G0's full rebuild touches 10.7k modules.
- The VM's `/mnt/rocq` was at 96% (85 GB free) on 2026-12-02. That is a scheduling risk for full
  builds.
- **The cheapest and highest-value first:**
  1. G0 and L in parallel (small, no decisions but `WithValue` for one leaf).
  2. D: it retires quepaxa's two additions and the dial side for everyone.
  3. K: it unblocks C and S, and needs a decision.
  4. The core (S and C in parallel), the bulk of the cost.
  5. St, then W5.

  Each group lands on its own and shrinks `etc/tcb-collections/grpc.txt`, `grpcdriver.txt` and
  `dsv-quepaxa.txt`.

## 6. What stays trusted at the end

- `models/grpc`'s claim to behave like grpc-go v1.84.0 over Linux TCP (`models/README.md`, "The grpc
  model"), backed by:
  - its `MODEL:` comments;
  - `internal/grpcdifftest` (the same tests against grpc-go and the model, faults included);
  - the model's choice points' trusted bodies (six, in `TrustedCode`).
- The net extension's semantics.
- Outside the model: protobuf's boundary until pbgen, go-grpc-prometheus, otelgrpc, and etcd's
  no-refusal claim.

The gRPC driver's `grpcdriver_robust` then rests on nothing of grpc's but the model's claim.

## 7. Risks

- **`WithValue`**: the critical external dependency of C and S (§4).
- **The resolver contract**: whether etcd's manual resolver tolerates `Build` again after idleness
  (`issues/etcd-client-resolver-build-race.md` stays reachable). It must also exclude the model's
  `UpdateState` panic on a foreign config.
- **Proof size of `withRetry` and the replay buffer**: the largest single function. It is estimated
  at the top of C's range.
- **Rebuild cost**: G0 and any later model edit rebuild 10.7k modules. Model edits found during the
  proofs are batched.
- **The model may need edits** (gzip, `DialContext`): each is a `MODEL:` change with `grpcdifftest`
  evidence. It is not trusted text in Lean, but it is the model's claim, so it gets reviewed.
- **Mid-proof spec defects**: each goes in the ledger before an edit, and to Upamanyu if trusted or
  top-level.

## 8. Amendments from the independent check (#81 7339873698, the #76 lead, 2026-12-02)

That check agrees with the groups and the total. It adds three amendments, adopted here:

- **G0's done-criterion: no axiomatized type reachable from the call path.** `GeneratedProof` has 43
  types in grpc's packages whose instances are `sorry -- axiomatized type`. Those on the path are:
  - `resolver.Target` (no `net/url` import);
  - `resolver.BuildOptions`;
  - `connectivityStateManager`;
  - `ServiceConfig`, `perTargetDialOption`;
  - `clientStream`, `csAttempt`, `serverStream`;
  - 11 `balancer.*` types;
  - `grpcsync.{CallbackSerializer,PubSub}`.

  A field load from a struct that has such a field goes through its `IntoValTyped`, which depends
  on `sorryAx` (`notes/perennial-changes.md` on `quepaxa-recvown`; `DialContext.lean`'s
  `attribute [-instance]` workaround). G0's gate greps for zero such types on the path. G0 becomes
  1.5-2 sessions.

  **The gate** (2026-12-02, helper m2; `notes/axiom-review/grpc-g0-inventory.md`, M2): from the core
  axioms' entry points, the axiomatized types (`opaque T.underlying` in `Code/`, `sorry -- axiomatized
  type` in `GeneratedProof/`) the reachable functions' bodies name, directly or through the fields of
  the struct types they name:

  ```
  etc/grpc-callgraph.py . google_golang_org.grpc.NewClient google_golang_org.grpc.ClientConn.Invoke \
    google_golang_org.grpc.ClientConn.NewStream google_golang_org.grpc.ClientConn.Close \
    google_golang_org.grpc.ClientConn.Target google_golang_org.grpc.ClientConn.exitIdleMode \
    google_golang_org.grpc.Server.Serve google_golang_org.grpc.WithKeepaliveParams --axiomatized --check
  ```

  It prints `## axiomatized types named on the path …: 0` and exits 0 since 2026-12-02 (until then
  `resolver.BuildOptions`, built by `exitIdleMode`, and `net.Dialer`, built by `dialAddr`: both now
  translated, `resolver.toml`'s imports and `Net/Code/net.toml`'s `Dialer`). With `CHA=1` (every grpc
  method of an interface call's name) it adds `compress/gzip`'s `Reader` and `Writer`, on the
  compression paths, which `stuck()` excludes. The other types of the list above were translated by G0
  itself (`Target`, `connectivityStateManager`, `ServiceConfig`, the streams) or are off the path
  (`balancer.*`, `grpcsync.{CallbackSerializer,PubSub}`: the model does not use them). Static: a type
  named on an unreached branch counts; a closure call is not followed (the inventory's caveat).
- **D is 4-5 sessions** (with `url.Parse`, about 1k Lean).
- **S1 (the server transport: `transportMDRaw`, `transportPeer`, `FromIncomingContext`) moves ahead
  of K and C.** It reaches the most collections (22), the server-only theorems among them. It costs
  2.5-3 sessions. The rest of S is 6-8.
- **Sizes in Lean lines:** about 22-33k in all, for 30-40 helper-sessions. For scale, the existing
  grpc spec layer is 20.8k lines and `Net/Proof/net/http` 18.1k.
- **`v3rpc.codec_proto`** (an instance of `grpcProtoCodec`) retires with K too.
- **The wildcard form of `Serve`** (quepaxa) goes through `grpcLisAt_addr`, per accepted
  connection's local address. Check first that the net extension's `Accept` reports an address in
  `lisAccepts`.

## 9. What each core axiom still trusts (names-only callees)

From the G0 inventory (`notes/axiom-review/grpc-g0-inventory.md`, M4, 2026-12-02). A names-only function
or method (no `FuncUnfold`/`MethodUnfold` fact) is an unconstrained `GoFunc` of the semantics, not a stuck
term: each core axiom's WP is a claim about the model's translated code composed with the real Go
behavior of these callees, a trust no axiom names. The group that retires an axiom must first translate
(with bodies) the callees of its row; the order below is the groups' (§5). Most have their Go source in
`models/grpc` (`mem`, `grpcsync`, `encoding/proto`, `internal/resolver/passthrough`, `credentials/insecure`,
`internal/metadata`, `internal/grpcutil`, `peer`, `internal/status`); `net/url.Parse`, `strings`'
functions and `(*net.Dialer).DialContext` are the standard library's (Perennial's or `Net/`).

| order | axiom (group) | names-only callees it trusts, to translate first |
|---|---|---|
| 1 | `WithKeepaliveParams` (L) | `grpclog`'s `componentData.Warningf` (only for `kp.Time` < 10 s) |
| 2 | `NewClient` (D) | `net/url.Parse`; `resolver.Get`, `resolver.GetDefaultScheme`; `resolver.Target.Endpoint`; insecure's `insecureTC.Info`; `grpclog`'s `componentData.Infof`; `strings.Fields` (only on a default service config, never set) |
| 3 | `ClientConn.exitIdleMode` (D) | `internal/resolver/passthrough`'s `passthroughBuilder.Build` and its resolver's methods; `resolver.Address.Equal` |
| 4 | `ClientConn.Close`, `ClientConn.Target` (D, C) | none of their own (`Close` calls the resolver's `Close`: translated for etcd's manual resolver, names only for passthrough's, row 3) |
| 5 | `Server.Serve` (S; S1 first: the transport) | `grpcsync.Event.HasFired`/`Done`; `metadata.NewIncomingContext`; `peer.NewContext`; `grpcutil.ContentSubtype`; `strings.CutPrefix`; `metadata.MD.Copy`/`Join`/`Len`; `internal/status.RawStatusProto` and genproto's `Status.GetDetails`; `status.Newf`, `status.FromContextError`; `mem.BufferSlice`'s methods, `mem.DefaultBufferPool`; `logger.Warningf` (an unknown content-subtype); the etcd codec's methods (K); `internal/stats.combinedHandler`'s methods (2 or more stats handlers) and otelgrpc's handler's; `encoding.GetCompressor` (compressed requests only) |
| 6 | `ClientConn.Invoke` (C), `ClientConn.NewStream` (St) | `mem.BufferSlice.{Len,Free,Ref,Materialize}`, `mem.DefaultBufferPool`; `encoding.GetCodecV2`/`GetCodec` and `encoding/proto`'s `codecV2.Marshal`/`Unmarshal` (K); `internal/metadata.Validate`; `peer.NewContext`; `grpcutil.ContentSubtype`; `networktype.Get`; `(*net.Dialer).DialContext`; insecure's `Info`/`ClientHandshake`; `internal/backoff.Exponential.Backoff` (after a failed dial); `status.Newf`, `status.FromContextError`; `internal/status.{FromProto,NewWithProto}`, `Status.Proto`; `resolver.Address.Equal` |

Only on paths `stuck()` or the preconditions exclude (no translation needed for these axioms):
`compress/gzip` (compression), binarylog, channelz and tap (options no descriptor admits),
`resolver/dns` and `internal/resolver/dns` (M3's fallback only), `encoding.GetCompressor` on the client.
Cheapest with the most reach: `mem`, `grpcsync.Event`, `peer.NewContext`, `metadata.NewIncomingContext`,
`internal/metadata.Validate`, `grpcutil.ContentSubtype`, `networktype.Get`, insecure.
