# gRPC's trusted base after #81: the end state, for review

2026-12-02, zeldovich-proving-3 (track `grpc`), at coordinator-E's request (#81 7353218427): "What I
really want to review and approve is what the TCB for grpc will look like after this work (81) is
done." This note is that end state, written for a reader who knows gRPC's Go API but not the proof's
internals. The plan and estimate are in `notes/grpc-model-proof-plan.md`. The state is read against
`lean` `976a22d75a`, branch `grpc-model/2026-12-02` (the translation), and Perennial `lean`
`ef47b5178`.

**How to read it.**
- A *trusted* item is something a theorem relies on without a proof: an `axiom`, an `opaque`
  definition with a trusted docstring, a hand-written GooseLang body (`TrustedCode`), a `MODEL:` edit
  of a Go model, or a condition on the environment.
- Everything else is proved, or defined and checked by Lean.
- **"Recommended"** marks the option this note recommends wherever a decision is still open. §4 says
  how the end state differs under each alternative.

## Decision (2026-12-02, Upamanyu via coordinator-E, #81 7353359872)

**Approved: the gRPC end state is #81 plus #37.** It has no marshalling axioms: T4 ends as pbgen's
core plus the ~200-line Go model of `google.golang.org/protobuf/proto` (#37's S3 and S5).

The decisions:
- **D1:** K-a.
- **D2:** all four definitions, each with a fresh `axiom` review.
- **D3:**
  - x/net/trace by (a): the `MODEL:` edit dropping the import (tracing is off for good);
  - binarylog by **(c)**, translated and proved, so **no `GRPC_BINARY_LOG_FILTER` condition** enters the
    claim. Launch conditions go plainly in statements, and eventually into #80's environment
    primitive, never into prose claims.
- **D4, D5:** the Perennial changes, through Perennial's workflow.
- **D6, D7:** the two spec changes, through ledger entries first.
- **T3's header-list conditions** are pre-existing. They move to #80's environment primitive when that
  lands; no change now.

**The combined end state.** T1 (minus §1's binarylog edit), T2, and T3 without `GRPC_BINARY_LOG_FILTER`.
T4 after #37 is:
- pbgen's core (`models/protobuf/pbgen_core.py`, `models/pbdesc`, `models/pbcodec`);
- the Go model of `proto`;
- **no** `proto.*` axiom, `pbModelOf` registration or `*_reg` axiom.

T5 as stated. Outside gRPC, `promSrvMetrics`, otelgrpc's axiom and etcd's `noRefusalAt` stay with their
own tracks.

## 0. Summary

**Today**, grpc's family has:
- 22 axioms under `Proof/google_golang_org/grpc/**`, plus `etcdResolver_grpc` in client/v3;
- 14 trusted opaques: 12 in grpc's files, and 2 in `Proof/context/LibKeys.lean` that describe what
  grpc's transport makes.

Each of the three "core" axioms (`Server.Serve`, `ClientConn.Invoke`, `ClientConn.NewStream`) is a
whole description of gRPC's behaviour, taken on trust.

**After #81** (recommended options), what remains trusted about gRPC is:

| # | trusted item | kind | size |
|---|---|---|---|
| T1 | `models/grpc` behaves like grpc-go v1.84.0 over Linux TCP, as the program observes it | the model's claim (§1), backed by `grpcdifftest` | the Go model: grpc-go's code with 65 `MODEL:` edits, plus 2 proposed |
| T2 | the model's six choice points have any value | `TrustedCode/google_golang_org/grpc.lean` | 6 short GooseLang bodies |
| T3 | environment conditions of the claim | the README's claim | 3 env variables, insecure credentials only, default header-list limit |
| T4 | protobuf's marshalling of each message type | today's protobuf boundary, until pbgen (#37) | 2 axioms plus 1 registry, and the per-type registrations |
| T5 | what Perennial and the net extension already trust | inherited | the net extension's semantics; goose; reflectlite's `Comparable` model (new, landed) |

**Not gRPC's, but reached by the same theorems, and kept by their own tracks:**
- `otelgrpc.NewServerHandler` (otel);
- `promSrvMetrics` (go-grpc-prometheus);
- `etcd_noRefusal`/`noRefusalAt` (etcd's server claim).

**No top-level statement changes its text** (§5). One top-level premise, `grpcRepliesFit`, changes
from opaque to defined.

## 1. The model and its claim (T1)

`models/grpc` is grpc-go v1.84.0, the packages a program here reaches, as the Go module
`google.golang.org/grpc`, put in place by a `replace` in model builds only. It keeps grpc-go's code and
API, and replaces only the HTTP/2 transport and connection management:
- `model_transport.go`, `model_wire.go`: one stream per connection, length-prefixed frames carrying
  grpc-go's own header fields and messages;
- `model_clientconn.go`: no balancer, subchannels or picker; any reported address may be dialed.

It is translated by Goose **with its bodies** (on `grpc-model/2026-12-02`; since 2026-12-02 the whole
package). Every proof of `Invoke`, `NewStream` and `Serve` is a proof about this code.

**The trusted claim** (`models/README.md`, "The grpc model", verbatim in substance):
- **The claim:** every behavior of grpc-go v1.84.0 over Linux TCP, as the program observes it (what
  handlers run with which requests, metadata, deadlines and contexts; what calls and streams return;
  which program callbacks run), is a behavior of the model. It does not claim wire compatibility:
  both ends run the model.
- **Over-approximations** (the model has more behaviors):
  - a stream not yet dispatched may be refused (`REFUSED_STREAM`, as `MaxConcurrentStreams` and
    GOAWAY do), and a refused first attempt is retried transparently;
  - a connection failure before a stream's status ends it with any non-OK code;
  - any address reported since the resolver's build may be dialed;
  - a fail-fast RPC may fail with `Unavailable` at its pick;
  - the ClientConn may go idle whenever no RPC is active;
  - a header list over the receiver's 16 MiB limit ends its stream in any of grpc-go's ways.
- **Outside the model** (the model panics with a `NotModelled` value, so a proved program never does
  these):
  - transport credentials other than insecure;
  - a service config other than `{"loadBalancingPolicy": "round_robin"}`;
  - compression, client stats handlers, binary logging, `InTapHandle`;
  - a non-default server buffer pool, `Server.ServeHTTP`;
  - a unix address with a custom dialer.
- **Simplifications** (visible only as stated):
  - one stream per connection, observable only through a connection's addresses and a server stats
    handler's per-connection events (etcd's otelgrpc handler ignores them);
  - no HTTP/2 framing, no server workers;
  - `RegisterService` skips grpc-go's reflection check of the handler's type (generated code cannot
    fail it).

**Evidence: `models/internal/grpcdifftest`** (`run.sh`). The same 36 tests run against real grpc-go
v1.84.0 and against the model, and both must pass:
- unary calls, metadata and headers;
- handler errors, unknown methods and services;
- deadlines, cancellation, size limits;
- `Unavailable`, `WaitForReady`, missing credentials, reconnects;
- cuts and blackholes mid-call and mid-stream;
- `Stop`, `GracefulStop`, `Close`;
- interceptors; server, client and bidi streams; stream deadlines;
- health, the manual resolver, per-RPC credentials' audience;
- the header-list limit; stats-handler events; QuePaxa's service.

It also runs `TestAtMostOnce` (every handler runs at most once per call) with the model's choices
random (`GRPC_MODEL_CHOOSE=random`: refusals, idleness, fail-fast failures, any failure code, any
address). And it builds etcd, its dependencies and the kits against the model; `--etcd` also runs
etcd's gRPC examples over it.

**The `MODEL:` edits.** There are 65 marked lines in 14 files (`models/diff.py grpc` computes the
whole difference). By kind:

1. **The replaced transport and connection management** (the three `model_*.go` files, `server.go:52,
   949, 988`, `stream.go:42, 296, 320, 466, 479, 561-562, 621, 957, 963`, `clientconn.go:43, 119,
   392, 471, 536, 626, 631`). These say which grpc-go function each model function stands for:
   - the stream's head is written on the attempt's own connection;
   - no retry policy (no service config is applied);
   - the ClientConn's idleness is the model's.
2. **Options outside the model panic when applied** (`server.go:536, 559, 665`,
   `dialoptions.go:89, 93, 815`, `stream.go:387`): tap handles, binary logging, buffer pools, channelz,
   compressors. A proved program never applies them.
3. **Fields and hooks of unmodelled features removed** (`server.go:88, 156, 166, 184, 688, 884`,
   `dialoptions.go:60, 81, 91, 334, 364`, `model_transport.go:92`, `server.go:1191`,
   `stream.go:502, 784`): channelz, binary logger, buffer pool (always the default), the backoff kept
   as a timing.
4. **Behaviour-preserving rewrites for Goose**, each with a Go test of equivalence:
   - `model_transport.go:304`: `strings.LastIndex` as a loop;
   - `internal/mem/buffer_pool.go:102, 126`: `slices.Compact` as a loop;
   - `mem/buffer_slice.go:260`: a labeled `continue` removed;
   - `health.pb.go:73`: the enum's `String` as a switch;
   - `rpc_util.go:778, 1145, 1147`, `clientconn.go:74`: type renames.
5. **Scope statements:**
   - `server.go:752`, the reflection check;
   - `server.go:1047`, `ServeHTTP` not modelled;
   - `service_config.go:130`, only round robin's config;
   - `model_wire.go:15, 112`, `model_transport.go:262, 524, 1147`: the 16 MiB header-list limit
     (finding F1) and the way an over-limit head ends its stream, the model's choice.
6. **Proposed, recommended for §4's decision D3:**
   - `internal/binarylog`'s `init` no longer reads `GRPC_BINARY_LOG_FILTER` (`binLogger` stays nil);
     the claim adds "`GRPC_BINARY_LOG_FILTER` unset".
   - grpc's `trace.go` no longer imports `golang.org/x/net/trace`. `EnableTracing` is false for good,
     so the import's only effect was its `init` registering `/debug/requests` and `/debug/events` on
     `http.DefaultServeMux`. The claim adds "the program does not rely on those handlers".

## 2. What stays trusted, item by item

### T2. The six choice points (`TrustedCode/google_golang_org/grpc.lean`)

These are the model's only hand-written GooseLang. Each allows every value its Go comment calls
arbitrary; their Go bodies (the common case, or random) are among those values. Where the arbitrary
value is out of range they diverge, which partial correctness allows.

```lean
def modelChoose.impl : val := λ: <>, ArbitraryInt =⟨go.uint64⟩ #(W64 0)      -- any bool
def modelChooseN.impl : val := λ: "n",                                        -- any index < n; 0 if n ≤ 0
  if: "n" ≤⟨go.int⟩ #(W64 0) then #(W64 0) else
  let: "i" := ArbitraryInt in
  if: #(W64 0) ≤⟨go.int⟩ "i" then (if: "n" ≤⟨go.int⟩ "i" then diverge else "i") else diverge
def modelChooseLength.impl : val := λ: "n",                                   -- any non-negative int
  let: "i" := ArbitraryInt in if: #(W64 0) ≤⟨go.int⟩ "i" then "i" else diverge
def modelChooseMessage.impl : val := λ: "def" "variants", fmt.arbitraryString #()   -- any string
def modelChooseAddr.impl : val := λ: "p" "addrs",                             -- any index < len(addrs)
  let: "n" := len "addrs" in let: "i" := ArbitraryInt in
  if: #(W64 0) ≤⟨go.int⟩ "i" then (if: "n" ≤⟨go.int⟩ "i" then diverge else "i") else diverge
def modelNoteDial.impl : val := λ: "p" "addr", (λ: "ok", #())                 -- records nothing
```

(`diverge` is `(rec: "d" <> := "d" #()) #()`.) `modelChooseAddr`'s Go body plays round robin over the
recently healthy addresses, and `modelNoteDial` feeds it. The model ignores both and allows any
address, which is an over-approximation of the claim.

### T3. Environment and launch conditions (the claim's)

- `GRPC_GO_EXPERIMENTAL_ENABLE_8KB_DEFAULT_HEADER_LIST_SIZE` is not `true`. With it set, grpc-go
  refuses header lists at 8 KB.
- No `MaxHeaderListSize` option other than the default.
- Recommended for D3: `GRPC_BINARY_LOG_FILTER` unset.
- Insecure transport credentials only. Anything else panics `NotModelled`, so it is not a premise
  but a program the proof cannot cover.

grpclog's `GRPC_GO_LOG_*` variables need no condition: `newLoggerV2`'s reading of them is translated
and proved (it needs D4's Perennial change).

### T4. The protobuf boundary (recommended K-a; until #37's pbgen work)

gRPC's codec, `encoding/proto`'s `codecV2`, is grpc-go's code: `proto.Size`, then
`MarshalAppend{UseCachedSize}`, then `proto.Unmarshal`. Under K-a it is proved over protobuf's existing
boundary, which is already in the trust base for raft and the WAL:

```lean
axiom proto.MarshalPb.wp_proof   -- spec: for a type registered in pbModelOf at instance I,
  ∀ I, pbModelOf GF I.data.ty = some I → ∀ l c, I.data.marshals (I.data.modelOf c) → I.data.size c < 2^48 →
  {{ isPkgInit proto ∗ I.data.roC l c }} proto.Marshal (l as *T)
  {{ d, RET (d, nil); d ↦* pbEncC I c ∗ ownSliceCap d 1 ∗ ⌜l ≠ null → d ≠ nil⌝ }}
axiom proto.UnmarshalPb.wp_proof -- decoding: the bytes of an encoding decode to it; on success a
                                 -- decoded value of a wire-valid model (UnmarshalPb.lean)
opaque pbModelOf : go.GoType → Option (PbTypeC GF)   -- the registry; only registrations say anything
axiom pb<Msg>C_reg : pbModelOf GF <Msg>.ty = some pb<Msg>C   -- one per message type
```

- **What disappears:** grpc's own registries (`grpcReqModelOf`, `grpcRepModelOf`, `streamReqModelOf`,
  `streamRepModelOf`) and `grpcProtoCodec` become **definitions** from `pbModelOf`.
- **What gets re-keyed:** etcd's ~32 `pb*T_reg`, the driver's 4 `pbStringValue*Reg` and QuePaxa's 6
  `*T_reqReg`/`*T_repReg` become `pb*C_reg` registrations of the same messages. That changes their
  text but not what they assert (that a type's model is what protobuf does), and each gets an
  `axiom` review.
- **Later, under #37's S3/S5:** pbgen emits per-type marshalling methods, and a ~200-line Go model of
  `google.golang.org/protobuf/proto` dispatches to them. The registrations then become proved facts.
  What is left is pbgen's core (`pbgen_core.py`, `pbdesc`, `pbcodec`) and that model, which is
  already the trust base's stated end for protobuf. That work is #37's, not #81's.

### T5. Inherited from Perennial and the net extension

- **The net extension's semantics** (`GooseLang/Ext/Net`): TCP connections as byte streams, with
  `Dial`, `Listen`, `Accept`, `Read`, `Write`, `Close`, deadlines and cuts. This is already the trust
  base of every networked result here.
- **Goose itself** (the translator). This work found and fixed one gap: slice bounds and `make` sizes
  of non-`int` type were stuck. The fix is in Perennial `ef47b5178`, approved; the etcd-grove pin bump
  is in progress (`pin-slicebounds/2026-12-02`).
- **`reflectlite.rtype.Comparable`'s Go model** (Perennial `eb2ce8e04`, landed and independently
  reviewed). It is what `context.WithValue` needs, and `WithValue` is now real Go, proved.
  - grpc's context keys (`peerKey{}`, `mdIncomingKey{}`, `rpcInfoContextKey{}`, …) go through it.
  - Its one inherited caveat: a downstream trusted type's hand-written underlying type is read as
    written. That goes to Upamanyu separately.
- **Recommended for D5, for `url.Parse` (grpc's `parseTarget`):** a Perennial change translating
  `internal/godebug` and `net/netip`'s initializers. If D5 is instead (a), it is two new initializer
  axioms; see §4.
  - **Reversed in part (etcd-grove#94 batch C, 2026-12-16, coordinator-E 7780689502):** D5 as landed kept
    `internal/godebug` and `net/netip` out of `net/url`'s `imports` (size). `Code/net/url.toml` now imports
    them, so that `net/url`'s `Assumptions` pin `parseHost`'s four callees (opaque `godebug.Setting.Value`/
    `IncNonDefault`, `netip.ParseAddr`/`Addr.Is4`): godebug's `init.0` is a trusted no-op model, netip's
    `z4`/`z6noz` are `[[skip]]`ped (`notes/axiom-review/pinC-boot.md`). (Since 2026-12-24 netip's bodies and
    both sentinels are translated, over the model of `unique`.)
- **D4:** `strings.EqualFold` with `unicode.SimpleFold` (grpclog's init), as a Perennial change. It
  is real Go, proved, so it adds no trust once landed.

## 3. What retires

**Status after #81 under the recommended options.** "Proved" means a theorem over the translated
model. "Defined" means the trusted text becomes a Lean definition that a proof checks.

### The 22 axioms

| axiom | today says | after #81 | why, or why kept |
|---|---|---|---|
| `grpc.Server.Serve.wp_proof` | the server serves its table; handlers run under their specs | **proved** (group S, St) | over the model's `Serve` → `handleRawConn` → `processRPC`, and the call library |
| `grpc.ClientConn.Invoke.wp_proof` | a unary call meets the method's spec | **proved** (C) | over `invoke`, `clientStream`, the client transport |
| `grpc.ClientConn.NewStream.wp_proof` | a stream meets its spec | **proved** (St) | |
| `grpc.NewClient.wp_proof` | a ClientConn at the target's addresses | **proved** (D) | needs `url.Parse` (D5) |
| `grpc.ClientConn.Close.wp_proof` | returns; the connection is closed | **proved** (C, D) | |
| `grpc.ClientConn.Target.wp_proof` | returns a string | **proved** (D) | |
| `grpc.WithKeepaliveParams.wp_proof` | an option of kind keepalive | **proved** (L) | needs grpclog's `Warningf` spec (D4/D6) |
| `grpcConn`, `grpcConn_persistent` | the ClientConn (an abstract resource) | **defined** (D) | the ClientConn's invariant |
| `grpcResolverAt` | a resolver builder's addresses | **defined** (D) | the builder's contract; `etcdResolver_grpc` proved with it |
| `grpcWrotePeer` | a peer grpc wrote prints | **defined** (C) | `Addr`/`LocalAddr` are `*TCPAddr`, `AuthInfo` nil or insecure's |
| `grpcStatsHandlerOk` | a stats handler adds no value under etcd's keys, lets calls run | **defined** (S) | the contract `processRPC` needs; otelgrpc's axiom (not #81's) then promises a checked property |
| `grpcProtoCodec` | a codec is protobuf's | **defined** (K-a) | `codecV2`, or a `CustomCodec` over it |
| `grpcSrvAtLis` | the server bound to its listener (from `etcd_noRefusal`) | **defined** (S) | `grpcSrvNew … ∗ netListenerAt`; `etcd_noRefusal` (etcd's) then promises a checked resource |
| `grpclog.SetLoggerV2.wp_proof` | returns | **proved** (L) | needs its pre to name the logger cells (D6: a spec change, not top-level) |
| `grpclog.initFuncsOk` | grpclog's `init` returns | **proved** (L) | needs `strings.EqualFold` (D4) |
| `metadata.FromOutgoingContext.wp_proof` | outgoing metadata | **proved** | **done** on `grpc-model` |
| `metadata.AppendToOutgoingContext.wp_proof` | appends outgoing metadata | **proved** (L) | `WithValue` (landed) |
| `metadata.FromIncomingContext.wp_proof` | incoming metadata | **proved** (S) | over the defined `transportMDRaw` |
| `peer.Peer.String.wp_proof` | `String` of a peer grpc wrote returns | **proved** (L) | needs its pre to include `isPkgInit fmt` (D7: a spec change, not top-level) |
| `promSrvMetrics`, `promSrvMetrics_persistent` | go-grpc-prometheus's metrics | **kept** | not gRPC: go-grpc-prometheus, the prom-mw track |
| (client/v3) `etcdResolver_grpc` | etcd's resolver meets `grpcResolverAt` | **proved** (D) | over the translated `resolver/manual` |

### The 14 opaques

| opaque | after #81 | note |
|---|---|---|
| `grpcCliPI`, `grpcSrvPI` (the connection protocols) | **defined** as `grpcCliP`/`grpcSrvP` (W5) | the call library, already proved, sealed |
| `grpcConnOptsRaw`, `credsYieldRaw`, `grpcConnClosedRaw` | **defined** (D, C) | parts of the ClientConn's invariant |
| `grpcReqModelOf`, `grpcRepModelOf`, `streamReqModelOf`, `streamRepModelOf` | **defined** from `pbModelOf` (K-a) | the per-type trust moves to T4's registrations |
| `grpcRepliesFit` | **defined** (K) | a top-level premise: §5 |
| `metadata.transportMDRaw`, `peer.transportPeer` | **defined** (S) | what the server transport's `operateHeaders` makes |
| `noRefusalAt`, `noOtherRefusalAt` | **kept** | etcd's claim that its server never refuses (decision E's rest), not gRPC's |

### quepaxa's additions

| item | after #81 |
|---|---|
| `grpc.ClientConn.exitIdleMode.wp_proof` | **proved** (D) |
| opaque `grpcConnFresh` | **defined** (D) |
| QuePaxa's 8 message axioms (#82) | per #82's decision: `cbEncC_ok`/`pbClientBatchC_reg` with #37's S3; the 6 `*T_reqReg`/`*T_repReg` re-keyed in K-a, then proved with #37's S3 |

**Added by #81 (recommended options):** T2's six choice points, the two proposed `MODEL:` edits, and
one environment condition. **No axiom is added.**

## 4. The open choices, and the end state under each

| decision | recommended | end-state TCB under it | under the alternative(s) |
|---|---|---|---|
| **D1, the codec route** | K-a: grpc's codec proved over `proto.MarshalPb`/`UnmarshalPb`, registries defined from `pbModelOf` | T4 as above: protobuf's existing 2 axioms and registrations; grpc's 4 registries and `grpcProtoCodec` gone | K-b: two **new** axioms (`codecV2.Marshal`/`Unmarshal` over grpc's own registries); the 4 registries and ~42 `*T_reg` stay as they are, a second protobuf boundary beside T4 |
| **D2, four definitions** (`grpcRepliesFit`, `grpcSrvAtLis`, `grpcStatsHandlerOk`, `grpcWrotePeer`) | define all four | no opaque or axiom left for them; `etcd_noRefusal` and otelgrpc's axiom (other tracks) promise checked properties; `grpcRepliesFit` checked | without them `Serve`/`Invoke` cannot be proved: they stay axioms, and the core of #81 does not happen |
| **D3, binarylog and x/net/trace initializers** | (a) the two `MODEL:` edits, plus the `GRPC_BINARY_LOG_FILTER` condition | §1's edits 6; nothing in Lean | (b) 4 new init axioms (`opaqueInitsOk`/`initFuncsOk` of both packages); (c) none, but about 2-3 sessions to translate and prove regexp parsing and `http.HandleFunc` on the default mux |
| **D4, `strings.EqualFold`** (grpclog's init) | a Perennial change (in progress), real Go proved | nothing added | keep `grpclog.initFuncsOk` as an axiom |
| **D5, `url.Parse`** (`NewClient`'s target parsing) | (c) a Perennial change translating `internal/godebug` and `net/netip`'s initializers | nothing added (real Go) | (a) 2 new initializer axioms (godebug's `init`, netip's `unique.Make` variables); (b) a Go model of `internal/godebug` (trusted model code) |
| **D6, `SetLoggerV2`'s pre** | spec change (ledger): pre `isPkgInit grpclog ∗ ownInitLb g σ0`, as SpecPlan's; its one caller (k8s etcd3's init) has both | proved; no trust | keep the axiom |
| **D7, `peer.Peer.String`'s pre** | spec change (ledger): `grpcPeerBuf p` also gives `isPkgInit fmt` (the zero peer's `String` calls `fmt.Fprintf`) | proved; no trust | keep the axiom |

The goose slice-bounds fix (approved, Perennial `ef47b5178`) and `context.WithValue` (landed,
`eb2ce8e04`) are no longer open.

## 5. The statements

- **No top-level statement's text changes** under any option above: not etcd's (`etcd_safe`, the
  single-process theorems), k8s's, QuePaxa's, nor `grpcdriver_robust`.
- **One top-level premise changes meaning:** `grpcRepliesFit`. Its text is unchanged, but the opaque
  becomes a definition of what its docstring says: every reply a handler of the served table returns
  encodes below `grpcReplyMax`. It appears in etcd dist (`EtcdEnv`), putget, putgetk, k8s dist and k8s
  all.
  - It stays false of etcd under one workload (`issues/etcd-txn-keysonly-reply-alloc-panic.md`), as
    today.
  - It becomes checkable instead of trusted text.
- **Spec changes that are not top-level** (ledger entries before any edit):
  - D6, `SetLoggerV2`'s pre;
  - D7, `peer.Peer.String`'s pre;
  - possibly an arm of `grpcInvokerOk` for the bare `io.EOF` after a failed replay (grpc/grpc-go#9443),
    checked on paper first.
- **Not #81's:** `context.WithValue.wp_proof` (the main tree's, not the landed Perennial one) stays an
  axiom. Retiring it needs a statement change (its `Value` clause), which comes back to Upamanyu
  separately.

## Decisions after the approval (2026-12-02/03)

All are from coordinator-E for Upamanyu on #81 unless noted.

- **D3, binarylog → (d) with #80** (7357023897, 7361614500).
  - The environment is part of each machine's state: Perennial `3d7ac3016`, landed.
  - binarylog's `init` is proved on the path where `GRPC_BINARY_LOG_FILTER` is `""`, a plain statement line in 10 statements.
  - `opaqueInitsOk` narrows to 7 entries (7364495166): the four constant `regexp.MustCompile` patterns, and three initializers whose types name the untranslated `grpc_binarylog_v1`. Those three are retired when that package's descriptor initializer is translated (#37's route).
  - `ETCD_VERIFY` becomes `σ.env go!"ETCD_VERIFY" = go!""`.
  - `Crash.env` is a deployment assumption, which the harness meets by snapshotting the environment once per run.
- **D4: `strings.EqualFold` is a goto-free Go model in Perennial** (`ba342df2e`). The goose `goto` translation was declined (7354280843).
- **D5: `url.Parse` is proved over real code** (landed). The premise `parseOk raw` sits on its spec, and a no-op initializer for `urlstrictcolons` replaces its skip (decided by the track under the standing rule 7357657342).
- **The credentials gap** (landed, 7355829404). `NewClient` requires the last credentials option to be insecure. It was a defect in our axioms, not in grpc-go: `notes/axiom-review/grpc-creds-peer.md`.
- **M1** (landed, 7362838555). `modelChooseMessage` narrows to `def` or one of `variants`, because "any string" made `Invoke`'s error arm false. The inventory and the fresh review are `notes/axiom-review/grpc-g0-inventory.md` and `grpc-g0-invoke-review.md`.
  - **Latent hole to keep closed:** a handler setting the `grpc-status-details-bin` trailer can replace the client's message.
- **K (7365045591): K-a follows #37's S5.**
  - The gRPC message types (etcd's ~32, `StringValue`, QuePaxa's 6) get per-type `PbModelC` models in S5.
  - S5 also adds the owned-message `Size` and cached-marshal variants, `UnmarshalPb` into a reused message, `protoadapt.MessageV2Of`, and `mem`'s buffer specs. `send` is not frozen.
  - `grpcProtoCodec` becomes a semantic definition: the codec's `Marshal`/`Unmarshal` meet the Pb specs.
  - **`v3rpc.codec_proto` stays a simple axiom** about etcd's v0 codec. Its retirement route: translate golang/protobuf v1's `Marshal`, or move etcd's codec onto `codecV2`, a fork change that needs a demonstrated reason.
- **D2 is rescoped to three definitions:** `grpcSrvAtLis`, `grpcStatsHandlerOk`, and `grpcWrotePeer` (landed).
  - **`grpcRepliesFit` stays opaque.** Its meaning is "the served table's replies fit". A closed definition would be false of etcd (`issues/etcd-txn-keysonly-reply-alloc-panic.md`).
  - When the core `Serve` proof is done, its parameterized replacement (over the served table) goes to Upamanyu as a statement change.
- **What each core axiom still trusts until its group lands:** the names-only callees on its path (`notes/grpc-model-proof-plan.md` §9). They are part of this end state's interim trust.
