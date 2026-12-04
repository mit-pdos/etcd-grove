# Inventory: grpc's core trust-boundary axioms against the translated model (G0, #81)

Made 2026-12-02 on `grpc-model/2026-12-02` at `d2fddd9483` (helper `inv` of the grpc track lead,
session zeldovich-proving-3; read-only: `models/grpc/*.go`, `Code/google_golang_org/grpc*`,
`TrustedCode/google_golang_org/grpc.lean`). Committed with the follow-up of its mismatches (helper m2, same
day): M1 fixed in the trusted text (approved, #81 7362838555), M2 fixed in the translation, M4's list in
`notes/grpc-model-proof-plan.md` ("What each core axiom still trusts"), M5's docstrings; the sections
"Follow-up" and "Choice points" at the end say what changed. The tables below are as found.
`grpc-leaves/2026-12-02` **is merged** into grpc-model (`git merge-base --is-ancestor` holds), so
`NewClient`'s text below already has the credentials narrowing (`⌜dialCredsInsecure ds⌝`, `ca5125d57c`).

## How the Lean semantics treats an untranslated callee (it is NOT stuck)

`FuncResolve f ts` always steps to `#(functions f ts)` (`Perennial/Golang/Defn/PostLang.lean:418`), and
`MethodResolve t m` to `#(methods t m rcvr)`. A translated function's value is pinned only by the
package's `Assumptions` (`f_unfold : FuncUnfold f [] f.impl`, `ptr_M_unfold : MethodUnfold …`). A
names-only function or method has no such field, so its value is an **unconstrained** `GoFunc` of the
semantics, not a stuck term. An axiom whose code path reaches one therefore makes no stuck-path
claim. It makes a WP claim that holds only for semantics where that callee behaves as its Go source.
That is an implicit trust in each such callee, the same footing as every older names-only axiom (before
G0 the whole of `NewClient` was such a value). It is not a falsity of the model. The list of such
callees per axiom is below. They are the trusted surface that each axiom now carries beyond the model's
code.

Things that are different:
- `stuck()` is `Panic "not modelled"`. A WP through it is false.
- A composite literal of an **axiomatized type** (opaque `underlying`) has no derivable step rule. That
  is G0's own done-criterion, §8 of `notes/grpc-model-proof-plan.md`.
- The trusted choice points' bodies (`TrustedCode/google_golang_org/grpc.lean`) are the model's
  behaviors. Where they are wider than Go's, an axiom true of grpc-go can be false of the model.

Method: a static call graph over the GooseLang (`etc/grpc-callgraph.py`, committed with this note). It covers `FuncResolve` and
`MethodResolve`, resolves aliases, and lists interface calls separately (no closure-call edges). Its runs
(not committed: rerun it) were without class-hierarchy expansion and with it (`CHA=1`). Then each `stuck()` site
and each choice point on a path was read against the axiom's precondition.

## Table

| axiom / predicate | code path in `models/grpc` | holds of the translated model? | notes / evidence |
|---|---|---|---|
| `grpc.NewClient.wp_proof` | `clientconn.go:122-190` `NewClient`; `:698` `initParsedTargetAndResolverBuilder` → `:740` `parseTarget` (`url.Parse`), `:670` `getResolver`; `:302` `validateTransportCredentials`; `:817` `initAuthority`; `dialoptions.go:727` `defaultDialOptions`; the option closures (`dialOptFnOk`) | **Yes, modulo names-only callees.** One imprecision: see M3. | The stuck points in `NewClient` (`:181` client stats handlers, `:184` compression, and `parseServiceConfig` `service_config.go:140` via `defaultServiceConfigRawJSON`) are excluded. `dialOptsAt` → `dialOptFnOk` → `dialOptsKeep` says every option keeps every field but its own, and the defaults have none of them. `globalDialOptions` and `globalPerTargetDialOptions` are empty at init, and no spec lets a program append to them. Insecure credentials (`dialCredsInsecure`, r3/r4: `grpc-creds-peer.md`, "sound with caveats"). `block ↦□ false` (`grpc-dial-b.md`, h64 review). **Names-only reached:** `net/url.Parse`, `resolver.Get`, `resolver.GetDefaultScheme`, `resolver.Target.Endpoint`, `insecureTC.Info` (insecure translates only `NewCredentials` and `info.AuthType`), `logger.Infof` (grpclog `componentData`), `strings.Fields` (only on a default service config, which is never set). |
| `grpc.ClientConn.Target.wp_proof` | `clientconn.go:552` `return cc.target` | **Yes** | No callee. |
| `grpc.ClientConn.Close.wp_proof` | `clientconn.go:633-658`; `model_clientconn.go:215` `ccr.close` → `Resolver.Close`; `clientTransportStream.closeStream` per stream | **Yes** | It is idempotent: a second `Close` returns `ErrClientConnClosing`, and the post `grpcConnClosed` still holds (`cc.streams = nil` for good). `Resolver.Close` is dynamic. For etcd's manual resolver it is translated (`grpc3-resolver-close.md`); for passthrough it is names-only. |
| `grpc.ClientConn.exitIdleMode.wp_proof` | `model_clientconn.go:158-196`: `resolver.BuildOptions{…}` literal (`:179`), `cc.resolverBuilder.Build` (passthrough: `internal/resolver/passthrough`), `ccResolverWrapper.UpdateState` `:105` → `update` `:76` | **Model logic yes** (`noErr`: passthrough Build errs only on an empty endpoint; `grpcConnFresh` excludes `errConnClosing`; a nil service config never hits the stuck at `:108/:111`). **Translation: no** (M2). | **M2:** `resolver.BuildOptions` is an axiomatized type (`GeneratedProof/google_golang_org/grpc/resolver.lean`: `sorry -- axiomatized type`; `Code/…/resolver.lean:109` `opaque BuildOptions.underlying`), and the code builds one at `:179`. **Names-only:** `passthroughBuilder.Build` and the passthrough resolver (passthrough translates only `init.0`, `Scheme`, `scheme`), `resolver.Address.Equal`. Evidence: `grpc-dial-b.md` §2. |
| `grpc.ClientConn.Invoke.wp_proof` | `call.go:33` → `:69` `invoke` → `stream.go:284` `newClientStream` (`onCallBegin`, then `exitIdleMode`) → `:326` `newClientStreamWithParams` → `:659` `withRetry` and `csAttempt`; `model_clientconn.go:279` `getTransportConn` → `:388` `dialAddr`; `model_transport.go` client stream, reader, `recvQueue`; `rpc_util.go:813` `encode`, `:1052` `recv` | **No, as translated** (M1). Otherwise yes, modulo M2 and the names-only callees. | **M1:** the trusted body of `modelChooseMessage` (any string) lets a transport failure carry a handler's or a refusal's description; see below. The stuck points are excluded. `stream.go:384` compression needs a `UseCompressor` call option, and `grpcOptOk` admits only `grpcScalarOptTys` and `Peer`. `dialAddr`'s `:397` unix with a custom dialer and `:414` non-insecure credentials are unreachable: no descriptor sets `Dialer`, and NewClient requires insecure credentials. `UpdateState`'s `:108/:111` are excluded by `grpcResolverAt` (etcd's config is `cc.ParseServiceConfig` of round_robin). **Names-only on the core path:** `mem.BufferSlice.{Len,Free,Ref,Materialize}` (every send and receive: `encode`, `msgHeader`, `recv`; mem translates only init/pool helpers), `mem.DefaultBufferPool`, `encoding.GetCodecV2`/`GetCodec` (every call: `getCodec`) and `encoding/proto` `codecV2.Marshal`/`Unmarshal` (dynamic; group K), `internal/metadata.Validate` (every `newClientStream`), `peer.NewContext` (every attempt), `grpcutil.ContentSubtype` (every response head), `networktype.Get`, `(*net.Dialer).DialContext` (every dial: not in `Net/`), `insecureTC.Info`/`ClientHandshake`, `internal/backoff.Exponential.Backoff` (after a failed dial), `status.Newf` (RST and oversized payload), `status.FromContextError`, `internal/status.{FromProto,NewWithProto}`, `Status.Proto`, `resolver.Address.Equal`. `strings.ToLower` has its own axiom. Evidence: `s2-interface.md` (C1-C3 are about the defined protocols, not this text); grpcdifftest `grpc_test.go` (TestUnary … TestManualResolver), `faults_test.go`, `headerlimit_test.go`. |
| `grpc.ClientConn.NewStream.wp_proof` | `stream.go:255` → `newClientStream` (the stream branch, the watcher goroutine), `clientStream.{SendMsg,RecvMsg,CloseSend,Header,Context}` | **Creation: yes, modulo M2 and the names-only callees.** Stream errors: check M1. | `streamCallOptsOk` admits scalar options, `Peer` and etcd's `retryOption` (an `EmptyCallOption`: `before` returns nil), so the compression stuck point is not reached. `cliStreamErr`/`grpcErrShape` make no description claim, so M1 does not falsify the creation post. Whether `cliStreamIs`'s per-message errors claim handler descriptions must be checked against M1. Names-only: the same set as `Invoke`. |
| `grpc.Server.Serve.wp_proof` | `server.go:864` `Serve` → `:952` `handleRawConn` → `:990` `serveStreams` → `model_transport.go:903` `HandleStreams` → `:963` `operateHeaders` → `server.go:1296` `handleStream` → `:1176` `processRPC` (stream: `processStreamingRPC`); `:1362` `WriteStatus`; `:1478` `getCodec` | **Yes, modulo names-only callees** (and the trusted protocols). | `grpcSrvNew`/`srvOptsIs` (W1, a definition over the model) fix creds, cp and dc nil, the codec nil or a `codecV0Bridge` of a `grpcProtoCodec`, no unknown-stream handler and no wrapper. The tap, binary-log and buffer-pool fields are gone from the model. So the `NewServer` stuck points (`server.go:539,562,668,708,711`) are not on Serve's path. The one stuck point the graph reaches is `proto.modelOf` via `writeEarlyAbort`/`WriteStatus` → `proto.Marshal`. It needs a status with details, and the server makes none (`status.New`/`Newf`). Decompression (gzip) needs a `grpc-encoding` header, which only a non-grpc writer sends: excluded by the opaque `grpcCliPI`. **Names-only on the core path:** `grpcsync.Event.{HasFired,Done}` (Serve's first lines and every connection; grpcsync translates only `NewEvent`), `metadata.NewIncomingContext` (every stream), `peer.NewContext` (every connection), `grpcutil.ContentSubtype`, `mem.*` (as for Invoke), `encoding.GetCompressor` (compressed requests only), `internal/status.RawStatusProto` and genproto `Status.GetDetails` (every `WriteStatus`), `metadata.MD.Copy`/`Join`/`Len` (header and trailer writes), `status.Newf`, `status.FromContextError`, `strings.CutPrefix` (every `handleStream`), `logger.Warningf` (an unknown content-subtype), the etcd codec's methods (`v3rpc.codec` type only: under `codec_proto`), `internal/stats.combinedHandler.*` (2 or more stats handlers: `srvStatsIs` admits them), otelgrpc's handler methods. Evidence: `phase7-switch.md`, `s2-interface.md`, `grpc-start-replies.md`; grpcdifftest `stats_test.go`, `quepaxa_test.go`. |
| `grpc.WithKeepaliveParams.wp_proof` | `dialoptions.go:583-591` | **Yes, modulo one names-only callee** | The closure sets only `copts.KeepaliveParams`, which matches `dialOptsKeep .keepalive`. For `kp.Time < internal.KeepaliveMinPingTime` (translated, 10 s) it calls `logger.Warningf`, a `componentData` method (names-only). The precondition admits any `kp`. |
| `grpcConn`, `grpcConn_persistent` | the `ClientConn` struct, `cc.mu`, `idleMu`, `ccResolverWrapper` (`model_clientconn.go:58-147`) | **Consistent** (an axiomatized `IProp` plus a persistence law; it is producible only by `NewClient`) | Persistence fits: closing is monotone (`cc.streams = nil` for good), and `addrs` accumulate. What `Invoke`, `Close` and `Target` claim through it is checked in their rows. |
| `grpcProtoCodec` (Prop) | `codec.go` `codecV0Bridge` → the codec's `Marshal`/`Unmarshal` | **Consistent** (a property of names-only methods) | `srvOptsIs` uses it in the `codecV0Bridge c` form (`CustomCodec`, `server.go:367`). The bridge is translated; `c`'s methods are names-only. Group K. |
| `grpcResolverAt` (IProp) | `ccResolverWrapper.{UpdateState,NewAddress,ReportError,ParseServiceConfig}` (`model_clientconn.go:105-141`); `exitIdleMode`'s `Build`; `enterIdleMode` (a `modelChoose`, `:252`) means `Build` again | **Consistent; what it must exclude matches the model** | The model gets stuck on a config with `Err` or not parsed by the wrapper (`:108,:111`), and on a non-round_robin JSON (`service_config.go:140`). The axiom claims a round_robin-only config and addresses within `addrs`. `Build` is called again after any call ends (`onCallEnd`'s `modelChoose`), much more often than grpc-go's 30-minute idleness; the axiom says "for good", which covers that. Risk recorded: `issues/etcd-client-resolver-build-race.md`. |
| `grpcSrvAtLis` (IProp) | none: a certificate made by `etcd_noRefusal`/`etcd_noOtherRefusal` from `grpcSrvNew ∗ netListenerAt` | **Consistent** | Serve's `grpcSrvAtLis` branch carries no `srvOptsIs` in Lean. Its only producers consume `grpcSrvNew`, so the server options are the model's supported set. Known caveat: `phase7-switch.md` finding 1 (the certificate outlives the listener). |
| `grpcStatsHandlerOk` (Prop) | `serveStreams` `TagConn`/`HandleConn` (`server.go:992-1003`); `handleStream` `TagRPC`/`HandleRPC` (`:1314`); `processRPC`; `WriteStatus`/`writeHeaderLocked`; `serverStream.RecvMsg`/`SendMsg` | **Consistent; its docstring is narrower than what Serve uses** | The docstring says the handler "adds no value under etcd's keys and lets every call run". The model also calls `TagConn` (its context becomes the connection's) and `HandleConn` once per connection. Read "lets every call run" as covering those too, or say so in the docstring. The handlers' methods are names-only (otelgrpc), as is `combinedHandler` for 2 or more. |
| `metadata.AppendToOutgoingContext.wp_proof` | `metadata/metadata.go:250-263` | **Names-only** (`metadata.toml` does not translate it): a claim about an uninterpreted function | Holds of the Go code: the precondition fixes `[k, v]`, so the odd-length panic (`:252`) is excluded, and `lowerKey k` holds. |
| `metadata.FromIncomingContext.wp_proof` | `metadata/metadata.go:268-282` | **Names-only**; holds of the Go code | The post's `vs ≠ []` and key set rest on `transportMDRaw`. The model's `operateHeaders` (`model_transport.go:963+`) appends at least one value per key. |
| `v3rpc.codec_proto` | etcd `v3rpc/codec.go` (only the type `codec` is translated; `Marshal`/`Unmarshal`/`String` are names-only) | **Consistent** (a claim about names-only methods) | It goes with K. |
| `etcdResolver_grpc` | etcd `client/v3/internal/resolver` over grpc's translated `resolver/manual` → the wrapper's `ParseServiceConfig`/`UpdateState` | **Yes** for the model's checks | etcd passes `ParseServiceConfig(`{"loadBalancingPolicy": "round_robin"}`)`, and `parseServiceConfig`'s compaction (`strings.Fields`, names-only) accepts it. `serviceConfig` is nil before `Build` (a nil config is accepted). Repeated `Build` after idleness re-parses. |
| `grpclog.initFuncsOk` | `grpclog/grpclog.go:32` `SetLoggerV2(newLoggerV2())` (`init.0` is names-only; `SetLoggerV2` is translated) | **Consistent; true of the Go code** | `newLoggerV2` returns a `loggerT` (itself an axiomatized type in `grpclog/internal`), never a `*componentData`, so `SetLoggerV2`'s panic is not reached. The environment knobs only parse. |
| `binarylog.initFuncsOk`, `binarylog.opaqueInitsOk` (INTERIM) | `internal/binarylog/binarylog.go:75-79`; the variable initializers (regexps of constant patterns, `Component`, the sink) | **Consistent; true of the Go code** | Divergence of the model (not of the axiom): with `GRPC_BINARY_LOG_FILTER` set, grpc-go binary-logs every RPC to a temp file. The model never consults `binarylog.GetLogger`. That is invisible to RPC results, but the model's claim in `models/README.md` should say so. |
| opaque `grpcCliPI` / `grpcSrvPI` | every byte `dialAddr`/`newClientTransportStream` and `serverTransport.write` write | trusted, no laws | Invoke and Serve claim grpc's bytes meet them; the opaqueness itself claims that no other program writes them. With the defined `grpcCliP`/`grpcSrvP`, the claim is **false** (`s2-interface.md` C1 against the model, C2 against grpc-go). W5 must resolve that. The opaques also exclude every adversarial or non-grpc request: decompression, malformed headers, uppercase metadata keys. |
| opaque `credsYieldRaw` | `createHeaderFields` → `PerRPCCredentials.GetRequestMetadata` | trusted, made only by axioms | Invoke's `grpcAttemptMd` claims the handler sees credentials' metadata, then the context's. |
| opaque `grpcConnClosedRaw` | `Close` sets `cc.streams = nil`; `onCallBegin` returns `ErrClientConnClosing` | holds of the model | T8: a quiet call after `Close` fails with a Canceled status (`InvGrpc.lean:656-690`). |
| opaque `grpcConnOptsRaw` (and `grpcConnFresh`) | `cc.dopts.{unaryInt,streamInt,copts.PerRPCCredentials}`, written only in `NewClient` | holds of the model | `grpcConnFresh`: `grpc-dial-b.md`. |
| opaques `grpcReqModelOf`/`grpcRepModelOf`/`streamReqModelOf`/`streamRepModelOf` | `encode`/`recv` → the codec | trusted registries (the `pb*T_reg` axioms) | Invoke and Serve claim a registered model's `send` marshals and the receiver's `recv` holds. The model's codec calls are names-only (`codecV2`, etcd's `codec`). K-a would re-key them on `pbModelOf`. |
| opaque `grpcRepliesFit` | `processRPC` → `sendResponse` → `encode` | premise, not a claim about code | It is a top-level premise of 5 statements. It is false under one workload (`issues/etcd-txn-keysonly-reply-alloc-panic.md`, `grpc-start-replies.md`). |
| opaques `metadata.transportMDRaw`, `peer.transportPeer` | `operateHeaders` (`model_transport.go:963-1060`); `serveStreams`' `peer.NewContext` | holds of the model, but the docstrings cite grpc-go | Both docstrings cite `http2_server.go`/`handler_server.go`, not the model. The model does not lower-case or validate keys itself: the lower-case claim rests on the client being grpc (`grpcCliPI`). Insecure only, so the peer's `AuthInfo` is nil. |

## Mismatches

**M1. `ClientConn.Invoke.wp_proof` is false of the translated model (trusted choice point too wide).**
- **The path.** `newClientTransportStream` handles a head over the server's limit
  (`headerListTooLarge(fields)`, more than `maxHeaderBlock` = 16 MiB, `model_transport.go:261-279`). It
  ends the attempt with `transportFailure(modelChooseMessage(def, variants…))`.
- **The model.** The trusted body of `modelChooseMessage` is any string (`fmt.arbitraryString`).
  `transportFailure` picks any non-OK code. So the model can return
  `status.Error(code, "etcdserver: mvcc: required revision has been compacted")`, or
  `"etcdserver: invalid auth token"`, with no handler having run.
- **The post.** `grpcInvokerOk`'s error arm claims `⌜d ∈ handlerDescs⌝ -∗ Ψe d`, where `descIs` is the
  status message. It also claims `d ∉ refusalDescs` under `kvMethod ∧ noRefusalAt` and under
  `isGrpcRpcsNR`. Both fail for those messages.
- **Reachability.** Nothing in `Invoke`'s or `grpcInvokerOk`'s precondition bounds the outgoing
  metadata (`metadata.outMD ctx om`, `credsYield`). A verified caller can append a value of more than
  16 MiB.
- **Real grpc-go.** It gives only the three messages Go's `modelChooseMessage` lists. grpcdifftest
  `headerlimit_test.go:117-123` (`headRefused`) checks exactly these three.
- **Fix, either of:**
  - (a) Make `modelChooseMessage.impl` choose `def` or one of `variants`. Its Go comment says "any
    string", so both texts change, and the `TrustedCode` docstring changes too. This narrows trusted
    text.
  - (b) Add a header-size premise to `grpcInvokerOk`. That is a spec change, which goes to the ledger.

  Check `cliStreamIs`'s message errors in `NewStream` for the same issue.

**M2. An axiomatized type is on the dial path.**
- **Where.** `exitIdleMode` builds `resolver.BuildOptions{…}` (`model_clientconn.go:179`). `BuildOptions`
  is axiomatized (`opaque BuildOptions.underlying`; `sorry -- axiomatized type` in its generated
  instances).
- **Effect.** The composite literal has no derivable step. `exitIdleMode`, `Invoke` and `NewStream`
  (through `onCallBegin`) and the quepaxa `Dial` all reach it.
- **Status.** This violates G0's own done-criterion (plan §8). It falsifies no axiom, since nothing
  constrains the opaque type, but it blocks any proof and leaves the Lean behavior undetermined.
- **Not on any axiom's path (checked):** the other axiomatized grpc types, namely `grpcsync.PubSub`,
  `CallbackSerializer`, `credentials.ClientHandshakeInfo`, `tap.*`, the `balancer.*` types and
  `binarylog.*`.

**M3. `NewClient`'s precondition does not ensure the target parses (an imprecision; not shown
unsound).**
- **The gap.** `dialTargetOk`'s first arm asks only `(scheme ++ "://") <+: target`. A target with that
  prefix whose `url.Parse` fails makes `initParsedTargetAndResolverBuilder` fall back to `dopts.defaultScheme`,
  which is `"dns"`: `"dns:///" ++ target` parses. `NewClient` then returns no error with **the dns
  resolver**, not `rb`.
- **Examples.** `etcd-endpoints://h:abc/x` (invalid port) and `etcd-endpoints://h b/x` (a space in the
  host). Go check: `urlcheck/main.go`.
- **The post.** It still says `grpcConn conn addrs` with `rb`'s addresses.
- **Why not unsound.** dns's `Build` then fails or yields unusable addresses (SplitHostPort of
  `etcd-endpoints://…`), so every attempt fails, which the error arms allow. No attempt reaches a
  server outside `addrs`.
- **Suggestion.** Tighten `dialTargetOk` (the target's prefix and endpoint in `passthroughByteOk`-style
  bytes), or note it in the docstring. etcd's own target `etcd-endpoints://%p/<authority>` parses.

**M4. Every core axiom's WP passes through names-only callees (the class the request asked about).**

Correction to the brief: these callees are **unconstrained, not stuck** (see the section at the
top). So no axiom here is false by stuckness. Each axiom is a claim about the model's code composed with
the real Go behavior of these callees, and that trust is implicit: no axiom names them.

| axiom | names-only callees it trusts |
|---|---|
| Invoke / NewStream (every call) | `mem.BufferSlice` methods; `encoding.GetCodecV2` and `encoding/proto` `codecV2`; `internal/metadata.Validate`; `peer.NewContext`; `grpcutil.ContentSubtype`; `networktype.Get`; `net.Dialer.DialContext`; insecure's `Info`/`ClientHandshake` |
| Serve (every connection or stream) | `grpcsync.Event.HasFired`/`Done`; `metadata.NewIncomingContext`; `peer.NewContext`; `internal/status.RawStatusProto`; genproto `GetDetails`; `metadata.MD.Copy`; `strings.CutPrefix`; `mem.*`; the etcd codec |
| NewClient | `url.Parse`; `resolver.Get`/`GetDefaultScheme`; `Target.Endpoint`; insecure's `Info`; the grpclog component |
| exitIdleMode | the passthrough builder and resolver; `Address.Equal` |
| WithKeepaliveParams | `componentData.Warningf` (`kp.Time` < 10 s) |

Only on excluded paths:
- `compress/gzip` (`NewReader`, `Reader.Reset`/`Close`, the gzip writer): compression only.
- binarylog, channelz and tap: options with no descriptor.
- `resolver/dns` and `internal/resolver/dns`: only via M3's fallback.
- `encoding.GetCompressor`: a compressed request.

The code in `models/grpc` (`mem`, `grpcsync`, `encoding/proto`, `internal/resolver/passthrough`,
`credentials/insecure`, `internal/metadata`, `internal/grpcutil`, `peer`, `internal/status`) has its Go
source in the model tree and can be translated with bodies.

**M5 (docstrings, minor).**
- `grpcStatsHandlerOk`: the model also calls `TagConn` and `HandleConn` per connection.
- `transportMDRaw` and `transportPeer`: they cite grpc-go's `http2_server.go`, not the model's
  `operateHeaders`.
- The binarylog environment knob: the model never binary-logs.

No reachable `panic(` in the model on these paths. The three are `rpc_util.go:86` (a gzip level) and
`server.go:491,512` (setting an interceptor option twice); `NewServer` is proved. No other `stuck()` site
is reachable under these preconditions.

## Recommendation (before G0 lands)

1. **Fix M1** in the trusted text. Preferred: restrict `modelChooseMessage.impl` to `def` or a
   `variants` element, and update the Go comment in `model_choose.go`, the `TrustedCode` docstring and
   `models/README.md`'s choice-point list. Have an `axiom` review confirm `Invoke`'s error arm against it
   (and `cliStreamIs`'s per-message errors). This is a change to trusted text, so it needs explicit sign-off.
2. **Fix M2** or record it as a known G0 gap. Translate `resolver.BuildOptions`'s field types (or
   import the package naming them), so that no axiomatized type is on the dial path, per the plan's §8
   gate. Re-run a grep for `axiomatized type` over the types the path builds or loads.
3. **Record M4's list** per axiom (in `notes/grpc-model-proof-plan.md` or the TCB notes). Then "these
   axioms are claims about translated code" is stated with its exceptions, and the group that retires
   each axiom knows which packages it must translate first. Cheapest high-value: `mem`, `grpcsync.Event`,
   `peer.NewContext`, `metadata.NewIncomingContext`, `internal/metadata.Validate`,
   `grpcutil.ContentSubtype`, `networktype.Get`, insecure.
4. M3 and M5: a docstring note, or tighten `dialTargetOk`. Not blocking.


## Follow-up (2026-12-02, helper m2)

**M1: fixed (a defect of our model, not of grpc-go).** `modelChooseMessage`'s trusted body
(`TrustedCode/google_golang_org/grpc.lean`) returned any string (`fmt.arbitraryString`), wider than its
Go comment's intent and than grpc-go: at its one call site (`model_transport.go`, a client head over the
server's 16 MiB limit) a transport failure could carry `"etcdserver: mvcc: required revision has been
compacted"` or `"etcdserver: invalid auth token"`, which makes `ClientConn.Invoke.wp_proof`'s error arm
(`grpcInvokerOk`: `d ∈ handlerDescs -∗ Ψe d`, `d ∉ refusalDescs`) false of the translated model, for a
caller whose outgoing metadata exceeds 16 MiB (nothing in the precondition bounds it). The body now
returns `def` or an element of `variants` (an arbitrary index `i ≤ len(variants)`, diverging out of range;
approved #81 7362838555), the three texts grpc-go reports there (grpcdifftest `headerlimit_test.go`'s
`headRefused`); the Go comment (`model_choose.go`) and `models/README.md` say so. None of the three is a
handler's or a refusal's description. Recorded in `notes/audit.md` (the G0 inventory's table).

**M2: fixed.** `resolver.BuildOptions` is translated (`resolver.toml` imports the packages its fields
name: `context`, `net`, `credentials`, `experimental/stats`; `experimental/stats` translated types only but
its `logger` and `init`, with its proved initializer, `etc/gen-init.py`, and its three other variables
goose `[[skip]]`s). The gate (plan §8) also found `net.Dialer`, which the inventory missed:
`dialAddr` builds `&net.Dialer{}` (`Net/Code/net.toml` now translates the type `Dialer`; its
`DialContext` stays names only, M4). With the call graph's default (no class-hierarchy expansion), no
axiomatized type is named on the path of the eight core axioms; with `CHA=1`, only `compress/gzip`'s
`Reader` and `Writer`, on the compression paths, which `stuck()` excludes.

**M3: open** (a docstring note or `dialTargetOk`'s tightening; not blocking).

**M4: recorded** in `notes/grpc-model-proof-plan.md`, "What each core axiom still trusts (names-only
callees)".

**M5: done** for `grpcStatsHandlerOk` (its connection events, `InvGrpcStats.lean`) and `transportPeer`
(the model's `serveStreams`/`newServerTransport`, `Proof/context/LibKeys.lean`). `transportMDRaw`'s
docstring is left to the branch that defines it (grpc-s1). The binary-log knob: open (a line in
`models/README.md`).

## Choice points (audit, 2026-12-02)

Every call of a trusted choice point in `models/grpc`, against what grpc-go v1.84.0 does at that site and
against the posts of the axioms over the model (`grpcInvokerOk`, `grpcInvokerDone`, `cliStreamIs`/
`cliStreamErr`, `Serve`'s server contracts). A choice wider than grpc-go is sound for an axiom only if no
post claims something the extra outcomes break; each row says why.

| choice point | site | model's outcomes | grpc-go's outcomes there | posts that read it | verdict |
|---|---|---|---|---|---|
| `modelChooseMessage` | `model_transport.go:273` (`newClientTransportStream`, a head over the server's limit, the connection-error side) | `def` or a `variants` element: `"error reading from server: EOF"`, `"…read: connection reset by peer"`, `"connection error: desc = \"transport: failed to write: …broken pipe\""` | the same three, by timing (measured: `headerlimit_test.go`'s `headRefused`) | `grpcInvokerOk`'s error arm (`descIs`: `handlerDescs`, `refusalDescs`) | **narrowed** (M1); exact |
| `modelChoose` | `model_transport.go:270` (same site: RST or connection error) | either | either (a list truncated in its last frame: FRAME_SIZE_ERROR reset; a field over the limit: connection error) | as above; the RST's desc `"stream terminated by RST_STREAM with error code: FRAME_SIZE_ERROR"` is no handler's or refusal's | exact |
| `modelChooseN` | `model_transport.go:164` (`transportFailure`: the code of a stream whose connection failed) | any non-OK code (16) | Unavailable mostly; a RST's code, Internal, Canceled in others | no post claims a code on these paths: `grpcInvokerOk`/`cliStreamErr` claim descriptions and error shapes only; `grpcInvokerDone`'s `Canceled` holds before any transport (`onCallBegin`, then `newAttemptLocked` checks the caller's and the connection's contexts before `getTransport`) | wider; **justified** (no post reads the code) |
| `modelChooseN(3)` | `model_transport.go:526` (`headerListTooLarge`, a server head over the client's limit) | the three ways | the three (a field over the limit: COMPRESSION_ERROR; truncated last frame: Internal `"peer header list size exceeded limit"`; continued: PROTOCOL_ERROR) | descriptions as above, none a handler's or refusal's | exact |
| `modelChooseLength` | `model_transport.go:971` (`InHeader.WireLength` for a server stats handler) | any non-negative int | the head's HPACK size | `grpcStatsHandlerOk` claims nothing of it | wider; **justified** |
| `modelChoose` | `model_transport.go:1089` (server: refuse a stream not yet dispatched, REFUSED_STREAM) | any undispatched stream | over `MaxConcurrentStreams`, or above a GOAWAY's last stream id | client: a refused first attempt is retried transparently (as grpc-go), a bare `io.EOF` with no handler run sits in `cliStreamIs`'s last arm (grpc/grpc-go#9443); server: fewer runs, and `Serve` claims nothing of the number (partial correctness) | wider; **justified** |
| `modelChoose` | `model_clientconn.go:252` (`onCallEnd`: enter idleness when no RPC is active) | whenever quiet | after 30 min idle (etcd's default) | `grpcResolverAt` ("for good": `Build` may run again after any idleness); `grpcConn` persistent across it | wider; **justified** (the inventory's `grpcResolverAt` row) |
| `modelChoose` | `model_clientconn.go:318` (a fail-fast pick fails: `Unavailable`, `"connection error: desc = \"transport: Error while dialing\""`) | any fail-fast attempt | in TRANSIENT_FAILURE only, with the last dial error's text appended | `grpcInvokerOk`'s error arm: the text is no handler's or refusal's (grpc-go's longer text neither) | wider; **justified** |
| `modelChooseAddr` | `model_clientconn.go:322` (the address an attempt dials) | any reported address | round_robin over READY subchannels of the reported addresses | the attempt goes to one of `addrs` (`isGrpcRpcs addrs`, `grpcResolverAt`'s addresses within `addrs`) | wider; **justified** |
| `modelNoteDial` | `model_clientconn.go` (`getTransportConn`) | a no-op | (Go only: round-robin health) | none | no behavior |
| `modelChoose` | `model_clientconn.go:135` (`eagerDial`, 2026-12-04, #81's F1: dial a reported address again) | again or stop, any number of times while the wrapper is open | pick_first reconnects its subchannel after a failure (backoff) and after an idle transition (endpointsharding's `ExitIdle`), until the subchannel is shut down (idleness, `Close`, an update without the address) | none: the eager goroutine's result is dropped; each dial needs the address's protocol to admit the client preface (`ccDialOk`) | wider; **justified** (each extra connection is a preface and a close, which the network may also cut) |

No other trusted body of the model is wider than its Go comment after M1.

## Fresh review of `Invoke`'s error arm after M1's fix (2026-12-03)

`grpc-g0-invoke-review.md` (an independent `axiom`-skill review) found it **sound with caveats**:
- No path within the preconditions ends an attempt with a handler or refusal description the run did not produce.
- **Latent hole (caveat 1).** A handler setting the trailer `grpc-status-details-bin` can replace the client's message, in grpc-go and in the model alike. It is unreachable today, because no spec lets a handler call `SetTrailer`/`SetHeader`/`SendHeader`. To do: state "the handler sets no `grpc-status-details-bin` trailer" in `grpcServesEnt`/`Server.Serve` when such a spec is added, and as a server invariant when `Invoke` is proved over the model.
- **Caveat 2.** The variant `"transport: failed to write: "` is not text grpc-go makes. Real grpc-go gives `Internal` "stream terminated by RST_STREAM with error code: FRAME_SIZE_ERROR", or `Unavailable` "error reading from server: EOF". Keeping the variant is an over-approximation, harmless for the description claims. The audit table's "exact" for this site reads "wider, harmless".
