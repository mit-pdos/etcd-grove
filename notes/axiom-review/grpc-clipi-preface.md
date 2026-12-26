# `grpcCliPI_preface` and `grpcAddrAt_dialOk` (#81's F1; review r21, 2026-12-04)

Branch reviewed: `origin/grpc-f1/2026-12-04` at `8ff08b1f52` (axiom added in `471493e892`).
Method: the `axiom` skill, as a review only (helper rules: no worktree, no Lean, no branch, no push).

Recorded from the grpc track's review r21 (the `axiom` skill, as a review only), adapted. The axiom
`grpcCliPI_preface` and the law `grpcAddrAt_dialOk` are in `Proof/google_golang_org/grpc/InvGrpcDialOk.lean`
(branch `grpc-f1/2026-12-04`); context: `notes/grpc-model-eager-dial.md`.

**What changed after the review.** Caveats 1 and 2: both docstrings now say what the review says (any prefix
of the preface; the `addrProto` exposure, sound as `httpAddrNet`'s). Caveat 5 (placement): resolved without
editing `InvGrpcWire.lean`: `grpcAddrAt_dialOk` is proved in `InvGrpcDialOk.lean` through `import all` of it
(the W5 owner's OK, #84 7398071880; W5 re-proves it when the opaques are replaced). Caveat 4: run, below.

## Verdict: SOUND WITH CAVEATS

No counterexample. Every behaviour the pair lets a non-grpc program have at a gRPC address is either
something grpc's own client (the model's eager dial, or a write that fails part-way) already does to the
server, or something a crashed or stopped server already does to the client. The axiom is also true of
the intended reading (`grpcCliP_preface` is proved).

## What is claimed

- `axiom grpcCliPI_preface (Svc) (cn) : ⊢ grpcCliPI Svc cn clientPrefaceBytes` (`InvGrpcDialOk.lean:41`).
  It is the only law about the opaque `grpcCliPI` (`InvGrpcWire.lean:488`). It is **not** only "exactly the
  preface": the net library's writers need `protoPrefix P cn W` (`GooseLang/Ext/Net/Proto.lean:117`,
  `write_acc` :1205), so the axiom permits every prefix of the preface: nothing, `"P"`, ..., up to the
  full 24 bytes. It permits nothing longer (no other `grpcCliPI` fact exists anywhere: `git grep`).
- `ccDialOk a := ∃ Pc Ps, addrProto a Pc Ps ∗ □ ∀ cn, Pc cn clientPrefaceBytes`. Through the planned
  `grpcAddrAt_dialOk`, anyone holding `grpcAddrAt a Svc` (or, by `grpcLisAt_addr`, `grpcLisAt la Svc`) gets
  `addrProto a Pc Ps`, with `Pc` and `Ps` existential.

## Consistency

`grpcCliPI` is an `opaque` whose value is `fun _ _ => True`. The axiom holds for that value and also for
the intended reading `grpcCliP` (`InvGrpcCallLib.lean:1596`: its first disjunct is
`W <+: clientPrefaceBytes`; `grpcCliP_preface` at :1677 is proved). So it cannot make the logic
inconsistent, and it adds nothing the intended model lacks. A counterexample therefore needs a
*program-level* gap: a program that the new exposure lets us prove, and that really panics.

## What a raw program can newly do (from `addrProto` with existential protocols)

1. **Dial `a`** (`dial_au`: before this change nothing exposed `a`'s `netPend`, which only the address
   invariant in `addrProto` holds). It can write any prefix of the preface, and nothing else. It can call
   `Read`, but what it reads satisfies only `protoPrefix Ps`, with `Ps` existential, so it learns nothing
   about the bytes. It can also `Close`, `CloseWrite`, set deadlines and socket options, and hold the
   connection open.
2. **Accept at `a`** (also new: `Listener.Accept.spec` needs `netPend a S`, from the address invariant;
   listening was already possible through `grpc_listen_au`). The acceptor writes with `Ps`. Nothing gives
   `□ Ps cn _`, so it can only make a write whose total stays a prefix of something `Ps` holds of, that
   is, it writes no byte. Its reads satisfy only `protoPrefix Pc`. So it is a silent acceptor: it can read,
   close or hold the connection, and that is all.

There is no `addrProto` agreement law, and `grpcAddrAt` stays sealed. So the existentials cannot be
identified with `grpcCliPI`/`grpcSrvPI`, and no other law can be applied to them. Opening the address
invariant directly does not let a program take a pending connection's deposit either: that needs
`cn ∈ S` removed from `netPend`, which only the `Accept` step does.

## Attacks tried, and why each fails

**A. Server side (`Server.Serve`'s axiom: no panic in `Serve`, `handleRawConn`, `serveStreams`, and the
forked handlers).** The raw dialer's connections are of these kinds:

| Input on the connection | Model (`models/grpc`) | grpc-go v1.84.0 |
|---|---|---|
| nothing, then close | `readPreface` → `readFull` returns EOF → `rawConn.Close()` (`server.go:952-975`, `model_wire.go:85-101,304-313`) | `io.ReadFull` returns `io.EOF` → `NewServerTransport` returns `(nil, io.EOF)` → `c.Close()` (`internal/transport/http2_server.go:318-328`, `server.go:1051-1066`) |
| a strict prefix of the preface, then close or RST | `readFull` → `ErrUnexpectedEOF`/error → Close | `ReadFull` returns `ErrUnexpectedEOF` → `connectionErrorf` → Close |
| a strict prefix, held open | the `connectionTimeout` deadline → timeout → Close | the same (`SetDeadline`, `server.go:1005`) |
| the full preface, then close or half-close | `settings` written, then `HandleStreams` → `readFrameKind` returns EOF → return; deferred `st.Close` (`model_transport.go:878-892,927-931`) | `ReadFrame` returns EOF → `(nil, err)` → Close (`http2_server.go:335-338`) |
| the full preface, held open | blocks in `readFrameKind`: no panic, one goroutine per connection | blocks in `ReadFrame` until the deadline |
| many such connections at once | one `serveWG` goroutine each, inside `ThreadBoundLe`, as for any connection | the same |
| the server writing `settings` after the client closed | the `Write` error closes the connection | the `Write` error closes the connection |

None of these paths reaches a `panic`, an index or a nil dereference. They are also not new to `Serve`'s
axiom. The model's eager dial (`model_clientconn.go:104-128`, `dialAddr` :433) already shows the server
"a preface and nothing else, held open ... or closed". A model client `Write` that fails part-way through
the preface already produces a strict prefix. The statsHandler calls (`TagConn`, `ConnBegin`, `ConnEnd`)
happen on exactly the same connections an eager dial makes. With TLS credentials, the preface bytes fail
`tls.Server(...).Handshake()`, which returns an error, and the connection is closed. The only thing a raw
dialer adds is timing (holding a connection, reading the server's `settings` byte), and neither changes
the server's control flow.

**B. Client side (`ClientConn.Invoke`'s and `NewStream`'s axioms).** A silent raw acceptor that takes a
grpc client's connection writes no byte. So the client sees an accepted connection, then EOF or a hang,
and never a frame. `Serve` already behaves this way on its own: `handleRawConn` after `quit` fires closes
without writing, and `Stop` closes connections. The network may also cut any connection. So both axioms
already have to allow it as an error, or as a call that never returns. Success, which is where the
axioms make their strong claims (the reply's `Φ m'`, the stream's messages), needs server frames that
satisfy `grpcSrvPI`, and a raw program cannot write them. A refusal-driven transparent retry needs a
`REFUSED_STREAM` reset, which it also cannot write. The deposit stays in grpc's slot state, where a raw
acceptor cannot reach it.

**C. Learning something false.** Every read gives only `protoPrefix` of an existential protocol, plus
true pure facts about the read's outcome (`ReadOutcome`). A Go check such as `if got != X { panic }` on
the bytes read cannot be discharged, so no proved program panics on a false belief about the wire.

**D. Raw program talking to a raw program at a gRPC address.** Both ends see only existential protocols.
Whatever they prove about each other comes from their own invariants, which is ordinary, true reasoning.

## Caveats

1. **The docstring overstates how narrow the axiom is.** It says "writing exactly HTTP/2's client preface
   ... (and nothing else, by this law)". Through `protoPrefix`, the axiom actually permits every prefix of
   the preface, including the empty write: a dial with nothing written, then a close. All of these are
   benign (rows 1 to 3 of the table), and `grpcCliP` admits them too. The docstring should say "any prefix
   of the preface", and its server-side argument should cover the strict-prefix case (`readPreface` →
   `ErrUnexpectedEOF`).
2. **`grpcAddrAt_dialOk` exposes more than permission to write the preface.** With `addrProto`, a raw
   program can newly **dial** and **read** at a gRPC address (learning nothing), and **accept** connections
   there as a silent acceptor (`netPend a` was unreachable before; listening was already possible through
   `grpc_listen_au`). This is sound for the reasons in B, and it is the same exposure already reviewed for
   HTTP (`Proof/net/http/AddrNet.lean`, `httpAddrNet`; `notes/axiom-review/http-reserve-addrproto.md`). Its
   docstring should say so, rather than "permission to write the preface". One alternative that keeps
   acceptance closed: expose only a dial-side law, for example `grpcAddrAt a Svc ⊢ |={⊤,∅}=> ...` shaped
   like `dial_au` with `Pc` and `Ps` existential and the preface fact, instead of `addrProto` itself.
   Since `ccDialOk` is what `DialContext`'s premise needs, that would change `ccDialOk`'s definition, so it
   is optional.
3. **The soundness of the `Serve`/`Invoke` pair now also rests on "a server that only ever sees preface
   prefixes before closing does nothing observable".** This is true of the model (table above). When S2
   proves `Serve` over the model with `grpcCliP`, the case is already in `grpcCliP`'s first disjunct, so
   nothing changes.
4. **The empirical runs could not be done.** The Go toolchain on this host cannot run: it needs the null
   device, which this sandbox lacks. Every row of the table is from reading the code. A ready-to-run test
   is prepared for each side, at `r21/cx-model/preface_test.go` (with a `go.mod` replacing grpc by the
   branch's `models/grpc`) and `r21/cx-real/preface_test.go` (grpc-go v1.84.0). Each covers nine
   raw-client scenarios plus `Stop`/`GracefulStop` with held connections. Run them, from inside each of
   those directories, with `GOPROXY=file://<modcache>/cache/download GOFLAGS=-mod=mod GOSUMDB=off go test
   -v` (`<modcache>` = `/shared/etcd-bugfind-eval/modcache/etcd-4b0b74502571`). They pass if no panic
   happens.
5. **Placement.** `grpcAddrAt` is `@[no_expose]` in `InvGrpcWire.lean`, so `grpcAddrAt_dialOk` must be
   proved in that file, which belongs to the nsclient worker (#84) under the helper rules.

## Caveat 4 run: a model-fidelity gap in `GracefulStop` (2026-12-04)

r21's preface tests (`preface_test.go`: nine raw-client scenarios, then `Stop` and `GracefulStop` while a raw
client holds a connection) were run against grpc-go v1.84.0 and against the branch's `models/grpc` (logs:
`/shared/tmp/zeldovich-proving-3/grpc/r21/test-real2.log`, `test-model2.log`; repeated by helper f1 against
the worktree's model, `/shared/tmp/zeldovich-proving-3/grpc/f1/cx/`).

- **grpc-go**: pass; no panic; `Stop` and `GracefulStop` both return.
- **The model**: no panic; `Stop` returns; **`GracefulStop` hangs** (killed at the 600 s timeout) while a raw
  client holds a connection on which it wrote only the preface (or a prefix of it).

Cause (by reading): grpc-go's server handshake needs the client's SETTINGS frame after the preface, so such a
connection is closed at the connection timeout (120 s by default; 300 ms in the test) and `GracefulStop` can
return. The model's handshake completes on the preface alone, so the connection stays open and `GracefulStop`
waits for it forever. The model lacks grpc-go's "handshake times out without SETTINGS" behaviour.

Consequence: no panic either way, so no counterexample to the axioms. `GracefulStop` has no spec in the main tree
(only SpecPlan's), so no current theorem relies on its returning; a future `GracefulStop` proof over the model,
or a claim that the model has every grpc-go behaviour of `GracefulStop`, must account for it (the model's
`GracefulStop` returning needs the client, or the network, to close such a connection). Not fixed in the model
on this branch (the grpc lead's decision).

## After the listening law (2026-12-25; approved, #102 8088818225)

`grpcAddrAt_lisAddrProto` (`Proof/google_golang_org/grpc/InvGrpcListenOk.lean`, a theorem) names the protocols of an address that serves gRPC, and
`grpcCliPI` has a second law, the axiom `grpcCliPI_first`: what it admits is a prefix of the preface or starts with it. This changes three passages above.

- "It is the only law about the opaque `grpcCliPI`" and "the existentials cannot be identified with `grpcCliPI`/`grpcSrvPI`" no longer hold.
- **Attack C.** "A Go check such as `if got != X { panic }` on the bytes read cannot be discharged, so no proved program panics on a false belief
  about the wire" no longer holds for an acceptor and `X` "agrees with the preface". The reason is now: the one belief about the wire that a proof can
  have there is `grpcCliPI_first`'s, and it is true. A dialer still learns nothing (`grpcSrvPI` has no law).
- **Attack D.** An acceptor sees a named protocol. What it learns is again `grpcCliPI_first`'s.

What a raw program can write is unchanged: a dialer a prefix of the preface, an acceptor nothing.
Attacks on the law, by another agent of the same team: no counterexample. The best was a client that follows a redirect to a gRPC address. No
sender with a spec does (`notes/axiom-review/http-reqat-no-query.md`), and none may without `httpProtoAt` of the target.
The approval asks for a gate that checks this: `etc/redirect-check.py`, in `etc/gates.sh` (2026-12-26).
