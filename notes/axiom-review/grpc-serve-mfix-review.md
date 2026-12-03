<!-- Fresh axiom review (helper r14, 2026-12-03) of grpc.Server.Serve.wp_proof after the model fixes F1/F2 (09e3b22559). Experiments in /shared/tmp/zeldovich-proving-3/grpc/r14/. F3 (wait-group counters vs threadBound) open. -->
# r14: review of `grpc.Server.Serve.wp_proof` over the grpc model after F1/F2

Reviewer r14 (grpc track, zeldovich-proving-3), 2026-12-03. Read-only. I reviewed commit `09e3b22559`
(the model is at `35cccf65d9`) in the detached worktree `/shared/etcd-grove-wt/r14-ro`, since removed.
No Lean was run. The Go experiments are in this directory.

- Axiom: `Proof/google_golang_org/grpc/Server__Serve.lean`, `axiom grpc.Server.Serve.wp_proof`.
- Spec: `Spec/google_golang_org/grpc/Server__Serve.lean`, `{{ grpcServeTok gs lis a Svc }} gs.Serve(lis) {{ err, True }}`.
- Model: `models/grpc/model_transport.go` (server side, lines 820-1477) and `models/grpc/server.go`
  (`Serve`, `handleRawConn`, `serveStreams`, `handleStream`).

## Verdict: SOUND WITH CAVEATS on F1/F2 and the server path; UNSOUND as stated for large thread bounds (known S32 F3)

- On the questions F1 and F2 raise, I found no counterexample. The race is gone, F2 matches grpc-go, and
  no `stuck()` on the server path is reachable.
- The axiom as stated is still false for any `GF` with `threadBound GF > 2^31` (plus a few). The cause is
  S32-DESIGN.md's F3, which is not fixed at this commit: `Serve.spec` has no `ThreadBoundLe` premise.
  Details are in §3.

## 1. F1: the data race, and other races

**F1 is fixed, and is now grpc-go's code.** grpc-go v1.84.0 `internal/transport/http2_server.go:602-617`
(read from the module cache) does the same thing: it arms the timer under `t.mu`, and the callback does
`<-cancelUpdated` before `closeStream`. The one difference: grpc-go publishes `activeStreams[id]` before
arming the timer, and the model publishes `t.stream = s` after it. Both happen under `t.mu`, so the
difference is unobservable.

**Every access to `s.cancel`, by happens-before reasoning, matching what GooseLang requires.** The field
is stored twice, both times in the reader goroutine inside `operateHeaders`:
1. at `WithTimeout`/`WithCancel`, while `s` is still private;
2. at the wrapper, under `t.mu` and before `close(cancelUpdated)`.

Every load comes after the last store:
- **Timer callback:** it loads only after `<-cancelUpdated`.
- **`Close`:** it reaches `s` only through `t.stream`, which is written and read under `t.mu`. This holds
  both from the `serveStreams` defer and from `Stop`'s `closeServerTransportsLocked`.
- **RST_STREAM (`frameCancel`), data after half-close, read errors:** these run on the same goroutine as
  `operateHeaders`.
- **Handler (`WriteStatus` → `closeStream`; `writeHeaderLocked` and `Write` failing → `closeStream`):**
  the handler is forked after `operateHeaders` returns.

The closure's captured cells (`cancel`, `timer`, `s`, `t`, `cancelUpdated`) are each written once, before
`close(cancelUpdated)`. They can therefore be frozen (`↦□`) before the close.

**Other stream fields:**
- `s.ctx`: `SetContext` writes it in `handleStream`, before any user code runs. Only the handler side
  reads it (`ReadMessageHeader`, `streamContextErr`, stats). The timer, `Close` and the reader never read
  it.
- `state`: under `s.mu`.
- `header`, `trailer`, `headerSent`: under `hdrMu`.
- The receive queue: under `q.mu`.
- `pending`: `RecvMsg` only.
- `t.closed`, `t.draining`, `t.stream`: under `t.mu`.
- `t.peer.AuthInfo`: written in `handleRawConn` before `addConn` and the fork.
- `mdata`: last written before `NewIncomingContext`.

**A GooseLang-only behaviour, harmless.** Perennial's `time.AfterFunc` and `Timer.Stop` specs say the
callback runs regardless of `Stop` (`Perennial/Spec/time/{AfterFunc,Timer__Stop}.lean`). So in the
translated model, the deadline callback can run at any later time: after `WriteStatus`, after `Close`,
after `Serve` has returned. When it does:
- `closeStream` is idempotent.
- `t.write` takes `wmu`, and writes either nothing (the end is closed: `write_acc_closed`) or a CANCEL
  reset.
- A non-REFUSED `.reset` frame's fact is `True`, and anything after a trailer is unconstrained
  (`srvFramesOk`).

So the callback is never stuck. The S3.2 wire invariant has to allow this reset at any position. It
already does.

**Experiments, all under `go test -race` at GOTOOLCHAIN=go1.27.3:**
- Test file: `model/r14_adversarial_test.go`, run in a copy of `models/grpc`.
- Setup: the real model `Server` with a stats handler in half of the rounds. The handlers are:
  - a unary one that sleeps on its context;
  - a bidi one whose `SendMsg` runs on a second goroutine while `RecvMsg` runs on the handler;
  - one that waits for `ctx.Done` and then sends.
- Clients: 30-60 raw clients per round.
- Each client randomly uses:
  - `grpc-timeout` values from 1ns to 1s, so the timer fires before, during and after dispatch and the
    handler;
  - data frames, some of them 5 MiB, over the 4 MiB receive limit;
  - close and cancel frames, and cancel after close;
  - a cut in the middle of the head or a frame;
  - closing the connection with FIN or with RST (linger 0), so that server writes fail;
  - clients that never read.
- Rounds also call `Stop` and `GracefulStop` concurrently with the clients.
- A non-conforming mode adds:
  - `connection` headers, GET, a missing `:authority`, a malformed timeout, `grpc-encoding: identity`;
  - a path with no slash;
  - data after close and garbage frame kinds;
  - 17 MiB heads.
- Model choices: the default, and `GRPC_MODEL_CHOOSE=random` (refusals).
- Results are in `adversarial-runs.txt`:
  - 3000+ rounds at GOMAXPROCS=1 and GOMAXPROCS=4 (4 was used to get real parallel interleavings), with
    about 27k handler runs: no race, no panic.
- **Check that the test catches the bug:** the same test, run against the pre-fix `model_transport.go`
  (`35cccf65d9^`), reports the old race (`model_transport.go:1196` load against the `:1120` store) within
  100 rounds.

## 2. F2: no write after a failed write

- **Every write on an accepted connection goes through one of two places:**
  - `handleRawConn`'s settings write, which happens before the transport exists, on a single goroutine,
    and closes on failure;
  - `serverTransport.write`.
- **What calls `serverTransport.write`:** the early aborts, the protocol and refused resets, the
  timer's CANCEL reset, the STREAM_CLOSED reset, `writeHeaderLocked` (`SendHeader`, `WriteStatus`),
  `WriteStatus`'s trailer, and `Write`.
- **Writes the model does not have:** keepalive, ping, GOAWAY and settings-ack writes. `Drain` only sets
  a flag.
- **After F2:** a failed `conn.Write` is followed by `conn.Close()` before `wmu` is released. Every later
  holder of `wmu` therefore writes on a closed end, which writes nothing (net D1/D2 `closed`;
  `write_acc_closed`).
- **A concurrent `Close`:** `Close` closes the connection without `wmu`, which is correct, since it must
  unblock a stuck writer. A write in progress then fails at its next step, after the bytes already
  written (net D15/D25). The writer's own close returns `closed`, and the next writer writes nothing. No
  path writes after a failed write.
- **Comparison with grpc-go v1.84.0:**
  - `bufWriter` keeps its first error (`http_util.go:328-384`: `Write` and `flushKeepBuffer` return
    `w.err`).
  - `loopy.run` returns on the first error, and nothing else writes to the framer after that.
  - The two agree on "nothing written after a failed write".
- **Caveat C1, a difference in what the reader sees (pre-existing, model fidelity, not a stuck point):**
  - On an I/O error, grpc-go does not close the connection (`http2_server.go:350-369`: only for a
    non-I/O error). The reader keeps reading until it fails itself.
  - The model closes both directions at once, before and after F2.
  - So in grpc-go a handler can still receive client messages that were buffered before the write
    failed; in the model the handler gets a connection error instead.
  - This means the model has fewer behaviours than grpc-go here (a fidelity gap), not more. It only
    matters for a property that depends on what the handler receives after its own write failed.
  - The same holds with `WriteBufferSize(0)`: grpc-go's unbuffered `bufWriter` does not keep the error,
    but loopy stops anyway.

## 3. The rest of the axiom: stuck points, and claims the model fails

**The `stuck()` calls the server path could reach.** None is reachable from `Serve` with `grpcServeTok`:

| point | reached from | reachable under `grpcServeTok`? |
|---|---|---|
| `server.go:539` InTapHandle, `:562` binary logging, `:668` buffer pool | option `apply`, inside `NewServer` | no: before `Serve`, and `grpcSrvNew`/`srvOptsIs` was built without them |
| `server.go:708` compression (`cp`/`dc`), `:711` non-insecure creds | `NewServer` | no: before `Serve`, and `srvOptsIs` has `creds = cp = dc = nil` |
| `server.go:1049` `ServeHTTP` | not called by `Serve` | no |
| `trace_withtrace.go:37/42/47` | nothing calls `newTrace*` (`EnableTracing` is never read) | no |
| `stream.go:384` compression | client `newClientStream` only | no |

**Compression requested by the client.** With `grpc-encoding` other than identity, `processRPC` goes
through `encoding.GetCompressor` with no `stuck()`. A grpcCliP client cannot send such a header: the
model's client is stuck on any compressor other than identity.

**Value panics on the server path.** The assertions found (`s.opts.codec.(baseCodec)`,
`ctx.Value(...)` assertions with `, ok`) are guarded by `srvOptsIs` (the codec is nil or a proto codec)
or are two-result forms. The interface map keys (`s.lis[ls]`, `s.conns[addr][st]`) are pointers.

**Claims the post hands to handlers, checked against the model:**
- **`transportMDRaw` (inside `ctxInMD`):** the map is never written after `NewIncomingContext`. Its keys
  are the head's names, which `headKeysLower` from grpcCliP makes lower case. Each key has at least one
  value. OK.
- **`peerHeld`:** the `*Peer` is frozen after `st.peer.AuthInfo = authInfo` (nil, since there are no
  creds), with `RemoteAddr`/`LocalAddr` of the accepted connection. OK.
- **`ctxCauseOk`:** the model uses only `WithTimeout`/`WithCancel`/`WithValue`. OK.
- **`srvRawStreamIs` RecvMsg:** `io.EOF` is queued only on `frameClose`. Every other end is a
  `connectionError` or a status. An error stays at the head of the queue, and messages keep their order.
  Data after the stream is done is dropped, with an error at the end. OK.
- **Opaque premises:** I made no Go check of these:
  - `grpcStatsHandlerOk`: its docstring should also say the handler stores nothing under grpc's own keys,
    `peerKey`/`mdIncomingKey`. That property is now stated only in `grpcRunCtx`'s prose about etcd's
    configuration.
  - `grpcSrvAtLis`.

**The one remaining falsity: the WaitGroup counters (S32-DESIGN F3, unchanged here).**
- `serveWG.Add(1)` runs once per accepted connection (`server.go:938`), and `handlersWG.Add(1)` once per
  dispatched stream (`:1008`).
- Perennial's `WaitGroup.Add` steps only while the counter stays below `2^31`. Past that, the real Go
  code panics.
- `threadBound GF` bounds the live threads (`Perennial/GooseLang/Threads.lean`), but `Serve.spec` takes
  no `[ThreadBoundLe GF k]`. So for a `GF` with `threadBound GF > 2^31 + c` the following execution is
  allowed:
  - a conforming grpc client opens `2^31` calls, each on its own connection, to a long-lived stream
    handler (a Watch, or a handler blocked on its context);
  - the `2^31`-th `handlersWG.Add(1)` panics in a forked goroutine;
  - the axiom says no forked goroutine panics.
- Alternatively, `2^31` connections that never send the preface keep `2^31` `handleRawConn` goroutines
  in `serveWG`.
- This is unreachable in real Go (memory), but reachable in the model, and the axiom is quantified over
  every `GF`.
- **Fix:** `variable [ThreadBoundLe GF (2 ^ 30)]` (or `2^31 - 2`) in the spec's section, as S32 proposes.
- **Impact:** none on closed theorems whose adequacy picks a small `T`. It is still a false Lean axiom.
- I did not build a Lean counterexample (no Lean on this host).

## 4. Summary for the lead

1. F1's race is gone on every path: the timer, `Close` from the reader and from `Stop`, `closeStream`
   from the handler, RST_STREAM, data after half-close, and read errors. Every load of `s.cancel` comes
   after its last store. Thousands of adversarial rounds under `-race` found no other race in the server
   path, and the same test does detect the old race.
2. F2 matches grpc-go's guarantee of no write after a failed write, on every server write path. The model
   has no keepalive, ping or GOAWAY writes. Caveat C1 (§2): the model closes the read side too, where
   grpc-go leaves it to the reader. This is pre-existing, and it gives the model fewer behaviours, not
   more.
3. No `stuck()` is reachable from `Serve` under `grpcServeTok`. The handler-facing facts hold of the
   model. The axiom is still false for `threadBound GF > 2^31` (S32 F3); the fix is a `ThreadBoundLe`
   premise. Minor: `grpcStatsHandlerOk`'s docstring should name grpc's own context keys.
