# Review: `Stop` may be called once grpc's `Serve` has returned

**Verdict: the text survives.** I found no program that panics and has a proof from the new post together with the axioms on `p2-su-hostreq` (`c2e5b42599f`).
The claim is true of grpc-go v1.84.0 by reading, and every run agrees. I ask for no change of the Lean text; two additions to its docstring are below.

Reviewed: `/shared/tmp/ps2/p2-su-peers/serve-stop/request.md`, `ServeStop.lean`, `embed-law.patch`. Go: go1.27.3. I wrote no Lean, and did not rebuild theirs; their build log ends in success.
My programs and logs: `/shared/tmp/ps2/p2-su-audit/serve-stop/`.

## What the text adds

One call of `gs.Stop()` after `Serve` has returned, by any thread, at any later time, does not panic. It says nothing of a second call, of handlers, or that `Stop` returns.
The body it speaks of is the translated `Stop` of `models/grpc/server.go`. **Correction:** I first wrote that every method it calls has a translated body. That is wrong: `grpcsync.Event.Fire` has none (found by the pin check), so until it is translated the translated `Stop` is stuck there and the claim is about a stuck term.

## Attacks and why each fails

| Attack | Why it gives no counterexample |
|---|---|
| A connection of another type, whose `Close` is slow, always fails, or is called twice | `connMethodsOk` lets any thread call `Close` any number of times, beside `Read` and `Write`, and asks for no thread token. `Stop` closes a transport at most once (`state == closing`). Run |
| A listener whose second `Close` panics | `lisClosable` excludes it, and `Serve` has already removed the listener from `s.lis`: `Stop` closes none |
| A connection still in its handshake when `Serve` returns | It is counted in `serveWG` before its goroutine starts, so `Stop` waits. No `Add` can meet that `Wait`, since no `Serve` runs. Run, with a client that stops in the middle of the preface |
| Stats handlers that see events after `Stop` | `ConnEnd` always comes before `Stop` returns. RPC events do come after it, and their types stay those of `rpcEvIs` (`End.Error` nil or `*status.Error`). Run |
| A handler or interceptor that outlives `Stop` and uses its stream or context | `SendMsg` gives `*status.Error`, `RecvMsg` a type of `srvStreamErrTy`, the context is cancelled. A lost connection gives the same. Run |
| A handler or interceptor that calls `Stop` itself | It closes the transports and does not wait for handlers. With `WaitForHandlers` it blocks: no panic. Run without that option |
| Server workers: a send on the channel that `Stop` closes | The only sender runs inside `HandleStreams`, which has ended for every connection. The option has no spec either. Run |
| Credentials, `WaitForHandlers`, a tap handle | No spec makes these options, and `grpcSrvOpt` fixes the option's type, which a program cannot build itself. |
| Large messages: a pooled buffer freed twice when the transport closes | `finish` skips a frame that is being written. Run, 200 KB messages both ways |
| Keepalive's age limit draining a transport while `Stop` closes it | `Drain` puts into a closed queue, which drops it. Run, with ages of 0 to 3 ms |
| `gs.ServeHTTP` behind `http.Serve`, beside `Serve` and `Stop` | `ServeHTTP` is stuck in the model, so no proof reaches it. In Go it does not panic either. Run over TLS |
| `GracefulStop`, `GetServiceInfo` or `RegisterService` afterwards | No spec for the first two; the third needs `grpcSrvNew`, which `Serve` took. The first two run without a panic |
| Tracing on (`EnableTracing`) | `grpcSrvNew` holds `tracingOff`. By reading, `Stop` also clears `s.events` under the lock |
| Client promises broken by `Stop` (a call run twice) | A client sees a lost connection, which the axiom already allows: the keepalive options close transports in the same way |

## Runs

Race detector on, then once more without it.

* `TestModes`: 12 combinations of handler-calls-`Stop`, wrapped connections, workers and `WaitForHandlers`. Each has 200 servers with 3 clients, a unary call and a stream each. No panic, no race.
* `TestBig`: 480 servers with 4 streams each. No panic, no race.
* `TestMux`: 100 servers over both paths. No panic, no race.

**A hang, not a panic.** Two earlier versions of `TestMux` hung in `Stop`. In both, handlers were released only after `Stop` returned, and one more call arrived through `ServeHTTP` during it.
By reading, `Stop` closes the transports once and then waits until `s.conns` is empty. While it waits, `addConn` still accepts a transport from `ServeHTTP`, and nobody closes that one.
`Serve` cannot cause this, because `serveWG` is waited for first. The text does not promise that `Stop` returns, so it stays true.
It matters for order D of the request (`stopServers`, TLS with HTTP), if that ever needs a spec.

## Wording

Add to the docstring of the new spec:

> `Stop` runs the connections' `Close` on its caller's goroutine, holding the server's lock. The listener contract allows it (`connMethodsOk`: any thread, any number of times).
> Handlers and stats handlers may still run after `Stop` returns; they see what a lost connection gives.

> Partial correctness: `Stop` waits for every connection's goroutine, and does not return if one never ends (a handler that calls `Stop` under `WaitForHandlers`; a call that arrives through `ServeHTTP` meanwhile).

I agree with one call instead of `□`. The stronger text looks true (repeated and simultaneous calls ran), but nothing needs it.

## Not tried

* No Lean proof of a counterexample, since no Go program panicked.
* Orders B, C and D of the request, which the text does not claim.
* That `Stop`'s translated body meets the text: that is the proof of the model, still open.
* The suggested rewiring (`Serve.specStop` beside `Serve.spec`).

---
*Added 2026-12-26 by the author of the request, not by the reviewer:* the sentence "Every method it calls has a translated body" was wrong. `grpcsync.Event.Fire`, which `Stop` calls, had none; `etc/pin-check.py` found it. It is translated in `b56cb0c4dea` (`p2-su-servestop/2026-12-26`), before the axiom.
