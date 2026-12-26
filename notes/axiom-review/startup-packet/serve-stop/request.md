# Request: `Stop` may be called once grpc's `Serve` has returned

A request, not approved. It is on a local branch of its own, `p2-su-servestop/2026-12-26` (`ede35e8744b`, on `cb3c3a8eafc`), and in no other branch.
It strengthens the post of the existing axiom `grpc.Server.Serve.wp_proof`. It adds no axiom. It needs one more function translated, `grpcsync.Event.Fire` ("Configuration" below).

## Text

Old (`Spec/google_golang_org/grpc/Server__Serve.lean`), for every `gs lis a Svc`, on a machine of at most `2 ^ 30` threads:

```lean
{{ isPkgInit pkg_id.google_golang_org.grpc ∗ grpcServeTok gs lis a Svc }}
  (App (Val (gs @!! go.GoType.PointerType google_golang_org.grpc.Server.ty @!! go!"Serve")) (Val #lis))
{{ (err : GoInterface), RET #err; True }}
```

New: the same, but for the post.

```lean
{{ (err : GoInterface), RET #err;
    WP (App (Val (gs @!! go.GoType.PointerType google_golang_org.grpc.Server.ty @!! go!"Stop")) (Val #())) {{ v, ⌜v = #()⌝ }} }}
```

It says: once `Serve` has returned, with any result, one call of `gs.Stop()` by any thread does not panic.
It says nothing of a `Stop` before or during `Serve`, of `GracefulStop`, of a second `Stop`, or of handlers that still run.
It does not say that `Stop` returns.

The new text is `grpc.Server.Serve.specStop`. The axiom keeps its name, `grpc.Server.Serve.wp_proof`.

## Reason

`server/embed/serve.go`, `(*serveCtx).serve`, for a client address without TLS:

```go
defer func(gs *grpc.Server) {
	if err != nil {
		sctx.lg.Warn("stopping insecure grpc server due to error", zap.Error(err))
		gs.Stop()
		...
	}
}(gs)
...
grpcl := m.Match(cmux.HTTP2())
sctx.startHandler(errHandler, func() error { return gs.Serve(grpcl) })
...
err = server()     // m.Serve
sctx.close()
sctx.wg.Wait()     // gs.Serve has returned
return err
```

`Stop` has no spec, and the axiom gives nothing of the server back. So the call cannot be proved.

## Every order of `Serve` and `Stop` in embed

| Order | Where | On our path | Covered |
|---|---|---|---|
| A. `Serve` returns, then the deferred `Stop` | gRPC and HTTP on one port: `m.Serve` fails, `wg.Wait`, `Stop`. `gs.Serve` may have failed or not | yes | yes |
| A'. The same with gRPC only | `return gs.Serve(sctx.l)`, then `Stop` | no: no `--listen-client-http-urls` | yes |
| B. `Stop` beside or before `Serve` | an address with and without TLS whose TLS configuration is wrong: `return tlsErr` | no: no TLS | no |
| C. `GracefulStop` while `Serve` runs, then `Stop` after a timeout, perhaps beside A's `Stop` | `Etcd.Close`, `stopServers` | see below | no |
| D. `Stop` of a server run by `ServeHTTP` | `stopServers`, TLS with HTTP | no: no TLS | no |

`Etcd.Close` (order C) has two callers in the etcd program:
- the interrupt handler (`etcdmain/etcd.go:184`). It runs only if a member gets a signal, which is zeldovich's open choice;
- `StartEtcd`'s own failure. After `serveClients` only `serveMetrics` can fail, and only with `--listen-metrics-urls`, also an open
  choice. That path has a known bug, `issues/etcd-embed-metrics-listen-send-on-closed.md`.

If either choice brings order C onto our path, this text is not enough. `Stop` and `GracefulStop` then need a right that can be used
while `Serve` runs. The runs below found no panic in order C, but no text is proposed for it.

## Is the new text derivable from the old?

No. The old text names no `Stop`: it holds of a server whose `Stop` panics (`old_witness` proves it of a `Serve` alone).
The new text gives the old (`old_of_new`).

It could be a theorem with no axiom: both bodies are translated from our model `models/grpc/server.go`. That is the proof of
`Serve` itself, which is not done, and it is also blocked by the opaque `grpcCliPI`. A proof of `Stop` alone does not help, because it needs
the server's state from `Serve`.

## Evidence in the source

grpc-go v1.84.0 `server.go` (`Serve` 906, `stop`), read against the model. The model drops channelz and the server workers. `internal/grpcsync/event.go` is the same file in both.
- `Serve`'s deferred functions close its listener and remove it from `s.lis`. So `Stop` closes no listener.
- `serveWG.Wait` waits for connections still in their handshake. No later `Add`: the right to serve is used up, so there is no other `Serve`.
- `Stop` closes each transport and waits until `s.conns` is empty. `Close` of a transport beside its reader is what a keepalive timeout does already.
- `s.conns = nil`. A later `addConn` closes its transport, a later `removeConn` reads a nil map. Neither panics.
- `serverWorkerChannelClose` is set by `NewServer` whenever there are workers, and runs once.

## Go runs

`go/`, run with `-race` on the real grpc (`go-real.log`) and without it on the model (`go-model.log`). All pass on both.

| Test | What it runs |
|---|---|
| `TestEmbed` | etcd itself: a put, an open watch, then the client listener is closed. The log shows that the deferred `Stop` returned |
| `TestStopAfterServe` | cmux, 3 blocked calls and 3 open streams, 200 rounds: `Serve` fails, `Stop`, then four more at once |
| `TestFailedServe` | `Serve` of a closed listener, then `Stop` |
| `TestHandlerAfterStop` | a handler still running after `Stop`: `RecvMsg` and `SendMsg` give `*status.Error` |
| `TestStopOptions` | server workers, `WaitForHandlers`, keepalive; and `Stop` called by a running handler |
| `TestStopBesideServe` | order C, and `Stop` before `Serve`: not claimed, no panic seen |

Stronger texts that are false. Each program panics.

| Variant | Output |
|---|---|
| no handler runs once `Stop` has returned | `claim: no handler runs once Stop has returned` |
| `Stop` of any `*grpc.Server` | `invalid memory address or nil pointer dereference` (`new(grpc.Server).Stop()`) |
| the server may serve again | `claim: the server can serve again: grpc: the server has been stopped` |
| `Stop` waits for the calls | `claim: Stop waits for the calls: ... Unavailable ... EOF` |
| `Serve` returns an error that is not nil | `claim: Serve returns an error` (it is nil after a `Stop`) |

True, by reading and these runs, but not asked for: any number of calls of `Stop` after `Serve` (`□` in front of the `WP`).

## Attack (the `axiom` skill's method)

I looked for a program that panics and has a proof from the new text. I found none. These are the author's attempts; the review tried more.

- **Another `Serve` of the same server, still running.** It would let `Stop` close a listener in use. Not provable: `grpcServeTok` holds `grpcSrvNew`, which owns the server's fields, and `Serve` takes it.
- **A server overwritten after `Serve`** (`*gs = grpc.Server{}`, then `Stop`). Not provable for the same reason.
- **`RegisterService` after `Serve`**, which is fatal: it needs `grpcSrvNew` too.
- **`Stop` twice.** The text gives one call.
- **`Stop` from a handler, with `WaitForHandlers`.** It blocks for ever. That is no panic, and the text does not promise that `Stop` returns.
- **A handler surprised by `Stop`.** It sees what a lost connection gives, with error types the axiom already names (`srvStreamErrTy`).
- **A connection whose `Close` is not safe beside a read.** The listener contract already lets any thread close it.

## Our law from the new text

- `law_of_new` (`ServeStop.lean`): the new text is `embed.grpcServeStop.law`, by `h`.
- Our law says today that `Stop` may be called any number of times. It must be cut to one call. `embed-law.patch` does it: `grpcStopOk`
  is the `WP`, no longer persistent. `serve`'s proof needed five changed lines and one small lemma.
- With the patch, `EtcdMainLawsLinked` and `MainBranchHoldsLinked` build (`b3.log`).
- `witness`: a `Serve` that returns nil and a `Stop` that does nothing meet the text. This shows only that the text is consistent for simple bodies.
- All use only Lean's three axioms.

## Configuration: `Event.Fire`

`Stop` calls `grpcsync.Event.Fire`, which had no translated body. The axiom would have spoken of a method that nothing pins. `etc/pin-check.py`
found it; the reading and the review had missed it. `Code/google_golang_org/grpc/internal/grpcsync.toml` now names it, and goose translates its real
body (`models/grpc`, five lines). No axiom and no trusted body is added. It is a commit of its own, `b56cb0c4dea`, before the axiom's.

With it, `etc/pin-check.py` has the base's 6 new findings again, and none is `Stop`'s (they are about `net.TCPConn`'s `ReadFrom`, `SyscallConn` and
`WriteTo`, on this axiom and on `http.ServerServe_implOk`). The check follows every function and method that the translated bodies name, so all of
`Stop`'s are pinned: `stop`, `closeListenersLocked`, `closeServerTransportsLocked`, `serverTransport.Close` and what they call. What is left are calls through
an interface, whose body the value decides:

| Call | Why it is safe |
|---|---|
| `net.Conn.Close` | the listener contract (`connMethodsOk`) |
| `sync.Locker.Lock`, `Unlock` (in `Cond.Wait`) | the server's own mutex |
| `net.Listener.Close` | not reached: `Serve` has removed its listener |
| `traceEventLog.Finish` | not reached: `s.events` is nil, as tracing is off (`tracingOff`) |

## Trust rows, measured

Full builds pass at `cb3c3a8eafc`, with `Event.Fire` alone, and with the axiom. The branch's baselines are not updated. (At `cb3c3a8eafc` they are
already out of date, for all the names below.)

| Step | Names whose fingerprint moves |
|---|---|
| `Event.Fire` | 35, listed below. No text changes: `grpcsync`'s `Assumptions` have one more entry |
| the axiom | one: `grpc.Server.Serve.wp_proof`, 1969205360288768174 to 8096862085018251177 |

- The axiom's row moves in `etc/tcb-baseline.txt` and in ten collections: `etcd-dist`, `etcd-robust`, `etcd-robust-stage1`, `grpc`, `grpcdriver`,
  `k8s-all-single-process`, `k8s-dist`, `k8s-robust`, `putget-dist`, `quepaxa`. No row comes or goes in either step.
- Without `Event.Fire` the axiom moved the same one name (13685610400600670839 to 17924347369355784256).
- `etc/model-param-allow.txt`: six reviewed pairs name the statement (`spec/Svc?...`) and now say `specStop/Svc?...`. The check then gives the base's
  result: 200 findings accepted by 80 pairs.
- `etc/challenges/quepaxa.toml`: the axiom's reason has a clause on `Stop`.
- The other gates say what they say at the base.

The 35 names that `Event.Fire` moves:

```
AlarmMember.String.implOk
EtcdServer.leaseTimeToLive.implOk
EtcdServer.leaseTimeToLive.implOk_peerProto
EtcdServer.monitorClusterVersions.implOk
EtcdServer.monitorStorageVersion.implOk
Perennial.raxos.msg.pbDecideRequestT_reqReg
Perennial.raxos.msg.pbDecideResponseT_repReg
Perennial.raxos.msg.pbDecisionsT_reqReg
Perennial.raxos.msg.pbEmptyT_repReg
Perennial.raxos.msg.pbProposerMessageT_reqReg
Perennial.raxos.msg.pbRecorderResponseT_repReg
RangeRequest.String.implOk
auth.authStore.AuthInfoFromTLS.implOk
auth.newTokenProviderJWT.implOk
auth.redactToken.implOk
bootstrap.wp_proofOne
bootstrap.wp_proofRestart
bootstrap.wp_proofUnserved
bootstrap.wp_proof_dist
grpc.ClientConn.Invoke.wp_proof
grpc.ClientConn.NewStream.wp_proof
grpc.Server.Serve.wp_proof
grpc.WithKeepaliveParams.wp_proof
grpc_prometheus.NewServerMetrics.implOk
grpc_prometheus.ServerMetrics.InitializeMetrics.implOk
grpc_prometheus.ServerMetrics.StreamServerInterceptor.implOk
grpc_prometheus.ServerMetrics.UnaryServerInterceptor.implOk
pbTxnRequestT_reg
storage.NewBackendQuota.wp_proof
storagefeature.defaultFeatureSupportChecker.CheckClient.implOk
streamKeyFromCtx.implOk
txn.WarnOfExpensiveRequest.implOk
txn.WarnOfFailedRequest.implOk
txnRequestStringer.String.implOk
v3rpc.logUnaryRequestStats.implOk
```

## Statements that change

| Name | Change |
|---|---|
| `grpc.Server.Serve.wp_proof` (axiom) | over `grpc.Server.Serve.specStop`, not `spec` |
| `grpc.Server.Serve.wp_proofSpec` | new theorem: `spec`, from the axiom |
| `embed.grpcStopOk` | one call, not persistent |
| `embed.grpcServeStop.law` | the same text over it: one call, not any number |

`grpc.Server.Serve.spec` does not change, nor does any caller's proof. Five places now take `wp_proofSpec`: the `Link.lean` of `cluster3`, `etcdstart`,
`grpcdriver` and `grpcproxy/server`, and QuePaxa's `Replica/Results.lean`. Two of the links are generated, so `etc/gen-link.py` knows the name.
The law is still a hypothesis of the results: nothing links it to the axiom.

## Reviewed

`/shared/tmp/ps2/p2-su-audit/review-serve-stop.md`: no counterexample, no change of the statement. The reviewer is another agent of the same team, not an outsider.
- Added to the axiom's docstring at the reviewer's request: `Stop` closes connections on its caller's goroutine; handlers and stats handlers may still run after it;
  `Stop` may never return. The reviewer saw such a hang when a call arrived through `ServeHTTP` during `Stop`.
- The review says that every method `Stop` calls has a translated body. That was wrong (`Event.Fire`); a note at its end says so. It was not reviewed again since.

## Overlap with #102 item 6 (d4)

None that conflicts. I read their notes and changed nothing of theirs.
- `GracefulStop_dist.spec` is a draft definition: no axiom, no user. It is of `GracefulStop` during `serve_dist`. Nothing in it speaks of `Stop` after `Serve`.
- Their change to `http.Serve`'s axiom (`d4-serve-close`) is of net/http, not of grpc.
- `LEAD102-6.md` names a possible later claim: `Stop` with `WaitForHandlers`, after which all handlers have returned. It would be stronger than ours, with
  a right to stop a running server. Ours neither gives nor excludes it. If both land, both change the row of `Serve`, or theirs takes a separate axiom.
- They leave `stopServers` to us (comment 8025123361). It is order C, which this text does not cover.

## Files

Measurements: `../axrows/` (`base.log`, `fire.log`, `servestop2.log`; `names.py` compares two).
`ServeStop.lean`, `embed-law.patch`, `go/`, `go-real.log`, `go-model.log` (run with `model.mod`), `b3.log`.
