# Axiom review: `grpc.Server.Serve.wp_proof`, `grpc.ClientConn.NewStream.wp_proof` and receiving again after an error

Found by the independent axiom pass of `d4-errwhy` (2026-12-22, finding 1); fixed 2026-12-22 on
`d4-deccx-fix/2026-12-22` (coordinator-E, #101 7962768916). A bug of this repository's own specs, not of grpc-go or
etcd. Go: grpc-go v1.84.0, go1.27.3.

## Verdict: FALSE, refuted in Go, and in Lean for the unary case; fixed

The contracts let a program receive again after an error, and promised that a later success is the peer's next message:

- `grpcDecOk` (`Proof/google_golang_org/grpc/InvGrpcBase.lean`), the `dec` that `Serve` gives a unary handler, was
  persistent: any number of calls, each success yielding the call's request.
- The streams (`InvGrpcStream.lean`: `srvRawStreamIs`, `srvRawStreamIs_old`, `srvRawStreamIsW`, `srvStreamIs` from
  `Serve`; `cliStreamIs`, `cliBidiStreamIs` from `NewStream`) gave the receive token back after any error.

grpc-go's `parser.recvMsg` (`rpc_util.go:797`) refuses a message over the receive limit after reading only its 5-byte
header. The next receive parses the message's body, bytes the peer chose, as a new header and message. `dec` is the
stream's `RecvMsg` (`server.go:1283`).

**Go**, `examples/axiomcx/deccx`, over TCP: the peer sends one 15-byte message under a limit of 10 bytes, and the
receiver gets `"bad"`, which was never sent.

| test | receiver | result |
|---|---|---|
| `TestCount` | a unary handler calling `dec` up to three times | 471 to 514 of 1000 calls |
| `TestCrash` | the same, its panic not recovered | the server's process dies |
| `TestServerStreamRecvAgain` | a stream handler | 200 of 200 streams |
| `TestClientStreamRecvAgain` | a client's stream (`MaxCallRecvMsgSize`) | 200 of 200 streams |

**Lean**, on unmodified `lean` (`0a93fbe78e4`), with that handler translated: `Handler_runOk` proves that the handler,
which panics in Go, does not, and meets the run contract `Serve`'s axiom asks for; `Handler_servesEnt` that it may be
registered. No `sorry`; `#print axioms`: Lean's three, and for the second `pbStringValueT_reqReg` and
`pbStringValueRT_repReg`. It stops short of a whole program calling `Serve`. The two stream cases are in Go only. The
proof is `grpc-dec-reuse/Refutation.lean`, as text. Branch `d4-deccx/2026-12-22` (`ff1e003631e`, on lean
`12ed995827c`) keeps it as a module, with the handler's Goose translation; it proves only against the old axiom.

**On the new text it no longer goes through.** It stops at the first step of `try_ok`
(`grpcDecOk dec … m not persistent`). With `dec` taken as owned instead, one call is proved (`try_ok`), and the handler
stops at its second call of `dec`: `unknown hypothesis Hdec`.

## The fix

- `grpcDecOk` is a weakest precondition for one call, owned by the handler, and is not persistent.
- After a receive's error other than the end of the stream there is no receive token, on both sides.

No premise is added. No proof needed the old form: no Go code that a proof covers receives again after such an error.
The generated handlers call `dec` once; the watch, keep-alive and range stream loops end or open a new stream.

Every such error loses the token, not only the over-limit one. After an error found once the message is read
(`rpc_util.go:952,1064`) the failed message is consumed, so a token at the old list would misplace the next one, and
the contract cannot tell the errors apart. grpc's interfaces say the stream is aborted (`stream.go:141-144,1706-1708`).
Nothing was found that documents `dec`.

## The end of the stream keeps the token

After `io.EOF` the token stays, as later receives return no message. Measured: 100 streams for each case, at least 1000
receives after the first `io.EOF` in each, all returning `io.EOF` (`TestServerRecvAfterEOF`, `TestClientRecvAfterEOF`;
five runs with `-race` pass).

| side | cases |
|---|---|
| server | the method client-streaming or not; in the handler, across the client's cancellation, after the handler returned |
| client | the method client-streaming or not; stream open, across a cancellation, after the connection is closed |

A method that is not client-streaming, called with no request, returns `Internal` on every receive and never `io.EOF`
(`TestServerNoRequest`).

**One case is untested.** grpc-go's issue 9443 (the `grpc/grpc-go` repository): when a transparent retry's replay
fails to write, the client's receive returns a bare `io.EOF` though no handler returned. By reading, a message of the
new attempt could still be received after it. The contract puts that `io.EOF` in the error arm (`cliStreamErr`), which
now gives no token, so nothing is claimed.

## The trust-base rows

All three repairs together: this one, the server options (`grpc-server-options.md`) and the replies' `send`
(`send-weak.md`). Counted on `ceb792776b5` against `lean` `e669ee49a98` (first on `68759be50f5` against `d5d40abba7b`: the same rows and changed definitions; five fingerprints moved with `lean`): fifteen rows change, none is new or gone.
**Approved:** coordinator-E, 2026-12-22, by definition name (#102 7969357726).

| axiom | fingerprint | changed definition | sign | claims |
|---|---|---|---|---|
| `grpc.ClientConn.NewStream.wp_proof` | 10969878082146099559 -> 4370636414175579680 | `cliStreamIs` | + | less |
| `grpc.Server.Serve.wp_proof` | 9658265210958762895 -> 14354366055172512975 | `grpcDecOk`, `srvRawStreamIs` (+); `srvOptsIs` (-) | + and - | less |
| `grpc_prometheus.ServerMetrics.InitializeMetrics.implOk` | 11466008475105519613 -> 9881538174832528289 | `srvOptsIs` | both | mixed |
| `grpc_prometheus.ServerMetrics.StreamServerInterceptor.implOk` | 8921077411718284990 -> 7197055948617682155 | `srvRawStreamIs` | both | mixed |
| `EtcdServer.leaseTimeToLive.implOk` | 12859365284070877518 -> 16321830596109873278 | `apply.adminRespRo` | both | mixed |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 8375736756575444258 -> 4410280191268594738 | `apply.adminRespRo` | both | mixed |
| `EtcdServer.monitorClusterVersions.implOk` | 13462364470638376837 -> 7987211953942114269 | `apply.adminRespRo` | both | mixed |
| `EtcdServer.monitorStorageVersion.implOk` | 3153287783158479794 -> 3950146250918848526 | `apply.adminRespRo` | both | mixed |
| `pbAuthEnableResponseT_reg` | 5414224346144867710 -> 4002275107966264174 | `pbAuthEnableResponse` | equation | see below |
| `pbAuthRoleAddResponseT_reg` | 1679405484505235873 -> 5206969451912089902 | `pbAuthRoleAddResponse` | equation | see below |
| `pbAuthRoleGrantPermissionResponseT_reg` | 9016616636309193898 -> 10705283729944551849 | `pbAuthRoleGrantPermissionResponse` | equation | see below |
| `pbAuthUserAddResponseT_reg` | 13881131925811736902 -> 17165033598435268061 | `pbAuthUserAddResponse` | equation | see below |
| `pbAuthUserGrantRoleResponseT_reg` | 17391234487929340549 -> 482309433445580234 | `pbAuthUserGrantRoleResponse` | equation | see below |
| `v3rpc.pbWatchRequestT_reg` | 13170026922888160418 -> 7821844088790585844 | `v3rpc.createReqSend`, `v3rpc.watchReqSend` | equation | see below |
| `v3rpc.pbWatchResponseT_reg` | 12978850841817076773 -> 10925499436656355134 | `v3rpc.watchRespMsg` | equation | see below |

The signs are from two polarity walks that agree on the first eight rows; the second does not cover the registrations.

**`Serve`, `NewStream`.** Each changed definition at + is weaker than before and `srvOptsIs`, at -, is stronger, proved in
Lean (`grpc-dec-reuse/Weaker.lean`, kept as text; built 2026-12-22, `#print axioms`: Lean's three for each).

**The interceptor.** It is given a stream and gives one to the handler. The one it gives promises less. The one it is given also
promises less, so there the axiom claims more: that the interceptor works on a stream with no receive after an error. That
holds, by reading: `monitoredServerStream.RecvMsg` (go-grpc-middleware v2.3.4, `interceptors/server.go`) calls the stream's
`RecvMsg` once, reports the error and returns it, and the interceptor itself never receives.

**`InitializeMetrics`.** It takes a server and gives it back; why the stronger result holds is in `grpc-server-options.md`.

**The four `EtcdServer` axioms.** `errwhy-etcdserver-axioms.md`, "`adminRespRo`".

**The seven registrations.** Each is an equation between a Go type and its model, so its sign says nothing; what counts is
where the model's `send` is used, by reading `Proof/google_golang_org/grpc`. A sender must give `send`, a handler for its
reply and a stream for its message, so the grpc axioms ask more and claim less. Two places go the other way.
A sender gets `send` back, but all that was added is persistent, so it gets nothing it did not have. And
`grpcRepliesBounded`, a premise of `Serve`, bounds only the replies that meet `send`, which are the ones sent. No receive
gives `send`. These rows are not implications proved in Lean.

No row of the otelgrpc handlers, the stats handlers or the unary interceptor changes.

Collections (21 in all):

- `EtcdServer.leaseTimeToLive.implOk`: etcd-dist, etcd-robust, etcd-robust-stage1, k8s-robust, lease-timing, server, v3rpc.
- `EtcdServer.leaseTimeToLive.implOk_peerProto`: etcd-dist, k8s-dist, lease-timing, putget-dist, server.
- `EtcdServer.monitorClusterVersions.implOk`, `EtcdServer.monitorStorageVersion.implOk`: etcd-all-single-process, etcd-dist, etcd-robust, etcd-robust-stage1, k8s-all-single-process, k8s-dist, k8s-robust, putget-dist, robust-scaffold, server.
- `grpc.ClientConn.NewStream.wp_proof`: cache-client, client, etcd-dist, etcd-dist-lease, etcd-robust, etcd-robust-stage1, grpc, grpcdriver, k8s-all-single-process, k8s-dist, k8s-robust, lease, lease-served, robust-scaffold, watch.
- `grpc.Server.Serve.wp_proof`: etcd-dist, etcd-robust, etcd-robust-stage1, grpc, grpcdriver, k8s-all-single-process, k8s-dist, k8s-robust, putget-dist, quepaxa.
- `grpc_prometheus.ServerMetrics.InitializeMetrics.implOk`, `grpc_prometheus.ServerMetrics.StreamServerInterceptor.implOk`: etcd-dist, etcd-robust, etcd-robust-stage1, grpc, k8s-all-single-process, k8s-dist, k8s-robust, putget-dist, v3rpc.
- `pbAuthEnableResponseT_reg`, `pbAuthRoleAddResponseT_reg`, `pbAuthRoleGrantPermissionResponseT_reg`, `pbAuthUserAddResponseT_reg`, `pbAuthUserGrantRoleResponseT_reg`: client, etcd-dist, etcd-robust, etcd-robust-stage1, grpc, k8s-dist, k8s-robust, putget-dist, robust-scaffold, v3rpc.
- `v3rpc.pbWatchRequestT_reg`, `v3rpc.pbWatchResponseT_reg`: cache-client, client, etcd-dist, etcd-robust, etcd-robust-stage1, grpc, k8s-all-single-process, k8s-dist, k8s-robust, putget-dist, robust-scaffold, v3rpc, watch.

The statements of `etcd_robust`, `etcd_robust_nocrash` and `k8s_robust` reach the same definitions with the same hashes
before and after (51036, 51037 and 58895 constants).

## The model

`models/grpc` does not have this behaviour, as of this branch. `readData` (`models/grpc/model_wire.go:238-260`) drops an
over-limit message's body, so the model's next receive is at the next real message. Its comment says "as grpc-go's does
before reading the message"; that holds for the first error only, since grpc-go leaves the body to be read. The change is
a separate branch.

Not an upstream bug: `nonissues/grpc-recv-after-oversize-error.md`.
