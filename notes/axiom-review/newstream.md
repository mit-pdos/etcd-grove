# Axiom review: `grpc.ClientConn.NewStream.wp_proof`

2026-12-22, on `7ccb147c2a1` (after the three gRPC repairs of `d4-deccx-fix`). The axiom
(`Proof/google_golang_org/grpc/ClientConn__NewStream.lean`) says that `NewStream` is the connection's stream
interceptor over grpc's streamer; what it claims of grpc is `grpcStreamerOk` (`InvGrpcStreamer.lean`) and, of the
stream, `cliStreamIs` (`InvGrpcStream.lean`). Go: grpc-go v1.84.0, go1.27.3; line numbers are that version's.
This pass covers the cases left open in `grpc-server-options.md`.

## Verdict: survives the attacks below

No program was found that has a proof from the axiom and panics, so there is no Lean counterexample. The connection
predicate, a premise of the axiom, said less than `NewClient` requires; it is now tightened ("The premise").

## Attacks

Tests are in `examples/axiomcx/newstream`; "run" means the test passes, "read" means only the source was read.

| case | what Go does | why the axiom stands | how |
|---|---|---|---|
| a handler's error whose status is OK | the client gets every message, then `io.EOF`, and `io.EOF` again after it | `io.EOF` gives only `downClosed`: the handler returned after these messages, not that it returned nil | run, 300 streams: `TestStatusOKError` |
| a handler that panics | its server's process dies; the client gets a `*status.Error` | the client's error arm; a server's handler has a proof that excludes the panic | run: `TestHandlerPanics` |
| compression, codecs | an unknown compressor or codec is a `*status.Error`; gzip works | no call option of the contract sets one (`grpcScalarOptTys`), and the results would fit | run: `TestCompression` |
| message size limits of -1 | a `*status.Error` | the error arm | run: `TestCompression` |
| an interceptor that calls the streamer twice, or after `NewStream` returned; a nil interceptor | one stream and one handler run per call; nil is no interceptor | `grpcStreamerOk` is persistent, one stream per call | run: `TestInterceptor` |
| `GracefulStop` during 15 concurrent streams | 14921 of 15000 complete, 79 fail with a `*status.Error`; no message lost, repeated or reordered; no request handled twice | the streams' arms | run, 1000 stops, also with `-race`: `TestGracefulStop` |
| extreme client keepalive parameters (left free by the predicate) | all 25 combinations of the least and greatest values, -1, 0 and 1 complete | no claim depends on them | run, on short streams that send no ping: `TestKeepalive` |
| keepalive pings on a stream open for 31 to 35s | allowed by the server: 3 pings, the stream completes. Too many for the server: `Unavailable` after 31s. A server that stops answering: `Unavailable` after 11s | the streams' error arms | run, pings counted on the wire by a proxy: `keepalive_test.go` |
| a transparent retry whose replay fails: a bare `io.EOF` with no handler run (grpc-go issue 9443) | `retryLocked` returns it (`stream.go:897-918`) | the error arm of `RecvMsg` admits `io.EOF`, so a proof cannot conclude `downClosed` from the value | run on the model only: one `io.EOF` before any message in 45,000 streams of `TestGracefulStop` in its random mode (whether the handler ran was not recorded). Never seen with the real library |
| an exhausted retry policy: a `*fmt.wrapError` (`stream.go:867`), not the `*status.Error` of `grpcErrShape` | confirmed | the connection has no service config (`connMuInv`: `sc` is nil), and targets resolved by DNS are excluded | run: `TestWrapped`; the exclusion read |
| credentials that return a wrapped status error: also a `*fmt.wrapError` | confirmed | `NewClient` asks `perRPCCredsOk` (no error) of every credential | run: `TestWrapped`; the exclusion read |
| `Context()` before the first response, `CloseSend` after a failed send, either again | the stream is committed, or the call does nothing | as claimed | read |

## The premise

Until this change `grpcConnCore` (`InvDial.lean`), a premise of `NewStream` and `Invoke`, covered connections on which
grpc panics (`TestOutsideNewClient`):

- **Buffer sizes.** `math.MaxInt` as the write or read buffer size panics in the transport. `connDialFactsOk` now says
  that both are grpc's default, 32768 bytes. The value comes from `defaultDialOptions`, which is translated: its proved
  spec (`dialOptsDefault`) now gives both sizes. `NewClient`'s proof did not have this fact before.
- **Two or more credentials.** The arm `⌜2 ≤ pcs.length⌝` stated nothing of them, so they could panic. It now keeps
  `perRPCCredsOk` of each, which `NewClient` already required.

**No proof reached such a connection.** The producers of the predicate, from a text search and from a scan of every
constant under the 295 root modules for direct uses of its definitions; the other uses of `grpcConnCore` only take it:

| where | what it makes | why both cases are excluded |
|---|---|---|
| `Proof/google_golang_org/grpc/NewClient.lean:486` | `grpcConnCore`, the only place that builds it | the options start at `defaultDialOptions` and each option keeps the fields it does not set (`dialOptsKeep`), and none sets a size; the spec asks `perRPCCredsOk` of every credential |
| `NewClient.lean:501` | `grpcConnFresh` | over the same core |
| `ClientConn__exitIdleMode.lean:176,264,289` | `grpcConnFresh` | gives back the core it was given |
| `InvNewClient.lean:362` | `grpcConn` | releases `NewClient`'s `grpcConnFresh` |

**Both axioms claim less.** `newstream/Weaker.lean` proves that the new predicate implies the old one, and that each
new spec follows from the old spec. Of the axioms the results rest on, only these two reach the predicate, on the premise side.

**Trust-base rows** (counted against `d4-authq-land` `dd52a11b386`, which contains lean `14cb55d9b16`; approved by coordinator E, #102 7979562859, and
updated in the baseline and the collections in the landing of `d4-oncecleanup/2026-12-22`). In both, the
changed definitions are `connDialFactsOk` and `grpcConnCore`, each on the premise side only. No theorem of a
`TopLevelRobustness` module (227) reaches a change.

| axiom | fingerprint | collections |
|---|---|---|
| `grpc.ClientConn.NewStream.wp_proof` | 4370636414175579680 -> 5109100130101005466 | main and 15 |
| `grpc.ClientConn.Invoke.wp_proof` | 401283879025651907 -> 17932450857757085249 | main and 20 |

**No verified program sets either size**, and neither does etcd at `7231ab3594c`; only the counterexamples in
`examples/axiomcx` do (a text search).

## Found on the way: a grpc-go panic

A negative `MaxRetryRPCBufferSize` makes `NewStream` panic with a nil dereference: `bufferForRetryLocked` calls `cleanup`,
which is nil for the operation that opens the stream (`stream.go:508,1047`; `TestOutsideNewClient`). The contracts
exclude it: the option is not in `grpcScalarOptTys`, and the connection has no default call options. etcd
at `7231ab3594c` does not name the option, and five searches of grpc-go's issue tracker found no report. Recorded in
`nonissues/grpc-negative-retry-buffer-panic.md`.

## Not tried

- A run of the real library that produces the bare `io.EOF` of issue 9443.
- Stats handlers, custom dialers, other transport credentials: `connDialFactsOk` excludes them.

The tests also pass against `models/grpc`, except those of compression, retry policies, buffer sizes and pings, which the
model does not have (`models/grpc/gomodel.py examples test -tags grpcmodel ./axiomcx/newstream`).
