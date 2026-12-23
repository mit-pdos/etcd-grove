# Axiom review: `grpc.ClientConn.NewStream.wp_proof`

2026-12-22, on `7ccb147c2a1` (after the three gRPC repairs of `d4-deccx-fix`). The axiom
(`Proof/google_golang_org/grpc/ClientConn__NewStream.lean`) says that `NewStream` is the connection's stream
interceptor over grpc's streamer; what it claims of grpc is `grpcStreamerOk` (`InvGrpcStreamer.lean`) and, of the
stream, `cliStreamIs` (`InvGrpcStream.lean`). Go: grpc-go v1.84.0, go1.27.3; line numbers are that version's.
This pass covers the cases left open in `grpc-server-options.md`.

## Verdict: survives the attacks below

No program was found that has a proof from the axiom and panics, so there is no Lean counterexample. Two parts of the
connection predicate say less than `NewClient` requires ("Loose, not reachable"); a repair is proposed, not applied.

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
| extreme client keepalive parameters (left free by the predicate) | all 25 combinations of the least and greatest values, -1, 0 and 1 complete | no claim depends on them | run, on short streams: no keepalive ping is sent, since grpc raises the interval to 10s: `TestKeepalive` |
| a transparent retry whose replay fails: a bare `io.EOF` with no handler run (grpc-go issue 9443) | `retryLocked` returns it (`stream.go:897-918`) | the error arm of `RecvMsg` admits `io.EOF`, so a proof cannot conclude `downClosed` from the value | read; `TestGracefulStop` never met it |
| an exhausted retry policy: a `*fmt.wrapError` (`stream.go:867`), not the `*status.Error` of `grpcErrShape` | confirmed | the connection has no service config (`connMuInv`: `sc` is nil), and targets resolved by DNS are excluded | run: `TestWrapped`; the exclusion read |
| credentials that return a wrapped status error: also a `*fmt.wrapError` | confirmed | `NewClient` asks `perRPCCredsOk` (no error) of every credential | run: `TestWrapped`; the exclusion read |
| `Context()` before the first response, `CloseSend` after a failed send, either again | the stream is committed, or the call does nothing | as claimed | read |

## Loose, not reachable

`grpcConnCore` (`InvDial.lean`), the axiom's premise, covers connections on which Go panics. Only `NewClient` makes
the predicate, and its contract excludes them, so no program reaches them today:

- **Buffer sizes.** `connDialFactsOk` does not bound `WriteBufferSize` and `ReadBufferSize`; `math.MaxInt` panics in
  `NewStream`'s transport (`TestOutsideNewClient`). No `GrpcDialOpt` sets them.
- **Two or more credentials.** The arm `⌜2 ≤ pcs.length⌝` states nothing of them, so they may panic
  (`TestOutsideNewClient`) or return a wrapped error. `NewClient` requires the contract of each, and the predicate
  forgets it.

**Proposed (needs approval: it changes the meaning of every axiom that takes a connection):** pin the two sizes to grpc's
defaults in `connDialFactsOk`, as `srvConnOptsAs` does for the server, and keep `perRPCCredsOk` of each credential in
the third arm. Both strengthen a premise, and `NewClient`'s proof has both facts. The number of rows was not counted.

## Found on the way: a grpc-go panic

A negative `MaxRetryRPCBufferSize` makes `NewStream` panic with a nil dereference: `bufferForRetryLocked` calls `cleanup`,
which is nil for the operation that opens the stream (`stream.go:508,1047`; `TestOutsideNewClient`). The contracts
exclude it: the option is not in `grpcScalarOptTys`, and the connection has no default call options. etcd's
sources do not name the option (searched in the checkout `etc/goose.py` keeps). grpc-go's issue tracker was not searched.

## Not tried

- A run that produces the bare `io.EOF` of issue 9443.
- Keepalive pings, on a stream open for more than 10s.
- Stats handlers, custom dialers, other transport credentials: `connDialFactsOk` excludes them.
- The model of grpc in `models/grpc`: these tests run the real library only.
