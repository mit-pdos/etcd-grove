# The client stream an interceptor sees is a `*clientStreamWrapper` (spec defect, ours; 2026-12-15)

Found by coordinator-E reviewing the dyn batch (#94 7753660214). It is a defect of this repository's spec of
grpc's streamer, not a bug in grpc.

**What grpc does.** `NewClient` calls `chainStreamClientInterceptors` (grpc-go v1.84.0 `clientconn.go:223`,
`:549-567`). That function always appends `defaultStreamInterceptor` to the connection's stream interceptors, so
`cc.dopts.streamInt` is always set: `NewStream`'s `else newClientStream(...)` branch never runs.
`defaultStreamInterceptor` (`stream.go:225-237`) calls the streamer it is given (`newClientStream`) and returns
`&clientStreamWrapper{ClientStream: cs, desc: desc}`.

The wrapper's methods differ observably from `*clientStream`'s (`stream.go:163-223`):
- `SendMsg` on a non-client-streaming method maps `io.EOF` to `nil` and calls `CloseSend`.
- `RecvMsg` on a non-server-streaming method reads twice, and errors if a second message arrives.

The model does the same: `models/grpc/clientconn.go:365` is the chain, called at `:161`.

**What the spec says.** `grpcStreamerOk` (`Proof/google_golang_org/grpc/InvGrpcStreamer.lean`) is the contract of
"grpc's streamer". Its docstring, and `ClientConn.NewStream.spec`'s, said that `NewStream` calls the connection's
interceptor with `newClientStream`, or calls `newClientStream` itself when there is none. Both statements are wrong
on this point: the streamer an interceptor receives is the chain's, and its stream is the wrapper. Its post states
the stream through `cliStreamIs`, which does not fix the stream's dynamic type, so the text was not refuted by a
type. Whether `cliStreamIs`'s `SendMsg`/`RecvMsg` clauses hold of the wrapper's behaviour on every method kind is
open.

**The dyn batch's pin was false.** The dyn batch first pinned the stream as `mkOk (ptr clientStream) #l`, which is
false of the real code. That pin is dropped. Its four `dyn` rows (`NewStream`'s `.CloseSend .Context .RecvMsg
.SendMsg`) stay in the pin baseline, and the docstrings now describe the chain.

**The fix (follow-up, separate review).** Pin the stream as `ptr clientStreamWrapper`, translate the wrapper's
methods (they are in the model), and restate `cliStreamIs` over the wrapper's behaviour, or model
`defaultStreamInterceptor` explicitly in the spec. That change needs a ledger entry and goes to E as its own
review (branch `p2-pinwrap/2026-12-15`).

**Resolved on `p2-pinwrap/2026-12-15` (pending E's review).** `grpcStreamerOk` now pins `ptr clientStreamWrapper`.
That fix found a second false clause: `cliStreamIs`'s `RecvMsg` error arm (and `cliBidiStreamIs`'s `Recv` error
arm, which is derived from it) said the receive token stays at `L`. On a method that is not server-streaming, the
wrapper reads twice, so a failed call may already have consumed responses. The arm is now
`∃ L', L <+: L' ∗ cliRecvTok γ L'`. Evidence and the ledger entry: `notes/axiom-review/pindyn-wrap.md`,
`notes/specs-only/ledger.md`.
