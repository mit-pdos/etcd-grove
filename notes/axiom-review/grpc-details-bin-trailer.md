# Known gap: a `grpc-status-details-bin` trailer chooses the client's error description

Not a premise and not refutable today; recorded so that a proof that needs it finds it (coordinator-E, #101,
2026-12-22). Found by the axiom review of `handlerDescs` (2026-12-22, finding 2).

**What grpc-go v1.84.0 does.** A handler that calls `grpc.SetTrailer` with `grpc-status-details-bin` holding a
marshalled status, and returns an error of the same code with another message, makes the client's error carry the
trailer's message. `SetHeader` of the same pair does not, nor does a `grpc-message` trailer. Measured:
`examples/axiomcx/detailsbin` (`cd examples && go test ./axiomcx/detailsbin/`).

**What it would contradict.** `grpc.ClientConn.Invoke.wp_proof` says that an error whose description is in
`handlerDescs` is one the method's handler returned (its error outcome `Ψe` at that description), and
`grpc.Server.Serve.wp_proof` relays the handler's error to the reply's trailer as that; here the handler returned another.

**Why no proof reaches it.** `grpc.SetTrailer`, `SetHeader` and `SendHeader` have no spec, nothing gives a fact of
`ctx.Value(streamKey{})`, and the served stream's invariant `srvHdrLk` (`Proof/google_golang_org/grpc/InvGrpcSrvConn.lean`)
holds `trailer = nil`. This rests on a missing spec, not on a stated premise: `SetTrailer` has a translated body.

**If a proof ever needs it** (a handler that sets trailers), the exclusion of `grpc-status-details-bin` becomes a
restriction in the axiom's text, reviewed then.
