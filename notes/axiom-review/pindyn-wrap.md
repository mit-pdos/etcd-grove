# #94 dyn follow-up: grpc's streamer returns a `*clientStreamWrapper` (helper wrap, 2026-12-15)

Fixes the spec defect coordinator-E found reviewing the dyn batch (#94 7753660214), recorded by the dyn lead
on `p2-pindyn/2026-12-15` in `notes/axiom-review/grpc-streamer-wrapper.md`: `grpcStreamerOk`, the contract
of the streamer `grpc.ClientConn.NewStream.wp_proof` hands the stream interceptor, described
`newClientStream`'s stream, but the streamer is the chain's last, `defaultStreamInterceptor` over
`newClientStream`, whose stream is `&clientStreamWrapper{ClientStream: cs, desc: desc}`. Ledger entry for
the lead: `/shared/tmp/ps2/dyn/wrap/ledger.md`.

## Axiom: `grpc.ClientConn.NewStream.wp_proof` (through `grpcStreamerOk`)

- Class: G1/G2 (a produced value: the stream the streamer returns).
- dyn methods: `.SendMsg`, `.RecvMsg`, `.CloseSend`, `.Context` (through `cliStreamIs`'s `methods ci.ty`).
- Fix: the success arm pins the stream, `⌜cs = mkOk (ptr clientStreamWrapper.ty) #l⌝ ∗ cliStreamIs (mkOk
  (ptr clientStreamWrapper.ty) #l) ...`, in the shape the dyn batch's dropped `*clientStream` pin had
  (`3b645fd089a`). The four methods are the model's translated `(*clientStreamWrapper)` methods
  (`Code/google_golang_org/grpc/chunk3.lean:309-334`, `clientStreamWrapper.TypeAssumptions`:
  `ptr_SendMsg_unfold`, `ptr_RecvMsg_unfold`, `ptr_CloseSend_unfold` the translated bodies, `ptr_Context_unfold`
  the promotion through the embedded `ClientStream`), in `google_golang_org.grpc.Assumptions`
  (`clientStreamWrapper_instance`), which the axiom takes. The model's grpc translates the whole package with
  its bodies (`Code/google_golang_org/grpc.toml`: `translate = ["*", ...]`): no goose change.
- Go evidence: grpc-go v1.84.0 `clientconn.go:223` (`NewClient` chains), `:549-567` (the chain always ends with
  `defaultStreamInterceptor`), `stream.go:225-237` (`defaultStreamInterceptor` returns the wrapper on every
  success), `stream.go:151-223` (the wrapper's methods). The model: `models/grpc/clientconn.go:358-376` (called
  at `:161`), `models/grpc/stream.go:151-237` (identical to v1.84.0's), `stream.go:765-858` (`clientStream`'s
  `sentLast`/`CloseSend`, as v1.84.0's `stream.go:1053-1181`).
- Witness: none (the axiom is the transport's trust boundary, not an opaque body).

## `cliStreamIs` restated over the wrapper's behaviour

Checked per descriptor kind (the docstring of `grpcStreamerOk` has the argument with the line numbers):

| clause | client-streaming desc | not client-streaming | server-streaming | not server-streaming |
|---|---|---|---|---|
| `SendMsg` | the inner's | `io.EOF` -> `nil` (the transport's choice of the new list); success closes up after `L ++ [m]`, client keeps the token | - | - |
| `RecvMsg` | - | - | the inner's | two receives: `io.EOF` second -> `nil` (out keeps the first); second message -> status error, two consumed; second error -> error, one consumed |
| `CloseSend` | inner once (`closeSendCalled`); a second call only after the wrapper's own | same | | |
| `Context` | promoted: the inner's | | | |

The one clause that was false of the wrapper: `RecvMsg`'s error arm gave the receiver's token back at the old
list `L`. On a client-streaming descriptor a server that sends two responses (grpc's server does not stop it)
makes the wrapper return the cardinality error with both consumed, the inner stream not finished: a further
`RecvMsg` from a token at `L` would claim the third response is the `|L|`-th (`Dn a md |L|`), and its `io.EOF`
`downClosed γ L`. Restated: the error arm gives `∃ L', ⌜L <+: L'⌝ ∗ cliRecvTok γ L'` (in `cliStreamIs` and in the
derived `cliBidiStreamIs`). Every consumer drops the token on a receive error (the grpcdriver stubs and loops,
`lessor.recvKeepAliveLoop`, `watchGRPCStream.serveWatchClient`: the loop ends there), so no statement changes.

Alternative considered and not taken: making the weakening depend on the descriptor's `ServerStreams` (a flag
on `cliStreamIs`). It would need the descriptor hoisted out of the preconditions of `grpcStreamerOk`,
`streamIcOk`, `NewStreamNoIc` and `etcdNewStream`, and etcd's watch and lease descriptor facts (`watchDescOk`,
`leaseDescOk`, `etcdserverpbDescs`) strengthened with `ServerStreams`, for a token no consumer keeps.

## `NewStream`'s "or the streamer's" arm

Kept as stated, docstring fixed. With the chain always set, `NewStream` never takes its `else`; with no
interceptor dialed `streamInt` is `defaultStreamInterceptor` (`streamChainIs`'s `none` case), called with
`newClientStream`, which is exactly a call of grpc's streamer (`defaultStreamInterceptor` over
`newClientStream`): the spec's `none` arm, `WP (streamerCall str ...)`, is true as stated. Stating
`defaultStreamInterceptor` in the spec instead would only rename the same call.

## Callers adjusted

- `Proof/google_golang_org/grpc/NewStreamNoIc.lean`, `Proof/go_etcd_io/etcd/client/v3/Client__streamClientInterceptor.lean`:
  destructure the pin (`%l`, `%Hcsl`, `subst`), as `3b645fd089a` did.
- `Proof/google_golang_org/grpc/InvGrpcStream.lean`: `cliBidiStreamIs_of_raw`, `cliStreamIs_mono` (the arm passed whole).

No new trusted entries, opaques or axioms.
