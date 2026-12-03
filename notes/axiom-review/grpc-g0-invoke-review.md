# r6 review: Invoke's error arm and NewStream's per-message errors vs the translated grpc model

Reviewer: r6 (independent, read-only). Worktree `/shared/etcd-grove-wt/grpc-model`, branch
`grpc-model/2026-12-02` at `9588b73788`. Real grpc-go: `google.golang.org/grpc@v1.84.0` (module cache),
x/net per its go.mod. Toolchain go1.27.3. Scratch tests: `difftest/` here.

Targets: `grpcInvokerOk`'s error arm (`d ∈ handlerDescs → Ψe d`; `d ∉ refusalDescs` under
`kvMethod ∧ noRefusalAt` and under `isGrpcRpcsNR`) and `grpcInvokerDone` (InvGrpc.lean);
`cliStreamErr`/`cliStreamIs` (InvGrpcStream.lean, InvGrpcStreamer.lean).

## Verdict: SOUND WITH CAVEATS

I found no run of the model, and no run of grpc-go v1.84.0, within the axioms' preconditions, in which an
Invoke attempt ends with a description in `handlerDescs` or `refusalDescs` that the handler's run did
not produce. One latent hole is real in both grpc-go and the model (caveat 1, shown by a Go test). Today
it is out of reach only because no spec lets a server handler set trailer metadata. The narrowed
`modelChooseMessage` is sound for these claims. Its third variant is not a text grpc-go makes
(caveat 2).

## Caveat 1 (latent, confirmed): `grpc-status-details-bin` in a handler's trailer replaces the message

`grpc-status-details-bin` is not a reserved header, neither in grpc-go nor in the model
(`model_http_util.go:45-62`, `isReservedHeader`). So:
- the server's `WriteStatus` keeps a handler's own trailer value when the status has no details
  (`model_transport.go:1385-1395`, grpc-go `http2_server.go writeStatus`, "Do not use the user's
  grpc-status-details-bin ... if we are even attempting to set our own");
- the client's `operateHeaders` puts it in `mdata` and calls
  `istatus.NewWithProto(code, grpcMessage, mdata["grpc-status-details-bin"])`
  (`model_transport.go:631`; `internal/status/status.go:49-73`). When the proto's code equals
  `grpc-status`, the proto's **message** becomes the status message, and the `grpc-message` header is
  dropped.

Test `difftest/detailsbin_test.go`: the handler calls `grpc.SetTrailer(ctx, "grpc-status-details-bin" =
Status{OutOfRange, compactedDesc})` and returns `status.Error(OutOfRange, "some other failure")`. The
client sees `OutOfRange "etcdserver: mvcc: required revision has been compacted"`. The result is the same
against real grpc-go v1.84.0 and against the model (`gomodel.py ... -tags grpcmodel`).

So a handler whose returned error has a description outside `handlerDescs` (no `Ψe` produced) can make
the client report `compactedDesc`, `futureRevDesc` or a refusal description. That breaks `Ψe d`, and
it breaks `noRefusalAt`/`isGrpcRpcsNR` if those speak of the error the handler returns, not of the
status the client decodes.

Why it does not refute the axiom today: no spec in `Spec/` or `Proof/` covers `grpc.SetTrailer`,
`grpc.SetHeader`, `grpc.SendHeader` or `ServerStream.SetTrailer` (grep: none), so no verified handler or
server interceptor can call them. etcd's server never calls them either (only
`server/proxy/grpcproxy/adapter/chan_stream.go` implements them).

Recommendation:
- State this as an obligation in `grpcServesEnt`'s and `Server.Serve`'s text: the client's description
  is the decoded status, and the handler sets no trailer key `grpc-status-details-bin`.
- Make that a premise of any future SetTrailer/SetHeader spec.
- Proving Invoke over the model needs it as an invariant of the server side.

## Caveat 2: the narrowed choice point's broken-pipe variant is not grpc-go's text

- The model's third variant, `connection error: desc = "transport: failed to write: write tcp A->B:
  write: broken pipe"`, comes from no code path of grpc-go v1.84.0. The string
  `"transport: failed to write: "` does not occur in the module, nor in x/net's http2 package (grep).
- In grpc-go, a loopy-writer I/O error does not close the streams. The reader then fails, and the
  status is `toRPCErr(ConnectionError).Desc`, which is `error reading from server: <read error>`
  (`http2_client.go:1759`, `rpc_util toRPCErr`).
- Measured (`difftest/msgs_test.go`, 180 refused heads, real grpc-go): `Internal "stream terminated by
  RST_STREAM with error code: FRAME_SIZE_ERROR"` 60 times and `Unavailable "error reading from server:
  EOF"` 120 times. Neither the reset nor the broken-pipe variant was seen.
- The reset variant's format matches Go's `net.OpError` (local->remote), so it is plausible, but it is
  unmeasured.
- `headerlimit_test.go`'s `headRefused` checks only the suffix `: write: broken pipe"`, so it cannot
  confirm the model's prefix.

So the inventory's "exact" overstates the third variant: it is an extra behavior, which is harmless
for soundness.

None of this matters for the descriptions. Every variant, and every text grpc-go could plausibly make
here, starts with `error reading from server: `, `connection error: desc = ` or `transport is closing`,
and contains none of the eight listed descriptions.

## Minor caveats

3. The client's description is not always the handler's. grpc-go's `encodeGrpcMessage` replaces
   invalid UTF-8 with U+FFFD, so for such messages decode(encode(x)) ≠ x. This is harmless here: every
   entry of `handlerDescs` and `refusalDescs` is ASCII, so a sanitized message cannot become one. It
   does matter to any reader that assumes the client's description equals the handler's.
4. That an attempt only reaches `addrs` rests on `grpcResolverAt` ("for good"), which is outside this
   review. etcd's `SetEndpoints`/autoSync must not be able to move the resolver.

## Attacks tried (all blocked for the target claims)

| Source of a client status message | Model / grpc-go | Why it cannot be a handler or refusal description |
|---|---|---|
| `modelChooseMessage` (narrowed) at `model_transport.go:273` | 3 fixed texts; the GooseLang body gives `def` or `variants[i-1]`, the same set as the Go body; translation checked (`chunk0.lean:8340-8351`) | all prefixed; address strings sit inside the prefix |
| `transportFailure` (any code) at its 3 other sites | `readFailed` "error reading from server: %v"; `Write` "transport: %v"; `errConnClosing` | prefixed; only the code is arbitrary |
| context errors: `FromContextError`, `toRPCErr(ctx.Err())`, `contextErr` | `ctxOk`: `isContext` (Canceled/DeadlineExceeded), `ctxQuiet` (nil), `ctxErrs` (`ctxErrMsg`, `clientErr` types) | messages are "context canceled" or "context deadline exceeded"; any other error is "Unexpected error from context packet: …" or Unknown with a context message. grpc-go v1.84 reads no `context.Cause` (grep) |
| dial and handshake errors | `connectionError{"transport: Error while dialing: "…}`, `"…authentication handshake failed: "`, `"error reading server preface: "`; `GrpcDialOpt` has no custom dialer | `toRPCErr` keeps the `Desc`, which is prefixed |
| pick failure, resolver error, closed connection | fixed texts; "name resolver error: %v"; `ErrClientConnClosing` | prefixed or fixed |
| per-RPC credentials | `perRPCCredsOk`: no error; `ValidatePair` failures are "header key %q contains…" | prefixed (a status a credential returned would pass through, but it is excluded) |
| outgoing metadata validation | "header key %q …", "there is an empty key…" | prefixed or fixed |
| encode and decode, size limits, cardinality | "grpc: error while marshaling: ", "grpc: failed to unmarshal…", "grpc: received message larger than max…", "cardinality violation…" | prefixed |
| RST_STREAM, malformed or extra HEADERS, content-type, grpc-status, metadata, header-limit (`modelChooseN(3)`) | fixed texts or "transport: malformed …" | prefixed or fixed |
| real grpc-go only: framer `errorDetail` (StreamError), GOAWAY debug data, non-200 `:status`, flow control | x/net messages ("invalid header field …%q"), "closing transport due to: …", "unexpected HTTP status code…" | prefixed or quoted; a grpc-go server never sends such frames |
| a trailer from a different call | model: one stream per connection; grpc-go: per-stream IDs | not possible |
| refused-stream / transparent retry | retried only when `unprocessed` (REFUSED_STREAM before dispatch, server's `modelChoose` at :1089) or the head was not written whole; no retry policy (empty method config) | the first attempt ran no handler; the second attempt's status is its own run's |
| deadline/cancel vs trailer race | `closeStream` is first-wins; the queue keeps the end | the result is either the run's status or a context message |
| server framework's own statuses | "grpc: error unmarshalling request", "unknown service/method", early aborts, DeadlineExceeded, RST CANCEL | prefixed or fixed; handler and interceptor errors are the server entry's obligation (`grpcServesEnt`) |
| `grpc-message` encoding | encode/decode is the identity on valid UTF-8 | see caveat 3 |
| trailer metadata `grpc-status-details-bin` | **replaces the message** | **caveat 1**: blocked only by the absence of a SetTrailer spec |
| `stuck()` points | `Panic "not modelled"`, no WP rule | no message can come out; a proof over the model must show they are unreachable |
| `grpcInvokerDone` (code 1) | model `onCallBegin` → `ErrClientConnClosing` (Canceled); canceled ctx → `newAttemptLocked` `toRPCErr` → `errContextCanceled` | matches |

## NewStream (`cliStreamErr`, `cliStreamIs`)

The streamer's errors, `cliStreamErr err grpcErrShape`, carry no description claim, only their shape:
`hasGRPCStatus ∨ eofIs`, `clientErr`, `statusErrOk`, `errCellOk`, `streamErr`. Every client-stream error
path in the model returns one of these:
- `io.EOF` (the write path, `stream.go:897-898`);
- a status: `toRPCErr`, `status.Errorf`, the transport `Status().Err()`, `cs.finish(toRPCErr(ctx.Err()))`,
  `ErrClientConnClosing`.

A raw `net` or wire error never escapes: `Write` returns it, but `sendMsg` maps it to `io.EOF`. Nothing
to refute on descriptions there. Caveat 1 would matter for streams only if a future stream spec claimed
descriptions (`ServerStream.SetTrailer` has the same effect).

## Not tried

- A Lean counterexample (no Lean on this host, and none is needed: no refutation).
- `noRefusalAt`'s and `grpcAddrAt`'s certification (which server answers at an address) and bridge
  forwarding.
- The server-side axioms beyond the details-bin interaction.
