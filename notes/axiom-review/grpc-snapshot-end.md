# Snapshot EOF after a successful receive

**Verdict — survives the checks below.** Reviewed 2026-12-23 against grpc-go v1.84.0,
Go 1.27.3 and the repository's `models/grpc`. This verdict covers only the additional
guarantee in private draft `cd3a0978615e0e55d0158f6968cff1f82e70a8d0` for #102
and the empty-queue amendment in the diff of `7aa1c35a82d3a12dc1793a723b7882c8316294ac`.
The follow-up covers only that diff. No change to either contract appears necessary.
Preserve the nonempty prefix, the whole intercepted run, the error restrictions
after a response and the shared tokens.

## Claim reviewed

The two axioms are `grpc.Server.Serve.wp_proof` and
`grpc.ClientConn.NewStream.wp_proof`, in `Proof/google_golang_org/grpc/` with specs
in the corresponding `Spec/` files. References to Lean below are to the draft.

* `Serve` still takes `grpcServeTok` under the thread bound and returns `True`.
  The extra obligation comes through `grpcServesEnt` for a `.streamEnd` entry.
  `grpcStreamRunEndOk` (`InvGrpcRun.lean`) gives the run a raw stream, its two
  tokens at `[]`, the auxiliary token, context and stream facts, the thread resource,
  a credit and the interceptor info. It checks the **outermost** result of
  `srvStreamChainWP`. The run owes the thread resource and `srvErrOk` in either
  case. On nil it must also supply `srvSendTok γ xs ∗ □ finish γ xs`. On non-nil
  it must supply `statusCodeIs err c` with `c ≠ 0` or, under the amendment,
  return `srvSendTok γ []`.
* `ClientConn.NewStream.spec` retains package initialization, connection and
  option facts, and the continuation for the selected interceptor or streamer.
  It adds `grpcStreamerEndOk` for the same streamer. The caller supplies the usual
  resource accepted by `Ok`, context, outgoing metadata, frozen descriptor and
  options, registered message models and `isGrpcStreamsEndMd`. The client descriptor
  must have `ClientStreams = false` and `ServerStreams = true`. On success
  `cliStreamIs` and `cliRecvEndIs` share one wrapper, one set of names and one
  response content family (`InvGrpcStreamer.lean:261–338`).
* With `cliRecvTok γ L`, **`L ≠ []`** and the usual output ownership and caller
  resource, an exact `io.EOF` from this wrapper's `RecvMsg` gives `downClosed γ L`
  and `□ finish γ L`, the unchanged receive token, output ownership and caller
  resource. A successful message appends one model and delivers its content once.
  The remaining error arm has `srvNotEof` and no receive token. This is a statement
  about an ordered list of response models. The snapshot application must establish
  its own predicate on that list.

## Why the checks passed

### Dispatch, interceptors and statuses

`grpcStreamEndSvcAt` (`InvGrpcWire.lean:563–571`) fixes the constructor and the
exact `finish` on the registered table. Per-message conversions do not change it.
Every possible address must satisfy the registration. The server excludes a unary
registration of the same name and checks every matching stream registration.
The existing `grpcSrvNew` requires a stream flag on each descriptor, excluding
grpc-go's bypass of the stream interceptor for an unflagged descriptor. Missing
or malformed methods yield Unimplemented under the existing server options
(`server.go:1446–1458,1519–1525,1562–1573,1592–1614`). As in
[s2-interface](s2-interface.md), this assumes the configured endpoints and
opaque gRPC protocols.

An interceptor can skip a handler, add a final response or replace its error.
The nil requirement falls on that entire chain, even when it skips the handler.
An interceptor that leaves a goroutine sending cannot return the same sender
token until it gets it back. The separate server receiver may still run.
Its non-EOF failure attempts an error status. The first status writer wins
(`stream.go:1798–1806,1905–1914`). An OK winner still needs the outer result.

A non-nil error can reach the client as successful EOF. `server.go:1460–1467,1494,1513`
uses `status.FromError` and its context fallback. A direct or wrapped error can
supply a status with code zero (`status/status.go:96–126,151–161`).
Both controls with a response produced EOF. After a response the draft needs **both** restrictions.

* For a direct status, `statusCodeIs` checks the code of the read-only status
  (`Proof/google_golang_org/grpc/status/StatusRO.lean:175–204`). A code-zero
  status cannot witness the nonzero clause. The test's custom direct error also
  falls outside the modeled `*status.Error` type.
* For an outer type without `GRPCStatus`, `statusCodeIs` alone permits Unknown.
  `srvErrOk` limits the error to a leaf without an `As` or unwrap path, or a
  context wrapper terminating in a context error
  (`Proof/go_etcd_io/etcd/cache/v3/Base.lean:984,1539,2321`). That excludes
  the wrapped OK case. The non-nil context fallback yields a nonzero code.

Trailer metadata cannot overwrite the reserved `grpc-status`
(`internal/transport/http2_server.go:942–953,1110–1127`,
`internal/transport/http_util.go:93–110`). A conflicting details code yields
Internal (`internal/status/status.go:49–75`). The [description issue](grpc-details-bin-trailer.md)
does not turn an error status into OK.

### Empty queue on a non-nil return (amendment `7aa1c35a82d`)

**Survives.** The new disjunct requires the actual sender's share at `[]`.
It agrees with the invariant's half of `γ.down`. The client's `cliRecvTok γ L`
contains a lower bound on that same list, so `L` must be a prefix of `[]`.
This excludes even one earlier receive. A handler cannot instead use
`downLb_nil` (a lower bound), keep an old sender share after sending, or
return the share while a sender still holds it. A failed send after the first
response can only preserve or extend a nonempty list. After a failed *first*
send the empty case applies only if the token actually came back at `[]`.

A server's initial `RecvMsg` uses `srvRecvTok` for the request direction
(`InvGrpcStream.lean:642–664`). A non-EOF receive failure consumes that token.
The separate sender share can remain framed at `[]` through the entire call.
Thus a chain returning this failure can supply the empty share and `srvErrOk`
without deriving a nonzero code from the receive spec. If the interceptor had
already sent a response, that argument would fail. A receive failure never
resets the response list. Nil still requires the original boxed completion,
including at `[]`.

For an OK status, the amendment changes `streamEndParams.fin` to store
`downClosed γ xs` together with `□ (⌜xs ≠ []⌝ -∗ finish γ xs)`. The implication
holds vacuously for an empty error return that produces OK. A client using
`cliRecvEndIs` has `L ≠ []` and agreement of `xs` with `L`, so it can still
derive `□ finish γ L`. The ordinary first receive and repeated EOF at `[]`
never expose that certificate.

Three added controls exercised the boundary. A non-nil OK error before any
response gave EOF twice. A first request over the server's receive limit gave
ResourceExhausted and zero responses, both when the chain returned that error
and when it substituted a non-nil OK error. In the latter case `RecvMsg`
had already committed the status (`stream.go:1905–1914,1921–1939`). The custom
OK error tests exercise the transport outside `srvErrOk`. The empty-share
argument does not rely on such an error being constructible in a proof.

### Response order and interrupted streams

The server's successful `SendMsg` enqueues data before returning
(`stream.go:1841–1888`, `internal/transport/http2_server.go:1160–1188`).
The client can receive while a send is returning. The token accounts for the
enqueue, and the run must recover it before returning nil. The transport puts
trailers behind outstanding data, including a stream waiting for flow control.
It removes each data item only after its last bytes and then writes a following
trailer. Cleanup removes the stream and its pending items together
(`internal/transport/controlbuf.go:692–714,787–799,816–837,1011–1045`).

A failed server send may return its token at the old or extended list.
Neither choice lets the handler erase an error already committed by grpc-go.
Oversize or encoding failures attempt an error status before returning, and
a failed transport cannot deliver a later OK past missing data
(`stream.go:1822–1832,1842–1865`, `internal/transport/http2_server.go:1093–1095,1337–1379`).
For the model, `models/grpc/model_transport.go:1409–1481` serializes the
trailer and closes a stream on data-write failure. A receive failure such as
an oversize response loses the client token, preventing a new parse on the
same prefix ([grpc-dec-reuse](grpc-dec-reuse.md)).

On the client, the transport sets the winning status **before** queuing the
terminal result. Cancellation joins the receive queue behind existing data.
A connection loss, flow-control failure or missing trailers cannot supply
OK (`internal/transport/http2_client.go:966–984,1081–1092,1248,1291,1685–1690`,
`internal/transport/transport.go:298–350`). Even a queued EOF gets translated
to a status error for non-OK status (`stream.go:1289–1301`). Partial headers
and bodies yield errors (`internal/transport/transport.go:463–485`,
`rpc_util.go:785–807,1133–1143`). The model's corresponding successful path is
`models/grpc/model_transport.go:636–656` and `models/grpc/stream.go:925–936`.

### First response, retries and overlapping methods

The wrapper passes a server-streaming receive through (`stream.go:207–214`).
`withRetry` rechecks the attempt under the mutex and commits a successful
receive before returning. A committed call takes the direct path.
`shouldRetry` rejects a committed attempt even when a concurrent operation
entered before commit (`stream.go:800–818,897–918,930–973,1134–1136`,
model `stream.go:659–703,827–836`). A bare EOF from a failed replay before
a first response remains possible in the ordinary error arm
([newstream](newstream.md), grpc-go #9443). Receiving EOF at `[]` cannot
satisfy the new precondition. A successful request send alone cannot supply it.

The sender and receiver may operate concurrently. Client `Context` commits,
`CloseSend` closes the request direction, and a failed request write can even
look successful to this wrapper (`stream.go:163–202,920–928,1053–1069,1153–1179,1253–1255`).
None advances the response token. A local send error can instead terminate
the call. `Header` and `Trailer` have no rule in `cliStreamIs`; the new triple
does not confer one. An arbitrary outer client interceptor still needs its own
proof. In particular, creating a second stream gives a fresh token at `[]`.

### Agreement, persistence and repeated EOF

`srvSendTok` and `cliRecvTok` are halves of separate authorities. The call
invariant retains the complementary halves, so two receives cannot use the
two persistent receive rules in parallel, nor can two sends use the same
sender's share. A lower bound is insufficient for either operation
(`InvGrpcStream.lean:305–346`, `InvGrpcCallLib.lean:273–285`).

In the draft's ghost construction `call_alloc_with` fixes names before choosing
the predicates. `call_end_complete` closes at the current length. The successful
`streamEndParams.fin` pairs a box with `downClosed` at the very same list.
`call_take_complete` takes the deposit with the one-shot `callFinTok` and
uses agreement at `γ.downEnd` to identify its list with the client's. The
more general prefix rule for other calls grants no free completion evidence.
A run returning nil must supply **boxed** `finish`, even for a linear predicate. Repeated EOF can reuse the box without duplicating the token or
the message contents. EOF is sticky in `internal/transport/transport.go:239–252,463–467`.
The new facts depend on a particular run's resources. There is no new pure
equation about a pointer derivable from bare persistent cells across heaps.

## Evidence and limits

The 15 cases in `examples/axiomcx/newstream/snapshot_end_test.go` passed under
the race detector 50 times on grpc-go and 20 times on the Go model.

```sh
export GOTOOLCHAIN=go1.27.3 GOWORK=off
(cd examples && go test -race -count=50 -run '^TestSnapshotEnd' ./axiomcx/newstream)
models/grpc/gomodel.py examples test -race -tags grpcmodel -count=20 -run '^TestSnapshotEnd' ./axiomcx/newstream
```

Alongside the three empty-queue controls above, the tests cover an empty run,
an interceptor appending a message, an interceptor returning Aborted, direct
and wrapped OK errors after a response, a swallowed oversize send, an
oversize receive and repeated EOF. After a first response they overlap a
receive with cancellation, `Context`, `CloseSend`, an initial or a repeated send.
A separate server receiver can race the outer result to set the status.
These schedules do not exhaust possible interleavings.

The separate Snapshot stress run reported for `5b56dcc8a7c`
(`notes/axiom-review/grpc-snapshot-eof-gotest/` at that commit) had 10,000 trials,
7,127 cuts and 2,266 replays, with 5,191 exact EOF completions and 4,809
non-EOF endings. It saw zero short EOFs, also in 500 race-detector trials.
Those counts are prior evidence. Its replay counter observes etcd stream
creations and does not establish that grpc-go #9443 occurred.

I did not reproduce #9443 on real grpc-go, re-audit the message registries
or prove the etcd retry wrapper or the snapshot predicate. I found no Go
counterexample within the draft's premises. This review did not run Lean or
establish a mechanical refinement of either transport.
