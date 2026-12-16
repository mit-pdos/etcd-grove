# #94 batch S, helper "http": the net/http-boundary axioms and their neighbours (2026-12-16, zeldovich-proving-2)

Scope: the 68 rows of `/shared/tmp/ps2/pinS/http/rows.txt` (the `http.*` boundary axioms, `leasehttp`,
`transport.NewTimeoutTransport`, `probing`, `io.MultiReader`, `proto.MarshalIRR`, `bcrypt.GenerateFromPassword`).
Branch `p2-pinS-http/2026-12-16`, off `p2-pinS/2026-12-16` `9f31a1bdbbc`. Ledger entry (one spec change):
`/shared/tmp/ps2/pinS/http/ledger.md`. Go sources: go1.27.3 (`src/net/http`), x/crypto v0.57.0, probing
`a49e3df8f510`, the etcd fork at the pin of `etc/goose.py` (`9f31a1bdbbc`'s pin, `.lake/goose/etcd.proph`).

## Outcomes

| axiom (new name) | was | rows | outcome |
|---|---|---|---|
| `bcrypt.GenerateFromPassword.implOk` | `….wp_proof` (axiom; now a theorem) | `unpinned`, `.Error` | **pinned + witness** |
| `probing.NewProber.implOk` | `….wp_proof` | `unpinned`, `.Remove`, `.RemoveAll` | **pinned**, methods pinned (no witness) |
| `probing.NewHandler.implOk` | `….wp_proof` | `unpinned`, `.ServeHTTP` | **type pinned (spec change)**, method pinned (no witness) |
| `transport.NewTimeoutTransport.implOk` | `….wp_proof` | `unpinned`, `.RoundTrip` (cleared); `.Error .Is .Unwrap` (left) | **pinned**, `*Transport`'s `RoundTrip` pinned; errors: finding |
| `http.mux_handlerOk_ok` | same (binder only) | `.ServeHTTP` | **method pinned**: takes `[net.http.Assumptions]`, `ServeMux.ServeHTTP` trusted |
| the other 14 `http.*` axioms, `leasehttp.*` (3), `io.MultiReader`, `proto.MarshalIRR` | unchanged | 58 rows | **findings** (below) |

Rows expected to clear: 10 (`bcrypt` 2, `NewProber` 3, `NewHandler` 2, `NewTimeoutTransport` 2, `mux_handlerOk_ok` 1).
The three `transport.NewTimeoutTransport` error rows stay, renamed to `.implOk`.

### `bcrypt.GenerateFromPassword.implOk` (pinned + witness)

Goose `trusted` (`Code/golang_org/x/crypto/bcrypt.toml`): `GenerateFromPassword` (`opaque GenerateFromPassword.impl`,
`bcrypt.go:95`) and `InvalidCostError.Error` (`opaque InvalidCostError.Error.impl`, `bcrypt.go:52`: `fmt.Sprintf` of
the cost), so that the package's `Assumptions` pin both the function and the `Error` of the second error type the post
names. The axiom `implOk : implSpec GenerateFromPassword.impl` restates the spec (statement unchanged; the instance
binder `[bcrypt.Assumptions]` it already had). Witness `bcrypt.GenerateFromPassword.implOk_witness` (same file): the
model `λ pw cost. if len(pw) > 72 then (nil, errors.New(…)) else if cost > 31 then (nil, errors.New(…)) else (nil,
nil)`, with Perennial's translated `errors.New.impl` (no table lookup); hypotheses `[bcrypt.Assumptions]` only (for
`errors.Assumptions`' `*errorString` method set and `Error` body); the post's "exactly when" holds and its error
disjunct is the `*errorString` one (`errorString_errLeaf`). Error types of the real code (all return paths,
`bcrypt.go`): `ErrPasswordTooLong` (`:87`, `errors.New`, returned `:97`) and `InvalidCostError(cost)`
(`checkCost`, `:299-301`, returned through `newFromPassword` `:149` and `:101`); the other returns (`:156` `rand`
read, `:162` `bcrypt()`, its `:202`, `expensiveBlowfishSetup` `:220`, `:230`) cannot fail with the spec's arguments
(the spec's docstring, unchanged). NEW trusted entries: `GenerateFromPassword`, `InvalidCostError.Error`.

### `probing.NewProber.implOk` (pinned)

Goose `trusted` (`Code/github_com/xiang90/probing.toml`, new `TrustedCode/github_com/xiang90/probing.lean`):
`NewProber` (`prober.go:31-39`, one return, `p := &prober{…}; return p`), `prober.Remove` (`:110`), `prober.RemoveAll`
(`:123`). The post already pinned the returned `*prober` (pindyn); with `probing.Assumptions` (which the axiom now
takes) `methods (ptr prober) "Remove"`/`"RemoveAll"` are the two opaques. Statement unchanged. No witness: the post
(`probing.proberOk`) claims the opaque `Remove.impl`/`RemoveAll.impl` return. **Witness needs** the two methods
translated with their bodies and a prober lock invariant (`mu` guarding `targets`, each target's `stopC` open and
closed once), which the trusted `AddHTTP` (through `rafthttp.addPeerToProber.implOk`) would then have to preserve:
a spec change of `addPeerToProber` (not this batch). NEW trusted entries: `NewProber`, `prober.Remove`,
`prober.RemoveAll`.

### `probing.NewHandler.implOk` (type pinned, spec change)

Post: `(h : GoInterface), RET #h` becomes `(l : Loc), RET #(interface.mkOk (ptr httpHealth) #l)` (`server.go:9-11`,
`return &httpHealth{}`, its only return), so the `ServeHTTP` `http.handlerFor` claims is `(*httpHealth).ServeHTTP`,
goose `trusted` (`server.go:21`, `opaque httpHealth.ServeHTTP.impl`), as is `NewHandler` (`opaque NewHandler.impl`).
Ledger entry: `/shared/tmp/ps2/pinS/http/ledger.md`. Caller: `rafthttp/TransportHandler.lean` (unchanged text: `%hpr`
now binds the location). No witness: **needs a shared model of `respWriter`, `reqAt`, `reqBody`, `handlerDone`**
(option (a)). NEW trusted entries: `NewHandler`, `httpHealth.ServeHTTP`.

### `transport.NewTimeoutTransport.implOk` (pinned; errors left)

Goose `trusted`: `NewTimeoutTransport` (`client/pkg/transport/timeout_transport.go:27`, new
`TrustedCode/go_etcd_io/etcd/client/pkg/v3/transport.lean`) and net/http's `Transport.RoundTrip` (`roundtrip.go:29`:
panics on nil, else `t.roundTrip(req)`, `transport.go:611`; `opaque Transport.RoundTrip.impl`). The returned round
tripper was already `interface.mkOk (ptr Transport) #tr` (static return type `*http.Transport`, `:27`, `:50`; nil only
with the error, `:30`); the axiom now takes `[net.http.Assumptions]`, which pin its `RoundTrip`. Statement unchanged.
Left: `.Error .Is .Unwrap` of `RoundTrip`'s errors (`errStrOk`/`netErr` in `http.roundTripperOk`): `Transport.roundTrip`
returns errors of many types, not a finite translated set (`transport.go:611-…`: `errors.New` values, `badStringError`,
`*net.OpError`/`*os.SyscallError`/`syscall.Errno` from the dial and the connection, `tls` errors, `http2` errors,
`transportReadFromServerError`, `*httpError`, context errors, the request body's `Close` error, …). No witness: **needs
a shared model of `reqOwn`, `reqStream`, `reqSendOk`, `respAt`, `respReader`, `respCloser`, `errStrOk`/`netErr` over
net/http's errors**. NEW trusted entries: `NewTimeoutTransport`, `Transport.RoundTrip`.

### `http.mux_handlerOk_ok` (method pinned)

The hit is `handlerOk H a Rs (interface.mkOk (ptr ServeMux) #m)`'s `ServeHTTP` (static type `*ServeMux`). Goose
`trusted` `ServeMux.ServeHTTP` (`server.go:2909`, `opaque ServeMux.ServeHTTP.impl`); the axiom takes
`[net.http.Assumptions]` (binder-only change, E 7746784931). Callers: `TransportHandler.lean`,
`NewPeerHandlerDistLinked.lean` (instance found through rafthttp's/etcdhttp's `Assumptions`). No witness: needs a
shared model of `muxOwn`, `handlerFor`, `respWriter`, `reqAt` (option (a)). NEW trusted entry: `ServeMux.ServeHTTP`.

## Does the `Net/` part's net/http help? Not for these axioms (checked 2026-12-16)

E's option (a) said these retire "over the models/ Net part, #24 phase 7". What is there now does not give pins or
witnesses for the main tree's axioms:

1. **It cannot be imported by the main tree.** `Net/Code/net/http.lean` declares namespace `Perennial.net.http`, the same
   as the main tree's names-only `Code/net/http.lean` (both define `net.http.Assumptions`, `net.http.Transport`, …). No
   main-tree module imports a `Net.*.net.http` module, and none can alongside `Code.net.http`.
2. **It does not model the client side.** `models/net/http` leaves the `Transport`, TLS, HTTP/2 and chunked bodies not
   modelled (stuck: `Net/Code/net/http.toml`, `models/README.md`). `ClientGet`, `leasehttp.ClientDo`/`RenewHTTP`,
   `transport.NewTimeoutTransport`'s `RoundTrip`, `RespClose*`, `respRead`, `ReadAll_resp`, `ReadFull_resp` are all
   client-side (a response body from `RoundTrip`).
3. **Its server side is a model, not the real package.** The main tree's server-side axioms (`bodyRead`,
   `bodyStreamRead`, `ReqBodyClose`, `respWrite*`, `RespHeader`, `Flush`) are about real net/http over the main
   tree's opaque predicates (`respWriter`, `respHdrs`, `bodyReader`, `bodyStreamRaw`, `respReader` are `opaque` in
   `Proof/net/http/Boundary.lean`). Retiring them needs readings of those predicates over net/http's structures
   (`*response`, `*body`, `*bodyEOFSignal`, …) and proofs of the methods: the #24 phase-7 work, not started.

What the Net part did establish (pindyn-net, for its own `net.http.Serve.wp_proof`): over a non-TLS listener the
handler's `w` is `*response` and its body `*body`/`noBody`/`*expectContinueReader` (go1.27.3 `server.go:1105`,
`2129-2157`, `3427`, `transfer.go:574-589`). The same facts would pin the main tree's server-side consumer axioms
(pattern (b)): `Serve_implOk`'s handler argument (`handlerOk`/`handlerFor`) fixing `wi.ty = ptr response` and the
body's type, each consumer axiom's precondition taking it, `response.{Write,WriteHeader,Header,Flush}` and the three
body types' `Read`/`Close` goose `trusted`. That clears `.Write .WriteHeader .Header .Flush` (4 rows) and the server
bodies' `.Read`/`.Close` (3 rows), but changes `handlerOk`/`handlerFor`'s binder, which 36 files use (21 name `wi`):
recorded as the next step, not done here. Their error rows stay either way (below).

## Findings: rows left, and why

1. **Errors from net/http's I/O: not a finite set of translated types.** `.Error .Is .Unwrap` of `http.ClientGet_implOk`,
   `ReadAll_any_ok`, `ReadAll_resp_ok`, `ReadFull_resp_ok`, `ReqBodyClose_ok`, `RespCloseAny_ok`, `bodyStreamRead_ok`,
   `respRead_ok`, `respWrite_ok`, `bodyRead_ok .As .Unwrap`, `MaxBytesReader_implOk .As .Unwrap`,
   `leasehttp.ClientDo.implOk`, `leasehttp.RenewHTTP.wp_proof`, `leasehttp.transportErr_notLeaseNotFound`,
   `transport.NewTimeoutTransport.implOk`. Their errors come from the connection and the transport: `bodyRead_spec`'s
   docstring lists the server body readers' (`io.EOF`, `io.ErrUnexpectedEOF`, `ErrBodyReadAfterClose`, other
   `*errors.errorString`s, `badStringError`, `textproto.ProtocolError`, `*fmt.wrapError`, `*net.OpError` over
   `*os.SyscallError`/`syscall.Errno`/`os.ErrDeadlineExceeded`, TLS's, HTTP/2's `StreamError`); `Client.Do` wraps
   `RoundTrip`'s in a `*url.Error` (`client.go:603`, `uerr`), whose `Error`/`Unwrap` reach the inner one; `respWrite`'s
   come from the `bufio.Writer` over the connection (`checkConnErrorWriter`, the conn's `Write`) besides `ErrHijacked`,
   `ErrBodyNotAllowed`, `ErrContentLength`. Under the type-fact gate a finite disjunction of translated, pinned types
   is needed; this set is neither (TLS, HTTP/2, `os`/`syscall` are not translated in the main tree), and the
   `.Is`/`.Unwrap` rows also go through `errorWalkTree`'s existential `S` (pindyn-err finding 2). **Witness needs a
   shared model of `errStrOk`/`netErr`/`readErrOf`/`transportErr`/`mbErrTree` over net/http's errors** (option (a)).
2. **Methods on inputs under opaque predicates** (`bodyRead .Read`, `bodyStreamRead .Read`, `ReqBodyClose .Close`,
   `respRead .Read`, `RespClose .Close`, `RespCloseAny .Close`, `respWrite .Write`, `respWriteHeader .WriteHeader`,
   `RespHeader .Header`, `Flush .Flush`): class C, option (a), as pindyn recorded; the server-side ones have the
   pattern-(b) route above; the client-side ones (`resp.Body` from `RoundTrip`: `*bodyEOFSignal`, `*gzipReader`,
   `NoBody`, HTTP/2's `transportResponseBody`, `transport.go`) wait for a model of the transport.
3. **`io.MultiReader.wp_proof .Error .Is .Unwrap`**: the read errors are `rc`'s, passed through (`multi.go:26-…`: a
   sub-reader's error other than `io.EOF` is returned as is; `*bytes.Buffer.Read` returns only `io.EOF`), and `rc`'s
   contract is `backend.readerStreams rc Φ`, an **opaque** predicate whose errors are what its producers' axioms say
   (`io.Pipe`'s `ErrClosedPipe` or a `CloseWithError` value, `snap.NewMessage`'s `ErrShortRead`/`ErrExpectEOF`). No
   type set is visible at `MultiReader`, and proving it (`MultiReader`/`multiReader.Read` are translated) needs a
   reading of `readerStreams` as a `Read` contract. **Witness/proof needs a shared model of `readerStreams`.**
4. **`proto.MarshalIRR.wp_proof .Error .Is .Unwrap`: the axiom is about the translated protobuf model, not protobuf-go.**
   `proto.Marshal` is translated (the module model, `models/protobuf-go`, `Code/google_golang_org/protobuf/proto.toml`),
   so the axiom's `@! proto.Marshal` is the model's `modelMarshal` over the generated `PbModelAppend`
   (`models/protobuf-go/proto/model.go`), whose invalid-UTF-8 error is `&pbcodec.Error{Msg: "string field contains
   invalid UTF-8"}` (`models/protobuf/pbgen_core.py:1029`, `ERR_UTF8`; `(*Error).Error` = `"proto: " + Msg`,
   `models/pbcodec/pbcodec.go:59-61`), not protobuf-go's `errInvalidUTF8{}`/`*prefixError` that the spec's docstring
   cites. Not false: `proto.marshalErrIs`'s second disjunct (`∃ t l, mkOk (ptr t) #l ∧ t ≠ errorString`) and
   `marshalErrMsg` (`"proto:"` prefix) cover the model's error; the model claims only the error's class
   (`models/README.md`, the protobuf row). The rows go through `applyErrIs`'s tree (`∃ S`, pindyn-err finding 2): a
   type pin (`err = mkOk (ptr pbcodec.Error.ty) #l`, true of the model) would not clear them; a **proof of
   `MarshalIRR` over the model** (the generated `InternalRaftRequest.PbModelAppend`) would retire the axiom. The spec
   docstring's description of which error is returned is worth correcting when that is done.
5. `leasehttp.transportErr_notLeaseNotFound` (`.Is .Unwrap`): a law over the opaque `http.transportErr` (finding 1).

No FALSE axiom found in this batch.
