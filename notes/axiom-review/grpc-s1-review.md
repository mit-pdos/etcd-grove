# r7 review: transportMDRaw / peerHeld / headKeysLower (grpc-s1 @ d18360c9f9)

(Copied 2026-12-02 from the reviewer's scratch `/shared/tmp/zeldovich-proving-3/grpc/r7/`, where its Go tests and outputs stay; "this directory" below is that one. The caveats are now in the docstrings of `metadata.transportMDRaw`, `peer.peerHeld` (`Proof/context/LibKeys.lean`) and `headKeysLower` (`Proof/google_golang_org/grpc/InvGrpcWire.lean`).)

Reviewer r7 (axiom skill, read-only; no Lean run on this host). Scratch: this directory
(`mod/hdr/hdr_test.go`, `mod/tap/tap_test.go`, outputs `hdr-real.txt`, `tap-real.txt`; grpc-go
v1.84.0 + x/net v0.57.0 from the module proxy, local go1.26.0, not the pinned go1.27.3. The
behaviours tested are grpc-go's and x/net's, not the standard library's).

## Verdict: SOUND WITH CAVEATS

I found no counterexample. Every context the producers hand out (the model's `Serve` via
`srvRawStreamIs`/`grpcRunCtx`, which carries `libCtxOk`/`libCtxOkC`) meets the new definitions in the model.
Real grpc-go v1.84.0's `Serve` path meets them too, under the same configuration restrictions the model
enforces (no server credentials, no InTapHandle, no ServeHTTP). The narrowed consumer axioms claim less
than before. The caveats below are about documentation and scope. None needs an axiom change.

## What was checked

### (1) `metadata.transportMDRaw` (frozen non-nil MD, lower-case ASCII keys, >=1 value per key)

- **Model** (`models/grpc/model_transport.go` `operateHeaders` 963-1080): `mdata` is a local `make`.
  It is only ever filled by `append(mdata[hf.Name], ...)`, so every list is non-empty. `":authority" = host`
  is only done when `host` is present, so it is non-empty too, and then `delete(mdata,"host")` runs. The map
  is passed once, to `NewIncomingContext`, and nothing writes it after that. Its readers in the model's
  `metadata` package (`FromIncomingContext`, `ValueFromIncomingContext`, `metadata.go:269,288`) copy.
  The stats `InHeader` gets a `FromIncomingContext` copy (`server.go:1315`).
  The map is never nil (`make`), and `NewIncomingContext` is only called when `len(mdata) > 0`.
- **Keys**: the model's server does not validate names (`readHeaderBlock` takes any bytes). So the
  keys are lower case only because of the wire protocol: `grpcCliP`'s new `headKeysLower`, proved of
  `createHeaderFields`. Per-RPC credential keys go through `ToLower`+`ValidatePair` (`[0-9a-z-_.]`).
  Outgoing-MD keys come from `rawOk` via `outKeysLower`; `AppendToOutgoingContext` takes `lowerKey k`.
  A raw dialer cannot write to a gRPC address, because `grpcAddrAt` is the opaque `grpcCliPI`, which has
  no law. So the claim rests on (a) the opaque protocol and (b) `Serve` still being an axiom, as stated.
- **Real grpc-go**: the x/net framer (`ReadMetaHeaders` set) rejects every bad name with
  RST_STREAM PROTOCOL_ERROR, and the handler is never reached. Tested (`mod/hdr`) on:
  `X-Upper`, `x-é`, `x-\x80`, the empty name, a name with a space, and an unknown pseudo-header `:foo`.
  Well-formed heads reach the handler with keys `:authority`, `content-type`, `x-…`, each with 1 value.
  A header with an empty value gives a list of length 1 (`[""]`), not an empty list.

### (2) `peer.peerHeld` / `peerCtxOk` / `libCtxOkC`'s peer part

- **Model**: `newServerTransport` (`model_transport.go:839`) builds
  `&peer.Peer{Addr: conn.RemoteAddr(), LocalAddr: conn.LocalAddr()}`. `handleRawConn` writes
  `AuthInfo = authInfo` once (`server.go:977`), and it is nil because `srvOptsIs` fixes `creds' = nil`.
  `serveStreams` then calls `peer.NewContext` (`server.go:991`). After that point nothing writes the peer:
  `TagConn` only reads `Addr`/`LocalAddr`, and only otelgrpc's handler has `grpcStatsHandlerOk`.
- **Addresses**: the listener must be the net extension's `*TCPListener` (`netListenerOpen[On]`).
  `models/net/model.go` `Listen` is stuck except for `"tcp"`/`"tcp4"` (D23), so there are no unix
  listeners. `fd.accept` (`:134-140`) builds `modelFD(id, net, anyTCPAddr(), anyTCPAddr())`, two fresh
  non-nil `*TCPAddr`s (D18), and Go's `conn.RemoteAddr`/`LocalAddr` return them.
  On Linux, real `accept4` cannot return an empty peer address: a failing `getname` turns into
  ECONNABORTED, which Go's accept loop retries. The nil `RemoteAddr` case is BSD/macOS, outside the extension's configuration.
  Real grpc-go: `peer.Addr=*net.TCPAddr`, `LocalAddr *net.TCPAddr`, `AuthInfo=<nil>` (`hdr-real.txt`).
  Real grpc-go's `Peer()` (`http2_server.go:1489`) returns a fresh copy per connection, which is never written.
- **TLS AuthInfo**: excluded. `grpcSrvNew`'s `srvOptsIs` requires `so.creds' = nil`, so the model's
  `handleRawConn` never does a handshake. A TLS etcd (`grpc.Creds(...)` in `v3rpc.Server`) is outside every
  theorem, as it already was.
- **Program-made `*Peer`**: `peerKey{}` is unexported, so only `peer.NewContext` can store one.
  To get `peerCtxOk` of such a context, a program must itself prove `peerHeld`: a frozen `*Peer` whose
  addresses are `*net.TCPAddr` interfaces (possibly typed-nil) and whose AuthInfo is nil or insecure's.
  The definition admits that, and it is harmless. The consumers only call `Addr.String()`, and for a nil
  `*TCPAddr` that returns `"<nil>"` (tested, `TestNilTCPAddrString`; the model's `TCPAddr.String`
  returns any string). A `&peer.Peer{}` (nil `Addr`), a typed-nil `*Peer`, or a peer the program could
  still write cannot be given `peerHeld`.
- The first disjunct (not a `*Peer`, nil included) means `FromContext` returns `ok=false`. That matches both
  consumers' code paths (`interceptor.go:103-106`, `store.go:1032-1040`).

### (3) Narrowing (no TLSInfo)

- Only two consumer axioms take `peerCtxOk`: `v3rpc.logUnaryRequestStats` and
  `auth.authStore.AuthInfoFromTLS` (grep over `Spec/`, `Proof/`). Both get a stronger premise and an
  unchanged post, so each claims strictly less than before.
- `AuthInfoFromTLS`'s post (`authInfoRO a`) does not claim `a = nil`, so the dead TLS branch costs
  nothing. Its real code, the fork's checked `, ok` assertion, returns nil for insecure's `info`.
- Callers get `peerCtxOk` from `libCtxOk` (the `Serve` axiom) or from the `peerHeld_nil` laws
  (`libCtxOk_of_nil`, `_background`, `_todo`, `_of_valueWand`, `libCtxOkC_from`). Whether every caller
  still proves is Lean's to say; I could not build here.
- No client-side context is given `peerCtxOk`. The client's peer stays `grpcWrotePeer`, so the client's
  credentials' AuthInfo is not affected.

### Cross-world check (skill step 3)

Neither definition concludes a pure fact about an opaque function of a pointer. Both are heap shapes
(`↦□`, `ownMap … discard`), whose content is fixed by agreement of the persistent points-to facts. So the
cross-world issue does not apply. `transportPeer`/`peerRes`, the pure opaques they replace, are gone
from the baseline.

## Caveats (documentation and scope; no axiom change needed)

1. **grpc-go's InTapHandle aliases the context's MD and can replace the peer.** In
   `http2_server.go:575` the tap handle gets `tap.Info{Header: mdata}`, the very map put in the context
   at `:544`, and its returned context becomes the stream's.
   `TestTapAliasesIncomingMD` (`tap-real.txt`) sets `info.Header["x-empty"] = nil` and
   `info.Header["X-Upper"] = …`, and returns `peer.NewContext(ctx, &peer.Peer{})`. The handler then sees
   `x-empty` with an EMPTY list, where etcd's `AuthInfoFromCtx` does `ts[0]`, and a peer with a nil `Addr`.
   So all three facts are false for real grpc-go with a tap handle.
   This is excluded only because the model's `InTapHandle` is `stuck()` (`server.go:535-539`).
   The docstrings of `transportMDRaw` and `peerHeld` say "as grpc-go v1.84.0's … nothing writing the map
   after". They should add "with no InTapHandle (stuck in the model)", so that a future model of tap
   handles does not silently break them. The same applies to binary logging, also stuck.
2. **ServeHTTP**: grpc-go's handler transport makes `Addr: strAddr(r.RemoteAddr)` (not `*TCPAddr`) and,
   over TLS, a `TLSInfo` AuthInfo (`handler_server.go:83-90`). So `peerHeld` is false there.
   The model's `ServeHTTP` is `stuck()`, so this is fine, but the `transportMDRaw` docstring cites
   `handler_server.go` as also conforming, and the `srvRawStreamIs` doc says "through `Serve` and
   `ServeHTTP` alike". The `peerHeld` docstring should state that ServeHTTP is out of scope.
3. **Lower-case keys rest on `grpcCliP`, not on the server.** The model's server accepts any name bytes.
   If a later change lets a non-grpc writer satisfy `grpcCliPI`, or proves `Serve` from a protocol
   without `headKeysLower`, the fact needs a server-side check: a model edit mirroring x/net's
   `validWireHeaderFieldName` (the ledger entry already notes this option).
4. **`peerHeld` admits typed-nil `*TCPAddr` addresses and insecure's `info`, which no producer makes.**
   This is harmless for today's consumers. A future consumer that needs `Addr` non-nil as a pointer, or a
   real IP, must strengthen the definition, not assume it.
5. **D18 dependence.** Non-nil addresses are the net extension's D18 claim (Linux). I did not re-test
   it beyond the loopback run above.
6. Out of scope, but seen in the diff: two INTERIM axioms
   `grpc.internal.binarylog.{initFuncsOk,opaqueInitsOk}` came in with the grpc-model merge, and were not reviewed here.
