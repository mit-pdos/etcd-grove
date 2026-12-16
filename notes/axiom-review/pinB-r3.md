# #94 batch B, helper "r3": a client response's body, typed (2026-12-16, zeldovich-proving-2)

Scope: route R3 of `/shared/tmp/ps2/pinA/http/SCOPE.md`: the client-side `net/http` rows on methods of a response
body, `dyn http.respRead_ok .Read`, `http.RespClose_ok .Close`, `http.RespCloseAny_ok .Close`. The same pattern as the
server side (`pinS-http2.md`). Branch `p2-pinB-r3/2026-12-16`, off `p2-pinB/2026-12-16` `ad0caa639fa`. Ledger entry:
`/shared/tmp/ps2/pinB/r3/ledger.md`. Go: go1.27.3 (`src/net/http`); etcd fork (`client/pkg/transport`, the pin of
`etc/goose.py`).

## Where a client response body comes from (all return paths)

Every `respReader`/`respCloser` is produced by an axiom (they were opaque): `RoundTrip` of a `roundTripperOk` round
tripper (`Boundary.lean`), `ClientGet_implOk`, `leasehttp.ClientDo.implOk`, or a consumer's post of the same value as its
pre. The only producer of `roundTripperOk` is `transport.NewTimeoutTransport.implOk` (`rafthttp.NewRoundTripper` and
`newStreamRoundTripper` are proved over it, `etcdserver/Link.lean:4538,4766`); `ClientGet`/`ClientDo` take
`roundTripperOk H rt` of an `rt : *http.Transport` as a premise, so the body they return is that round tripper's.

**The transport is HTTP/1 only, over TLS too.** etcd's `NewTransport` (`client/pkg/transport/transport.go:27-79`) builds
`&http.Transport{Proxy, DialContext, TLSHandshakeTimeout, TLSClientConfig: cfg}` with `cfg` non-nil (`ClientConfig`,
`listener.go:562-574`: `&tls.Config{ServerName: ...}` for an empty `TLSInfo`, no `NextProtos`), and
`NewTimeoutTransport` (`timeout_transport.go:27-50`) only sets `MaxIdleConnsPerHost` and `Dial`. `Protocols`,
`TLSNextProto` are nil and `ForceAttemptHTTP2` false, so:
- `protocols()` (go1.27.3 `transport.go:476-500`) is `{HTTP1}`: the custom-TLS-config/dialer case adds no HTTP/2;
- `onceSetNextProtoDefaults` (`:439-474`) returns at `:466-468` without `configureHTTP2` (`h2Transport` stays nil, no
  `"https"` alternate protocol, no `TLSNextProto["h2"]`);
- `roundTrip` (`:611-773`) returns a response only from the alternate round tripper (`:643-646`) or `pconn.alt`
  (`:722-723`) or `pconn.roundTrip` (`:725`). `dialConn` (`:1836-2117`) sets `pconn.alt` only for HTTP/3 (`:1841`,
  needs `Protocols`), `h2Config` (`:1878`, set only by `RegisterProtocol("http/2", ...)`, `:915-923`), `h2Transport`
  (`:2061`), `isClientConn` (`:2081`, the `ClientConn` API), unencrypted HTTP/2 (`:2095`, needs `Protocols`) or a
  `TLSNextProto` entry (`:2108-2116`): none. So `pconn.roundTrip`, HTTP/1;
- the alternate round trippers are etcd's `unix`/`unixs` `unixTransport` (`transport.go:73-76`), whose `RoundTrip`
  (`:81-86`) is another `*http.Transport`'s (`tu`, `:62-72`: the same configuration) with its response as is.
- The HTTP/2 bodies (`net/http/internal/http2`'s `transportResponseBody`, its `gzipReader`) are therefore unreachable,
  and so is `http.NoBody` from HTTP/2. (Proxies: `ProxyFromEnvironment` keeps HTTP/1 framing; that no proxy answers is
  `noProxyEnv`/`netAddrLit`'s, `Boundary.lean`.)

**The HTTP/1 body.** `persistConn.roundTrip` (`:2994-`) returns `re.res` (`:3084`), sent by `readLoop` only at `:2563`
and `:2608`:
- `:2547-2575` (`!hasBody || bodyWritable`): `ReadResponse`'s body, from `readTransfer` (`transfer.go:571-589`): `NoBody`
  (type `noBody`) or `&body{...}`; or, from `readResponse` (`transport.go:2732-2733`), `newReadWriteCloserBody` on a
  `101` whose header has `Upgrade` and `Connection: Upgrade` (`response.go:360-375`);
- `:2578-2598`: `&bodyEOFSignal{body: resp.Body, ...}`; `:2599-2600`: `&gzipReader{body: body}` when the transport added
  `Accept-Encoding: gzip` and the response is `Content-Encoding: gzip`.

`readWriteCloserBody` is excluded: no response at a registered address is a `101` with `Upgrade`. Its server is
`Serve_spec`'s HTTP/1 Go server running handlers of `handlerOk`; a handler's status is at least 200 (`respWriteHeader_spec`,
`Error_spec`, the implicit 200 of `respWrite_spec`), the server's own are `srvStatuses` (`400, 417, 431, 501, 505`) and
the mux's `404`/`307`, and Go's server sends no `101` itself (`server.go:1225-1227` only lets a handler's
`WriteHeader(101)` through); `Upgrade` is in `respNoKeys` besides. (`gzipReader` is unreachable the same way, as no
handler sets `Content-Encoding`, but it is kept in the set: a superset is sound.) `*body` is kept too (reached only
for a `HEAD` or a zero `Content-Length`, where `readTransfer` gives `NoBody`; harmless).

**The client.** `Client.Get` is `NewRequest` and `c.Do` (`client.go:486-492`, `:603-605`); `Client.do` (`:609-767`) returns the
response of `send` as is (`:660`, `:717`, `:757`: with `CheckRedirect` answering `ErrUseLastResponse`, `redirLastOk`).
`send` (`:218-310`) returns `rt.RoundTrip`'s response, its body replaced by `io.NopCloser(strings.NewReader(""))` only
when nil (`:285-300`: never, the round tripper's body is of `cliBodyTy`) and wrapped in `&cancelTimerBody{...}` when the
client has a `Timeout` (`:301-307`; `ClientGet_spec`'s `tmo`; `ClientDo`'s is `0`).

So the set: `noBody`, `*body`, `*bodyEOFSignal`, `*gzipReader`, `*cancelTimerBody` (`cliBodyTyOk`, `Boundary.lean`).

## Outcomes

| axiom (new) | was | row | outcome |
|---|---|---|---|
| `http.respRead_typedOk` | `http.respRead_ok` (now a theorem) | `.Read` | **type premise + method pinned** |
| `http.RespClose_typedOk` | `http.RespClose_ok` (now a theorem) | `.Close` | same |
| `http.RespCloseAny_typedOk` | `http.RespCloseAny_ok` (now a theorem) | `.Close` | same |

Each `X_typedSpec` (`Axioms.lean`) is `X_spec` with `cliBodyTyOk ri.ty →`; the axiom takes `[net.http.Assumptions]`,
whose `TypeAssumptions` `MethodUnfold` fields pin `Read`/`Close` of each type of the set. `respRead_typedOk`'s error rows
(`.Error .Is .Unwrap`) and `RespCloseAny_typedOk`'s stay (no finite set of error types: `pinS-http.md` finding 1).

**How the premise is discharged (no caller changes).** `respReader` became a definition: the old opaque predicate
(`respReaderOpq`) and `⌜cliBodyTy rd⌝`; `respCloser rd` is `□ respCloserRaw rd ∗ ⌜cliBodyTy rd⌝`. The old names
`respRead_ok`, `RespClose_ok`, `RespCloseAny_ok` (statements unchanged) are theorems (`Axioms.lean`, `typedDerived`),
the premise from the pre's predicate (`respReader_ty`, `respCloser_ty`); they now take `[net.http.Assumptions]`, which
their only user, `etcdserver/Link.lean`, has. The type is claimed by the predicates' producers, all axioms:
`NewTimeoutTransport.implOk` (through `roundTripperOk`'s `RoundTrip`: true by the walk above), `ClientGet_implOk` and
`ClientDo.implOk` (from their premise's round tripper, plus `*cancelTimerBody`), and the consumers' posts (same `rd`).

## NEW trusted entries (goose `trusted`, `Code/net/http.toml`; opaque bodies in `TrustedCode/net/http.lean`)

| entry | Go (go1.27.3 `src/net/http`) |
|---|---|
| `bodyEOFSignal.Read` | `transport.go:3250` |
| `bodyEOFSignal.Close` | `transport.go:3273` |
| `gzipReader.Read` | `transport.go:3401` |
| `gzipReader.Close` | `transport.go:3411` |
| `cancelTimerBody.Read` | `client.go:997` |
| `cancelTimerBody.Close` | `client.go:1011` |

Already pinned (batch S http2): `body.Read`, `body.Close`, `noBody.Read` (trusted), `noBody.Close` (translated).
Axioms renamed: `respRead_ok`, `RespClose_ok`, `RespCloseAny_ok` → `*_typedOk` (the old names are theorems): tcb baselines
and collections to regenerate in the full run.

## Witnesses / findings

No witness (option (a)): the claims are about the opaque `respReaderOpq`, `respCloserRaw` and the opaque method bodies
(**witness needs a shared model of `respReaderOpq`, `respCloserRaw`, `readErrOfRaw`**, the net/http client reference
model, #24 phase 7). **No FALSE axiom found.** Remarks:
- The set is a superset of what is reachable (`*body`, `*gzipReader` unreachable at a registered address); a smaller set
  would be sound too but rests on more of the protocol.
- `respRead_spec`'s docstring speaks of HTTP/2 (`TestReadAllEOFWhole`'s matrix); with etcd's transport HTTP/2 is
  unreachable (above), so nothing there is claimed of HTTP/2 bodies.

## Measured (2026-12-16)

Targeted VM build of `Proof.net.http.Axioms` and the 31 modules naming `respReader`, `respCloser`, `roundTripperOk`,
`respRead_ok`, `RespClose_ok`, `RespCloseAny_ok`, `ClientGet_ok`, `leasehttp.doResp` (with `etcdserver/Link.lean`):
green, with no edit outside `Boundary.lean`/`Axioms.lean`. `etc/PinCheck.lean --axioms` on `Proof.net.http.Axioms`,
`NewTimeoutTransport`, `leasehttp.ClientDo`: `respRead_typedOk` has its five `Read` deps pinned (`noBody`, `*body` and
`*bodyEOFSignal`, `*gzipReader`, `*cancelTimerBody` `.Read`), and `RespClose_typedOk`, `RespCloseAny_typedOk` their
five `Close` deps (`noBody.Close` translated). What is left: `respRead_typedOk`, `RespCloseAny_typedOk` `.Error .Is
.Unwrap`. The producers (`ClientGet_implOk`, `NewTimeoutTransport.implOk`, `ClientDo.implOk`) have the same rows as
before. Rows expected to clear: 3 (`respRead_ok .Read`, `RespClose_ok .Close`, `RespCloseAny_ok .Close`). The six
error rows move to the `_typedOk` names.
