# #94 N2: net/http's trusted functions over `opaque` bodies (2026-12-15, zeldovich-proving-2)

Coordinator-E's option (a) ruling on #94: pin now, `_witness` only where the post is concrete, and for
every axiom left without one record "witness needs a shared model of <predicates>".

**What changed.** The 12 names-only `net/http` functions and methods etcd's axioms speak of are goose
`trusted` (`Code/net/http.toml`). `net.http.Assumptions` now pins each table entry to an `opaque X.impl`
(`TrustedCode/net/http.lean`): `FuncUnfold` for the functions, `MethodUnfold (ptr T)` for the methods.
Each axiom is restated as `X_implOk : X_implSpec X.impl`. `X_implSpec impl` is the old `X_spec` with the
body `impl` where the entry was. The old names (`X_ok`, `ReqContext_isContext_interim`,
`leasehttp.ClientDo.wp_proof`) are now theorems that take the `Assumptions`. No statement a caller
uses changed: no spec change, no ledger entry.

| axiom (new) | was | Go (go1.27.3, `src/net/http`) | witness |
|---|---|---|---|
| `Serve_implOk` | `Serve_ok` | `server.go:3036`: `(&Server{Handler: handler}).Serve(l)` | needs a shared model of `httpListenerAt`, `handlerOk` (net extension's listener and the server loop) |
| `MaxBytesReader_implOk` | `MaxBytesReader_ok` | `request.go:1209`: `&maxBytesReader{w, r, n}` (n clamped at 0) | needs a shared model of `readerOkUntil`/`io.readerOkOut` and `respHdrs` (the response writer's headers) |
| `Error_implOk` | `Error_ok` | `server.go:2373`: header edits, `w.WriteHeader(code)`, `fmt.Fprintln(w, error)` | needs a shared model of `respWriter`, `hdrsReady` |
| `NewRequest_implOk` | `NewRequest_ok` | `request.go:872`: `NewRequestWithContext(context.Background(), ...)` | needs a shared model of `reqOwn`, `reqStream`, `reqCtxBg` |
| `NewServeMux_implOk` | `NewServeMux_ok` | `server.go:2655`: `&ServeMux{}` | needs a shared model of `muxOwn` |
| `Handle_implOk` | `Handle_ok` | `server.go:2934`: `mux.register(pattern, handler)` | needs a shared model of `muxOwn` |
| `HandleFunc_implOk` | `HandleFunc_ok` | `server.go:2947`: `mux.register(pattern, HandlerFunc(handler))` | needs a shared model of `muxOwn` |
| `ReqContext_implOk` | `ReqContext_isContext_interim` | `request.go:357`: `r.ctx`, or `context.Background()` | needs a shared model of `reqAt`, `srvReqCtxOk` |
| `WithContext_implOk` | `WithContext_ok` | `request.go:373`: shallow copy with `ctx` | needs a shared model of `reqOwn`, `reqStream`, `reqCtx` |
| `ClientGet_implOk` | `ClientGet_ok` | `client.go:486`: `NewRequest("GET", url, nil)`, then `c.Do(req)` | needs a shared model of `clientAt`, `roundTripperOk`, `respAt`, `respReader`, the protocol `H.proto` |
| `leasehttp.ClientDo.implOk` | `leasehttp.ClientDo.wp_proof` | `client.go:603`: `c.do(req)` | needs a shared model of `clientAt`, `roundTripperOk`, `leasehttp.doReq`/`doResp` |
| `CloseIdleConnections_implOk` | `CloseIdleConnections_ok` | `transport.go:949`: closes idle connections under `t.idleMu`, returns | none: see below |

That shared model is the net/http reference implementation, #24's follow-up (noted there, not started).

**Finding for E: `CloseIdleConnections` has no witness either, for a different reason.** Its post is
`∃ tr : Loc, ⌜ti.v = #tr⌝ ∗ {{True}} impl #tr #() {{True}}`. The first conjunct is Go's typing (a
`*http.Transport` interface value holds a pointer), not something the body does, so no model body proves it.
The obvious repair is to drop the conjunct and state the triple of `impl ti.v` directly. That does not
work either: `ti.v` is a raw `val`, which may be a `PanicV`. Application of a panic value is not a beta step
(`AppLCtx` needs `v.isPanic = false`), so no model body has the triple. Real Go interface values are never
panic outcomes, but nothing in Perennial says so (`GoInterfaceOk` has no such field, and `roundTripperOk`
gives none). So the axiom keeps its statement, and the typing claim stays in it. Two ways to give it a
witness: a Perennial fact that a `GoInterfaceOk` of a pointer type holds `#l` (or at least is not a panic
value), or a typing law of `roundTripperOk`. Both are beyond N2, so it is left for E to choose.

**`Serve_spec`'s text** is now `Serve_specOf (@! Serve) H`. `Serve_specOf serve H` is the same triple stated of any
body `serve`, and `Serve_implSpec impl H := Serve_specOf impl H`. This keeps one copy of the `httpProcSlots`
stock (bounds gate). The meaning is unchanged. After lean's T batches, `ReqContext_implOk` takes
`context.Assumptions`, as `ReqContext_isContext_interim` did.
