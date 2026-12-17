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

## N2b: the returned types pinned (2026-12-15, E #94 7747019455)

Class G1 of the `dyn` design (#94 7746664961): a post that claims the methods of a value the axiom returns
must say what type the value has, or the claim is about whatever table an instance picks for it.
- **`MaxBytesReader_implOk`**: the post gains `⌜lr.ty = ptr maxBytesReader.ty⌝` (go1.27.3 `request.go:1213`
  returns `&maxBytesReader{...}`). `maxBytesReader.Read` is goose `trusted` (`opaque maxBytesReader.Read.impl`),
  and the axiom takes `net.http.Assumptions`, which pin `methods (ptr maxBytesReader) "Read"` to it. So the post's
  `io.readerOkOut` is a claim about that one body. The `.As`/`.Unwrap` rows are about the returned errors
  (`mbErrTree`, class G2: the wrapped reader's errors, a disjunction), so they stay.
- **`ReqContext_implOk`**: `srvReqCtxOk ctx` gains `⌜ctx.ty = ptr context.cancelCtx.ty⌝`. A server-handed
  request's `r.ctx` is `context.WithCancel(...)`'s result over HTTP/1 (`server.go:1089`) and HTTP/2
  (`internal/http2/server.go:2087`, `http2.go:138`), a `*cancelCtx` (`context/context.go:274-281`). The axiom
  already takes `context.Assumptions`, which pin `*cancelCtx`'s methods to their translated bodies.
- Ledger: `notes/specs-only/ledger.md`, "N2b". No witness yet, as for N2 (option (a)).
- Follow-up, not done: `maxBytesReader.Read` could be translated with its body and proved over `readerOkUntil`
  of the wrapped reader, which would turn most of `MaxBytesReader_implOk` into a theorem. What blocks it is
  `l.w.(requestTooLarger)`: that needs a model of `respWriter`/`respHdrs` (the same #24 phase-7 model).

## `CloseIdleConnections`: the Perennial lemma does not follow (E #94 7747019455, option 1; reply 7747062789)

E asked for option 1 as a Perennial lemma: a `GoInterfaceOk` whose `ty` is a pointer type holds `#l`, or at
least is not a panic value. It does not follow from Perennial's typing:
- `GoInterfaceOk` is `structure GoInterfaceOk where ty : go.GoType; v : val` (`Perennial/GooseLang/Lang.lean:438`),
  with no invariant. `⟨ptr Transport, PanicV p⟩` is a `GoInterfaceOk`, so the statement is false for an arbitrary
  one.
- `IntoValTyped` is about `#x` of a typed Lean `x`. `intoVal_not_panic` covers only values of that form, and
  `ti.v` is not one.
- `roundTripperOk` only states the triple of `methods ti.ty "RoundTrip" ti.v`. `(*Transport).RoundTrip` is
  names-only (no `RoundTrip_unfold` in `net.http.Assumptions`), so that entry is arbitrary and constrains `ti.v`
  in no way.

A true version needs either an invariant on `GoInterfaceOk` (every interface value Go makes has a well-typed,
non-panic `v`) or a typing judgment on the values interfaces carry: a design change to Perennial's interface
representation, not a lemma (`notes/perennial-changes.md`, "Interface values carry no typing"). So the axiom
keeps its statement (`∃ tr, ⌜ti.v = #tr⌝ ∗ …`), with no witness and no new assumption.
