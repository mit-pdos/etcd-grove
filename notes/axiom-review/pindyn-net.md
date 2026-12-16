# #94 dyn, helper "net": the Net part's net/http rows (2026-12-15)

coordinator-E's rulings #94 7746664961 (the dyn design), 7742502006 (producer-pins-type), 7742572960 (option (a)).
Branch `p2-pindyn-net/2026-12-15`, off `lean` `88807eec88b`. Go: go1.27.3's `net/http`
(`/root/go/pkg/mod/golang.org/toolchain@v0.0.1-go1.27.3.linux-amd64/src/net/http`) and the Net model
(`models/net/http`, Go 1.27.3's source with the head parser replaced; `models/README.md`). Ledger entry:
`/shared/tmp/ps2/dyn/net/ledger.md` (the lead merges it).

## What changed

- `Net/Proof/net/http/ProtoDefs.lean`: `respOps w …` fixes the writer's type, `⌜i.ty = ptr response.ty⌝`;
  `bodyOps rd …` fixes the body's, `⌜ri.ty = ptr body.ty ∨ ri.ty = noBody.ty ∨ ri.ty = ptr expectContinueReader.ty⌝`.
  The facts are siblings of the method WPs (`∗` under the same `∃ i`/`∃ ri`), which the gate's type-fact recognizer reads.
- `Net/Spec/net/http/ReadResponse.lean`: `ReadResponse.spec_resp`'s post fixes the body reader's type,
  `bi.ty = ptr body.ty ∨ bi.ty = noBody.ty` (in the same `⌜⌝` as `rv.Body' = interface.ok bi`).
- `Net/Code/net/http.toml` (project `models-net`, regenerated `Net/Code/net/http/chunk*.lean`): `body.Read`,
  `body.readLocked`, `noBody.Read`, `expectContinueReader.Read` translated with their bodies (were names-only). Not a
  trusted change: names-only entries become translated ones. `net.http.Assumptions` now has
  `MethodUnfold (ptr body.ty) "Read"`, `MethodUnfold noBody.ty "Read"`, `MethodUnfold (ptr expectContinueReader.ty) "Read"`
  (and `ptr noBody`'s, `ptr body`'s `readLocked`); `response.Header`/`WriteHeader`/`Write` were already translated.
- Docstrings of the three axioms say where the types are fixed.

No new trusted entry, no new axiom, no opaque.

## Per axiom

| axiom | class | dyn methods | fix | Go evidence |
|---|---|---|---|---|
| `net.http.Serve.wp_proof` (`Net/Proof/net/http/Serve.lean`) | Dc* | `.Header .WriteHeader .Write` (`respOps`), `.Read` (`bodyOps`' `io.readerOk`), all in `handlerOk`'s argument `servePre` | the handler's argument fixes `w : *response` and `rd : *body ∨ noBody ∨ *expectContinueReader`; the axiom already takes `net.http.Assumptions`, which pins all four methods of those types (translated) | `server.go:1105` (`w = &response{…}`), `:2157` (`serverHandler{c.server}.ServeHTTP(w, w.req)`; `serverHandler.ServeHTTP`, `:3427-3436`, passes the same `rw` to the handler, `DefaultServeMux` or `globalOptionsHandler`), `:2129-2131` (100-continue wrapper); `transfer.go:574-589` (`readTransfer`'s `NoBody`/`&body{}`), `http.go:190` (`var NoBody = noBody{}`). Model: `server.go:1105`, `:2103`, `:2075-2077`; `transfer.go:571-587` |
| `net.http.ServeMux.ServeHTTP.wp_proof` (`Net/Proof/net/http/ServeMux__ServeHTTP.lean`) | Dc* | the same four, positive through the routed handler's `handlerOk` argument (and negative in its own `servePre`) | the same: the writer and body it passes on are the ones its pre gives, now typed; it takes `net.http.Assumptions` | `ServeMux.ServeHTTP` (`server.go:2909-2923`): `h.ServeHTTP(w, r)` after `findHandler`, the same `w`, `r` (its `Body` untouched) |
| `net.http.ReadResponse.wp_proof_resp` (`Net/Proof/net/http/ReadResponse.lean`) | G1 | `.Read` of the returned `Response.Body` (`io.readerOk bi`) | post pins `bi.ty = ptr body.ty ∨ bi.ty = noBody.ty`; the axiom takes `net.http.Assumptions` (both `Read`s translated) | `ReadResponse` → `readTransfer(resp, r, math.MaxInt64)` (`response.go:203`), whose body is `NoBody` or `&body{…}` (`transfer.go:574-589`; the spec's responses are not chunked, but the chunked cases give the same two types) |

## Proving instead (checked first, as E asked)

- `Serve.wp_proof`: not provable here. `Serve.wp_proof_rpc` is a theorem, but over `Serve.specHandler`
  (`ServeHandler.lean`), which covers only net/rpc's `CONNECT` path (`conn.serve` up to the hijack). `Serve.spec` for an
  HTTP handler needs `conn.serve` on general requests: the keep-alive loop over `protoLis`, the response writer's
  `Write`/`WriteHeader`/`finishRequest` (chunking, `Content-Length`), the `400` answer, a handler's panic. That is phase
  7's S5; no part of it is in the tree.
- `ServeMux.ServeHTTP.wp_proof`: not provable here. `MuxServe.lean` proves only the `CONNECT`-to-a-registered-literal
  case (`wp_ServeMux_ServeHTTP_connect`); the spec also needs the redirect (`307`, `cleanPath`, `Redirect`) and `404`
  (`NotFound`, `Error`) answers through the writer, and the general route, over `muxAt` (S5's mux dispatch).
- `ReadResponse.wp_proof_resp`: not provable here. `ReadResponse.wp_proof` (the `CONNECT` answer) is a theorem; the
  general head (header lines, `Content-Length`, close-delimited bodies) and the body reader's contract are S5's client half.

## Witnesses / findings

- No witness: the three axioms are over translated code (no opaque), so there is no `implOk` to witness; their `dyn` rows
  clear by the type facts plus the translated methods' `MethodUnfold` in `net.http.Assumptions`.
- The remaining row of `Serve.wp_proof`/`ServeMux.ServeHTTP.wp_proof`, `.Error` through `isPkgInit` (`fmtErrorOk`,
  negative) and `.ServeHTTP` (negative: the caller's handler) are not claims.
- No row needs a shared model (E's option (a)): the writer's and body's representations here are the Net part's own
  (`respOps`/`bodyOps` are defined, not sealed).

## Callers adjusted

Destructuring only (one more `-` in an `icases`/`obtain` pattern): `Net/Proof/github_com/mit_pdos/etcd_grove/examples/net/httpdriver/{HandlerOps,echo,teapotHandler,session}.lean`.
`respOps`/`bodyOps`/`servePre`/`spec_resp` are used nowhere else (main tree's net/http has its own definitions).
