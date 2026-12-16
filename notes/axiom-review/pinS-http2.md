# #94 batch S, helper "http2": a server handler's writer and request body, typed (2026-12-16, zeldovich-proving-2)

Scope: the server-side `net/http` rows on methods of handler inputs, `pinS-http.md`'s finding 2 ("Possible next step"):
`dyn http.respWrite_ok .Write`, `http.respWriteHeader_ok .WriteHeader`, `http.RespHeader_ok .Header`, `http.Flush_ok
.Flush` (the response writer), `http.bodyRead_ok .Read`, `http.bodyStreamRead_ok .Read`, `http.ReqBodyClose_ok .Close`
(the request body). Branch `p2-pinS-http2/2026-12-16`, off `p2-pinS/2026-12-16` `16f00b438ae`. Ledger entry:
`/shared/tmp/ps2/pinS/http2/ledger.md`. Go: go1.27.3 (`src/net/http`, `src/net`).

## What Go's server hands a handler (all return paths)

`http.Serve(l, h)` is `(&Server{Handler: h}).Serve(l)` (`server.go:3036-3039`). `Serve_spec`'s listener is a
`*net.TCPListener` (`httpListenerAt l a P` → `netListenerOpen l a`, `⌜l = interface.mkOk (ptr net.TCPListener) #t⌝`,
`Proof/net/InvNet.lean:95-97`): no premise needed, the deployments' listeners (`net.Listen("tcp", …)`,
`examples/etcd/dist/server/server.go:227`, `restart3.go:184`, `auth3.go:83`) are already the only ones the spec admits.

- `Server.Serve` (`server.go:3529-3604`) wraps `l` in `onceCloseListener` (`:3550`), accepts `rw` (`:3574`;
  `TCPListener.Accept`, `net/tcpsock.go:383-392`, a `*TCPConn`) and runs `c := s.newConn(rw)`, `go c.serve(…)`.
- `conn.serve` (`server.go:1949-2165`): the TLS branch needs `c.rwc.(connectionStater)` (`:1981`), a
  `ConnectionState()` method `*net.TCPConn` lacks (no `ConnectionState` in `src/net`): never taken, so no HTTP/2 over TLS
  and no `TLSNextProto` handler. Unencrypted HTTP/2 needs `protos.UnencryptedHTTP2()` (`:2063`), false for a nil
  `Protocols` (`protocols`, `:3658-3690`: HTTP/1, and HTTP/2 unless disabled, the latter TLS-only). So HTTP/1 (`:2072-`).
- `readRequest` (`server.go:1031-1123`): the writer is `w = &response{…}` (`:1105`). The body `req.Body` is `noBody` or
  `*body` (`readTransfer`, `transfer.go:571-589`: `NoBody`, `http.go:190`, or `&body{…}`); `readRequest` panics on any
  other type (`:1093-1101`, before any handler runs).
- `Expect: 100-continue` with a nonzero `ContentLength` replaces the body by `&expectContinueReader{readCloser: req.Body,
  …}` (`server.go:2125-2131`).
- The handler runs as `serverHandler{c.server}.ServeHTTP(w, w.req)` (`:2157`), which calls `sh.srv.Handler` (ours, non-nil:
  `handlerOk` needs `h = GoInterface.ok hi`) on the same `rw`, `req`, or `globalOptionsHandler` for `OPTIONS *`, not ours
  (`:3427-3436`). `ServeMux.ServeHTTP` (`:2909-2923`) passes the same `w`, `r` to the routed handler (and the mux's own
  answers call no handler).

So: the writer is a `*response`; the body a `*body`, `noBody` or `*expectContinueReader`.

## Outcomes

| axiom (new) | was | row | outcome |
|---|---|---|---|
| `http.respWrite_typedOk` | `http.respWrite_ok` (now a theorem) | `.Write` | **type premise + method pinned** (`response.Write`, trusted) |
| `http.respWriteHeader_typedOk` | `http.respWriteHeader_ok` | `.WriteHeader` | same (`response.WriteHeader`, trusted) |
| `http.RespHeader_typedOk` | `http.RespHeader_ok` | `.Header` | same (`response.Header`, trusted) |
| `http.Flush_typedOk` | `http.Flush_ok` | `.Flush` | same (`response.Flush`, trusted) |
| `http.bodyRead_typedOk` | `http.bodyRead_ok` | `.Read` | same (`body.Read`, `expectContinueReader.Read`, `noBody.Read`, trusted) |
| `http.bodyStreamRead_typedOk` | `http.bodyStreamRead_ok` | `.Read` | same |
| `http.ReqBodyClose_typedOk` | `http.ReqBodyClose_ok` | `.Close` | same (`body.Close`, `expectContinueReader.Close` trusted; `noBody.Close` translated) |

Each `X_typedSpec` is `X_spec` with the receiver's type as a Lean premise (`wi.ty = ptr response.ty →`, resp.
`srvBodyTyOk ri.ty →`, the disjunction of the three body types), which the gate reads as a type fact; the axiom takes
`[net.http.Assumptions]`, whose `ptr_Write_unfold`, … pin the methods. Error rows (`.Error .Is .Unwrap`, `bodyRead
.As .Unwrap`) stay, renamed to the `_typedOk` axioms (`pinS-http.md` finding 1: no finite set of translated types).

**How the premise is discharged (no caller changes).** The opaque predicates `respWriter`, `respHdrs`, `bodyReader`,
`bodyFailed`, `bodyStreamRaw` became definitions: the old opaque one (`…Opq`) and the type (`srvWriterTy wr`,
`srvBodyTy rd`; `Boundary.lean`). The old names `X_ok : X_spec` (statements unchanged) are theorems
(`Axioms.lean`, section `typedDerived`): the premise from the pre's predicate (`respWriter_ty`, `respHdrs_ty`,
`bodyReader_ty`, `bodyFailed_ty`, `bodyStream_ty`). They now take `[net.http.Assumptions]`, as does
`ReadFull_stream_ok` (over `bodyStreamRead_ok`); every Link that passes them already had the instance (it passes
`http.Error_ok`, or its package's `Assumptions` reach net/http's).

`handlerOk`/`handlerFor` are unchanged in text: their argument's `respWriter`, `respHdrs`, `reqBody` now carry the types.
So the type is claimed by the predicates' producers, all axioms: `Serve_implOk` (through `handlerOk`'s argument: true by
the walk above), `mux_handlerOk_ok` (passes the same writer and body), `probing.NewHandler.implOk` (its `handlerFor`,
an argument: assumed, not claimed), the consumer axioms' posts (the same `wr`/`rd` as their pre), `Error_implOk`'s post
and `MaxBytesReader_implOk`'s post's `respHdrs wr` (the writer of its pre). No proof produced these predicates (they
were opaque), so none can produce them now without one of those axioms.

Not done as the brief first suggested (a new binder in `handlerOk`/`handlerFor`, ≈36 files): the facts in the
predicates give the same pins with no caller edits.

## Witnesses / findings

No witness (option (a)): the claims are about the opaque `respWriterOpq`, `respHdrsOpq`, `bodyReaderOpq`,
`bodyFailedOpq`, `bodyStreamOpq` and the opaque method bodies: **witness needs a shared model of `respWriterOpq`,
`respHdrsOpq`, `bodyReaderOpq`, `bodyFailedOpq`, `bodyStreamOpq`** (the net/http server reference model, #24 phase 7).
No FALSE axiom found.

## NEW trusted entries (goose `trusted`, `Code/net/http.toml`; opaque bodies in `TrustedCode/net/http.lean`)

| entry | Go (go1.27.3) |
|---|---|
| `response.Write` | `server.go:1670` |
| `response.WriteHeader` | `server.go:1202` |
| `response.Header` | `server.go:1144` |
| `response.Flush` | `server.go:1776` |
| `body.Read` | `transfer.go:847` |
| `body.Close` | `transfer.go:1003` |
| `expectContinueReader.Read` | `server.go:994` |
| `expectContinueReader.Close` | `server.go:1011` |
| `noBody.Read` | `http.go:194` (`return 0, io.EOF`; trusted: the main tree's net/http does not import `io`) |

Translated with its body (names-only before; not a trusted change): `noBody.Close` (`http.go:195`, `return nil`).
Axioms renamed: the seven `X_ok` → `X_typedOk` (the old names are theorems): tcb baselines and collections to regenerate
in the full run (`etc/tcb-baseline.txt`, `etc/tcb-collections/{server,grpc,putget-dist,etcd-all-single-process,…}.txt`).

## Measured (2026-12-16)

Targeted VM build of `Proof.net.http.Axioms` and the 81 modules naming the changed predicates/theorems (all handler
proofs, the three Links): green, no edit outside `Boundary.lean`/`Axioms.lean`. `etc/PinCheck.lean --axioms` on
`Proof.net.http.Axioms`: the seven `_typedOk` axioms have no method row (`*net/http.response.{Write,WriteHeader,Header,
Flush}`, `*net/http.body.{Read,Close}`, `net/http.noBody.{Read,Close}`, `*net/http.expectContinueReader.{Read,Close}`
pinned); left: `respWrite_typedOk`, `bodyStreamRead_typedOk`, `ReqBodyClose_typedOk` `.Error .Is .Unwrap`,
`bodyRead_typedOk` `.As .Unwrap` (finding 1 of `pinS-http.md`). Rows expected to clear: 7 (`respWrite_ok .Write`,
`respWriteHeader_ok .WriteHeader`, `RespHeader_ok .Header`, `Flush_ok .Flush`, `bodyRead_ok .Read`,
`bodyStreamRead_ok .Read`, `ReqBodyClose_ok .Close`); the 11 error rows move to the `_typedOk` names.
