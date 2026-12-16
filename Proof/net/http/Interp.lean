/-
**The shared interpretations of net/http's sealed predicates, consistency-only** (etcd-grove#94 pinH H1v,
2026-12-16; design #94 7776558910 §3-4, started 7781854258, coordinator-E's condition 7776616491 item 3).

Each `c.interp` here is the one reading of the sealed opaque `c` (a field of `HttpPreds`, `Preds.lean`) under which
every axiom of the net/http unit (every axiom stated at `httpPredsLit`) has a witness (`Wit*.lean`), the pin gate's
rule G-6 (`etc/PinCheck.lean`, "G-6"). Untrusted: nothing here enters the trust base.

**The reading is consistency-only.** It is the run of a Go program in which no HTTP server ever accepts a
connection and no dial ever succeeds:
- `http.Serve` returns its listener's `Accept` error at once (go1.27.3 `net/http/server.go:3574-3592`: `rw, err := l.Accept()`,
  then `return err` once the error is not temporary);
- `Transport.RoundTrip` returns its dial's error (`transport.go:611`, `roundTrip`, through `getConn`, `transport.go:1583`, returns `dialConn`'s error).

So no handler ever gets a response writer, a request body or a request the server handed over, and no client ever
gets a response: those predicates read `False` and their consumers' witnesses hold vacuously. The other predicates
read what Go gives of a request being built (`NewRequest`, `WithContext`), of a mux and of an error
(`InterpErr.lean`), and `urlOf` reads as what `url.URL.String` returns (`InterpURL.lean`). `httpCliP` and `httpSrvP`
are kept (no interpretation): the unit's axioms name them only in premises.

These show that the unit's axioms are jointly satisfiable by a behaviour of Go's net/http, nothing about a request
served. #24 phase 7 S5's model (a server and a transport that run) replaces this module and the witnesses, without
changing a statement.
-/
module

public import Proof.net.http.Preds

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors}

/-! ### The server's side: never inhabited (`Serve` never accepts) -/

/-- `respWriterOpq`, consistency-only: no response writer exists. Go hands a writer only to the handler of a request
`Serve` read off an accepted connection (`server.go:2157`, `serverHandler{c.server}.ServeHTTP(w, w.req)`), and `Serve`
returns at its listener's `Accept` error before any (`server.go:3574-3592`). -/
def respWriterOpq.interp [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (H : HttpNet GF) (wr : GoInterface) (a : GoString) (R : HReq) (γk : GName)
    (st : Option w64) (w : List w8) : IProp GF := iprop(False)

/-- `respHdrsOpq`, consistency-only: a writer's header map; no writer exists (`respWriterOpq.interp`). -/
def respHdrsOpq.interp [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (wr : GoInterface) (hs : List (GoString × GoString)) : IProp GF := iprop(False)

/-- `bodyReaderOpq`, consistency-only: a server request's body (`transfer.go:576-586`, set by `readRequest`, `server.go:1032`); no request is
read (`respWriterOpq.interp`). -/
def bodyReaderOpq.interp [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (rd : GoInterface) (R : HReq) (r : List w8) : IProp GF := iprop(False)

/-- `bodyFailedOpq`, consistency-only: as `bodyReaderOpq.interp`. -/
def bodyFailedOpq.interp [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (rd : GoInterface) (R : HReq) (r : List w8) : IProp GF := iprop(False)

/-- `bodyStreamOpq`, consistency-only: as `bodyReaderOpq.interp`. -/
def bodyStreamOpq.interp [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (rd : GoInterface) (Pre Φ : List w8 → Prop) (r : List w8) : IProp GF := iprop(False)

/-- `srvHandedRaw`, consistency-only: a request the server handed a handler; none (`respWriterOpq.interp`). -/
def srvHandedRaw.interp [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (r : Loc) : IProp GF := iprop(False)

/-- `srvReqCtxRaw`, consistency-only: the context of a request the server handed a handler (`server.go:1089-1090`,
`req.ctx = ctx` in `readRequest`); none (`respWriterOpq.interp`). -/
def srvReqCtxRaw.interp [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (ctx : GoInterfaceOk) : IProp GF := iprop(False)

/-! ### The client's responses: never inhabited (`RoundTrip` never returns one) -/

/-- `respReaderOpq`, consistency-only: the body of a response `RoundTrip` returned (`transport.go:2454`, `2578`:
`persistConn.readLoop`'s `bodyEOFSignal`); `RoundTrip` returns its dial's error instead (`transport.go:611`). -/
def respReaderOpq.interp [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (H : HttpNet GF) (rd : GoInterface) (R : HReq) (γk : GName) (st : w64)
    (r : List w8) : IProp GF := iprop(False)

/-- `respCloserRaw`, consistency-only: as `respReaderOpq.interp`. -/
def respCloserRaw.interp [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (rd : GoInterface) : IProp GF := iprop(False)

/-- `respReadAnyRaw`, consistency-only: as `respReaderOpq.interp`. -/
def respReadAnyRaw.interp [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (rd : GoInterface) : IProp GF := iprop(False)

/-- `readErrOfRaw`, consistency-only: an error a response body's `Read` returned; no response body exists
(`respReaderOpq.interp`). -/
def readErrOfRaw.interp [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (rd err : GoInterface) : IProp GF := iprop(False)

/-! ### A request being built, a mux -/

/-- `reqRestRaw`: the request at `r`, whole and read-only (persistent), with a URL. Go: `NewRequestWithContext` allocates
the `*Request` (go1.27.3 `net/http/request.go:917-925`, `req := &Request{...}`) with `URL: u`, the `*url.URL` `url.Parse`
returned, and etcd writes none of its fields after (it calls `Header.Set`, which writes the header map, not the
field; `WithContext` copies the struct into a new one, `request.go:373-381`, which reads all of it, hence the whole
struct here, not only the `URL` field; `reqURL_okP` reads the URL). The method, host, path and body are read only by
`RoundTrip`, which fails before reading them. (etcd-grove#94 pinH H1v, 2026-12-16: until then the `URL` field only,
which a faithful `WithContext` copy cannot load the struct from.) -/
def reqRestRaw.interp [gs : GooseSemantics] [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (r : Loc) (meth host path : GoString) (body : List w8) : IProp GF :=
  iprop(∃ (v : _root_.Perennial.net.http.Request) (u : _root_.Perennial.net.url.URL), r ↦□ v ∗ v.URL' ↦□ u)

/-- `reqCtxRaw`, consistency-only: no fact. Only `RoundTrip` reads a client request's context (`transport.go:613`,
`ctx := req.Context()`), and it fails before using it. -/
def reqCtxRaw.interp [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (r : Loc) (ctx : GoInterfaceOk) : IProp GF := iprop(True)

/-- `reqStreamRaw`, consistency-only: no fact. Only `RoundTrip` reads a request's streamed body (`transport.go:2836`,
`persistConn.writeLoop`'s `wr.req.Request.write`), and it fails before writing. -/
def reqStreamRaw.interp [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (r : Loc) (Pre Φ : List w8 → Prop) : IProp GF := iprop(True)

/-- `muxOwn`, consistency-only: no fact. Go's `ServeMux` table (`server.go:2647-2652`) is read only by
`ServeMux.ServeHTTP` on a request the server handed it, and there is none (`srvHandedRaw.interp`); `Handle`'s
preconditions are the axioms' own. -/
def muxOwn.interp [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (m : Loc) (regs : List (GoString × GoInterface)) : IProp GF := iprop(True)

/-- `transportOkRaw`, consistency-only: no fact. Go: what `CloseIdleConnections` needs of its receiver is that it is a
`*Transport` built by `NewTimeoutTransport` (go1.27.3 `net/http/transport.go:949-969` reads and writes only the
transport's own fields, under its own locks); the witness of `CloseIdleConnections_implOk` holds whatever the reading. -/
def transportOkRaw.interp [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] (tr : Loc) : IProp GF := iprop(True)

end defs

end http
end EtcdGrove
end Perennial
