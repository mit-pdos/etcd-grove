# The trusted opaque `http.srvHandedRaw`: a request net/http's server handed a handler (2026-12-10, lease timing M6)

Review for the M6 packet (`notes/lease-m6-packet.md` §3.4) of a trusted opaque: what it stands for, and
whether every statement over it means what its reader takes it to mean. Branch
`lease-s4lease-swap2-wip/2026-12-09` at `527343b22e`; Go go1.27.3 (`.lake/goose/goroot-go1.27.3/src`).
Companions: `http-reqcontext-interim.md` (the axiom that depends on it), `http-srvreqctx.md`.

## The text

`Proof/net/http/Boundary.lean:1120-1133`, and its one use, `reqAt`'s last conjunct (`:1144-1151`):

```lean
opaque srvHandedRaw (r : Loc) : IProp GF
def srvHanded (r : Loc) : IProp GF := iprop(□ srvHandedRaw r)

def reqAt (r : Loc) (R : HReq) (rd : GoInterface) : IProp GF :=
  iprop(reqF go!"Method" r ↦□ R.meth ∗ … ∗ reqF go!"Body" r ↦□ rd ∗ ⌜rd ≠ GoInterface.nil⌝ ∗ srvHanded r)
```

Introduced by ledger 2026-12-08, "`http.reqAt` carries `srvHanded r`" (#90 D.1, coordinator-E 7511145239).

## What it stands for

`srvHanded r`: **the request at `r` is one net/http's server read from a connection and handed to a handler**
(`conn.readRequest`, `server.go:1089-1090` for HTTP/1; the HTTP/2 stream's request, `internal/http2/server.go:2212`,
`http2.go:138`). For such a request the server has set the unexported `ctx` field before the handler runs and
nothing writes it afterwards (`http-reqcontext-interim.md`, "What Go does"). It is persistent: a request stays
the one the server handed.

## Who gives it, who takes it

- **Given only by the serve boundary**, inside `reqAt`, which only a handler's invocation receives: `handlerOk`
  (`Boundary.lean:1242`) and `handlerFor` (`:1914`), the handler contracts that `Serve_ok` (`Serve_spec`,
  `:1277`) and `mux_handlerOk_ok` take. Those axioms claim to call the handler only with `reqAt` of a request the
  server read: true (`server.go:2157` calls `ServeHTTP(w, w.req)`, `w.req` from `readRequest`; `ServeMux` passes the
  same `*Request` on).
- **No law**: no lemma or axiom introduces it from anything else, or derives anything from it. No other spec's
  post mentions `reqAt` or `srvHanded` (`grep` over `Proof/` and `Spec/`: only `Boundary.lean`, `ReqContext.lean`,
  `ReqContextInterim.lean` declare axioms over `reqAt`; the handler proofs only pass it on).
- **Taken** by `ReqContext_ok` and `ReqContext_isContext_interim` (through `reqAt`), whose claims about
  `r.Context()` are true only of a server-handed request; and by every handler contract, which then promise
  something only for requests the server delivers.

## Is it sound at `True`? No: its meaning is load-bearing

The packet's §3.4 said both opaques are "sound at `True`". For `srvHandedRaw` that is **false**:

- At `srvHandedRaw := True`, `reqAt` is field facts only, which a program gets of a request it builds:
  `&http.Request{Method: "GET", URL: &url.URL{Path: "/"}, Header: http.Header{}, RemoteAddr: "1.2.3.4:5",
  Body: http.NoBody}` gives every points-to `reqAt` names (`hdrAt` is a definition, `Boundary.lean:606-614`).
- Its `ctx` is `nil`, so `Context()` is `Background()` (`request.go:357-362`), whose `Done()` is `nil`
  (`context/context.go:188-190`).
- `ReqContext_isContext_interim` would then give `isContext` of it, whose `Done` returns a channel with `isChan`,
  hence non-`nil` (Perennial `isChan_ne_nil`, `Proof/context/Base.lean:993`). The program
  `if r.Context().Done() == nil { panic(…) }` would be proved panic-free and panics in Go
  (`examples/axiomcx/reqctx`, `TestProgramBuiltRequest`).

So the interim axiom is true only because `srvHandedRaw` is *not* `True`: it is the fact "the server handed this
request", which no program can produce for a request of its own. This is not a soundness problem of the
theory (the opaque is not `True`, and nothing introduces it), but it is what the reviewer must check of it:

**A model in which every statement over it is true:** `srvHandedRaw r := ∃ c cd, reqF "ctx" r ↦□ c ∗
context.isContext c cd` (with `c` the server's context). `Serve_ok`/`mux_handlerOk_ok` can give it (the server
sets `r.ctx` before the handler runs and never writes it again, so the field can be given up as read-only),
`ReqContext_isContext_interim` follows from it and `Request.Context`'s body, and `ReqContext_ok` holds at any
reading. At `True` the interim axiom fails (above); at `False` `handlerOk h` holds of every `h`, and `Serve_ok`
would claim that no handler panics (a forked goroutine's panic refutes that). So the reading is pinned between
the two, and the review question is whether a statement treats it as more or less than "server-handed".
None does today.

## Why a statement over it means what its reader takes it to mean

- **In a handler contract's premise** (`handlerOk`, `handlerFor`): "for every request the server hands you".
  Read as intended, it narrows what the handler is asked to handle to what Go's server really delivers. A
  proof of a handler cannot use it (no law), so it never helps prove a handler that would fail on some other
  request; it only marks which requests the contract is about.
- **In the serve boundary's claim** (`Serve_ok`, `mux_handlerOk_ok`): they promise the handler `reqAt`, so
  `srvHanded`, of each request they pass: true of every request `Serve` hands over, as above.
- **In the context axioms' premise**: their claims about `r.ctx` are about a request whose `ctx` the server set,
  and only the serve boundary can supply it.

What a reader must not assume: that it says anything about the request's other fields (the field facts are
`reqAt`'s other conjuncts), or that it holds of a copy (`WithContext`, `Clone`, `StripPrefix`'s copy): it does not,
and no spec gives it of one.

## What would break it

- A new spec that produces `reqAt` or `srvHanded` of a request the program allocated or copied. A wrapper that
  forwards a copy (`TimeoutHandler`, `StripPrefix`) would need to give the inner handler `srvHanded` of the copy,
  which is true only if the copy's context is still one `isContext` describes (`TimeoutHandler`'s `timerCtx`:
  yes; a program's own: no). Such a spec must say what the copy's context is.
- A spec of `(*Server).Serve` or `ListenAndServe` that gives `handlerOk` invocations while letting the program
  set `BaseContext`/`ConnContext`: the requests are server-handed, but their context is the program's
  (`http-reqcontext-interim.md`, attacks).

## Fingerprints

Its introduction moved `http.Serve_ok`, `http.mux_handlerOk_ok` and `probing.NewHandler.wp_proof` (packet §2.3,
group C) and enters the new interim axiom's statement. It is NEW in `etc/tcb-baseline.txt` with this landing.

## Retirement

It becomes a definition when net/http's server context is modeled (`http-reqcontext-interim.md`, "Why
interim"): the field fact above, stated by `Serve_ok`'s text and reviewed there.
