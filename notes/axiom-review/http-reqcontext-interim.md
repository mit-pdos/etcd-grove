# `http.ReqContext_isContext_interim`: a server request's context is a context (2026-12-10, lease timing M6)

Review for the M6 packet (`notes/lease-m6-packet.md` §3.3), by the `axiom` skill's method: try to build a Go
program that the axiom lets one prove panic-free but that panics. Branch `lease-s4lease-swap2-wip/2026-12-09`
at `527343b22e`. Go: go1.27.3 (`etc/goose.py`'s `GO_TOOLCHAIN`), source at
`.lake/goose/goroot-go1.27.3/src` (identical to the toolchain's in the module cache). The Go check is
`examples/axiomcx/reqctx/` (3 tests, all PASS at go1.27.3 with `-race`). Companion notes: `http-srvhanded.md`
(the opaque the premise rests on) and `http-srvreqctx.md`.

## The statement

`Proof/net/http/ReqContextInterim.lean:32-57`:

```lean
def srvReqCtxOk (ctx : GoInterfaceOk) : IProp GF :=
  iprop(srvReqCtx ctx ∗ ∃ cd : context.ContextDesc (IProp GF), context.isContext ctx cd)

def ReqContextCtx_spec : Prop :=
  ∀ (r : Loc) (R : HReq) (rd : GoInterface),
    ⊢ {{ reqAt (GF := GF) r R rd }}
        (App (Val (r @!! go.GoType.PointerType _root_.Perennial.net.http.Request.ty @!! go!"Context"))
          (Val #()))
      {{ (ctx : GoInterfaceOk), RET #(GoInterface.ok ctx); srvReqCtxOk ctx }}

axiom ReqContext_isContext_interim : ReqContextCtx_spec (GF := GF)
```

- `reqAt r R rd` (`Boundary.lean:1144-1151`): persistent read-only points-tos of `r`'s `Method`, `URL` (and its
  `Path`), `Header`, `RemoteAddr` and `Body` fields, and `srvHanded r` (opaque, no law, given only by the serve
  boundary: `handlerOk`/`handlerFor` in `Serve_ok`, `mux_handlerOk_ok`).
- `srvReqCtx ctx` (`ReqContext.lean:44`): opaque, no law (`http-srvreqctx.md`).
- `context.isContext ctx cd` (Perennial `Proof/context/Base.lean:638`): Perennial's model of a context, for some
  description `cd` (deadline, Done ghost names, Done proposition `PDone`): `Deadline` returns `cd.Deadline`;
  `Done` returns a channel with `isContextDone` (a broadcast channel whose close means done, or the closed
  `closedchan`; either way `isChan`, so non-`nil`: `isChan_ne_nil`); `Err` returns `nil` or, once done,
  `Canceled`'s or `DeadlineExceeded`'s value; `Value(&cancelCtxKey)` returns a valid `*cancelCtx` if it returns
  one; the Done channel is not `closedchan` unless done; the context is not a `stopCtx`, and
  `parentCancelCtx(ctx)` finds a `*cancelCtx` whose cancellation implies `ctx`'s; `context`'s `closedchan` is
  initialized.

**Claim, in words:** `r.Context()` of a request net/http's server handed a handler returns a non-`nil` context
satisfying Perennial's `context.isContext` at some description, besides `srvReqCtx`.

## Verdict

**Survives.** No counterexample with the boundary as it stands. Its truth rests on two things, both checked
below: (1) the premise holds only of a request `http.Serve` read and handed over (`srvHanded`); (2) the
context Go's server sets on such a request is a `*cancelCtx` over a chain of standard-library contexts
rooted at `Background()`, which `isContext` describes.

Two qualifications, neither a refutation:

- **`srvHanded` is load-bearing.** Read at `srvHandedRaw := True`, the axiom is false (below, "The premise").
  The packet's §3.4 said both opaques are "sound at `True`"; that is wrong for `srvHandedRaw` (corrected there;
  `http-srvhanded.md`).
- **It depends on `http.Serve` being the only serve entry point with a spec.** A future spec of
  `(*Server).Serve`/`ListenAndServe` that lets the program set `BaseContext` or `ConnContext` would make it
  false unless it restricts them to contexts `isContext` describes (below).

The docstring's citation `server.go:3427-3440, 3472` for `BaseContext` is stale at go1.27.3: those lines are
`serverHandler.ServeHTTP` and `ListenAndServe`. The base context is at `server.go:3562-3572` (`Server.Serve`),
the `BaseContext`/`ConnContext` fields at `:3156-3168`, the `ConnContext` call at `:3594-3601`. A docstring
fix for the next Lean edit of the file; no meaning changes.

## What Go does (go1.27.3)

- `(*Request).Context` (`net/http/request.go:357-362`): `if r.ctx != nil { return r.ctx }; return
  context.Background()`. It reads only `r.ctx`.
- `http.Serve(l, h)` (`server.go:3036-3039`): `srv := &Server{Handler: handler}; return srv.Serve(l)`,
  so `BaseContext` and `ConnContext` are `nil`.
- `(*Server).Serve` (`server.go:3562-3572`): `baseCtx := context.Background()` (the `BaseContext` hook is `nil`),
  `ctx := context.WithValue(baseCtx, ServerContextKey, s)`; per connection `connCtx := ctx` (no `ConnContext`,
  `:3594-3601`), `go c.serve(connCtx)` (`:3604`).
- `(*conn).serve` (`server.go:1949-2050`): `ctx = context.WithValue(ctx, LocalAddrContextKey, …)` (`:1953`);
  for HTTP/1, `ctx, cancelCtx := context.WithCancel(ctx)` (`:2050`), cancelled when the connection ends.
- `(*conn).readRequest` (`server.go:1089-1090`): `ctx, cancelCtx := context.WithCancel(ctx); req.ctx = ctx`, on
  the request it has just allocated (`readRequest(c.bufr)`), before any handler sees it. Then
  `serverHandler{c.server}.ServeHTTP(w, w.req)` (`:2157`) and `w.cancelCtx()` once it returns (`:2159`).
- HTTP/2 (only over a TLS listener for `http.Serve`: the default protocols are HTTP/1 and TLS HTTP/2,
  `server.go:3658-3688`; unencrypted HTTP/2 needs `Server.Protocols`): `serveHTTP2Conn(ctx, …)`
  (`server.go:2024`, `http2.go:94-110`) passes the connection's context; `serverConnBaseContext`
  (`internal/http2/server.go:393-394`) makes `context.WithCancel` of it, each stream
  `context.WithCancel(sc.baseCtx)` (`:2087`), and the request is built with that context
  (`internal/http2/server.go:2212`, `http2.go:138`).
- Nothing writes `r.ctx` of a handed request afterwards: `WithContext` and `Clone` return a copy; `ServeMux`
  writes only `Pattern`/`pat`/`matches`; the server's `finishRequest` touches the body and form, not `ctx`.

So the context returned is always a `*context.cancelCtx` whose chain is `cancelCtx` → (`cancelCtx` →)
`valueCtx` → `valueCtx` → `Background()`: no deadline, `Value(&cancelCtxKey)` is itself, its `Done` channel
its own, `Err` is `nil` until cancelled and then `Canceled` (the server's and the connection's cancels are
plain `cancel()`s). Every link is a standard-library context that Perennial's `context` proofs cover
(`WithCancel`, `WithValue`, `Background`; `CancelCtxContext.lean`, `ValueCtxContext.lean`), which is what
`isContext` states. `net/http` imports `context`, so `context`'s `closedchan` is initialized before any request
is served (`isClosedchanInit`).

Checked at go1.27.3 (`examples/axiomcx/reqctx`, `TestHTTP1`, `TestHTTP2OverTLSListener`): in the handler the
context is `*context.cancelCtx`, no deadline, `Err() == nil`, `Done() != nil`, `Value(ServerContextKey)` the
`*Server`, two `r.Context()` calls equal; after `ServeHTTP` returns, `Done` closes, `Err()` and
`context.Cause` are `Canceled`, a `WithCancel` child is cancelled with it, and `Deadline`/`Value` still return.

## Attacks

| attack | outcome |
|---|---|
| **The premise without `srvHanded`** (`srvHandedRaw := True`): the program builds `r := &http.Request{Method: "GET", URL: &url.URL{Path: "/"}, Header: http.Header{}, RemoteAddr: "1.2.3.4:5", Body: http.NoBody}` and runs `if r.Context().Done() == nil { panic(…) }` | **refutes that reading.** The struct literal's fields give every points-to `reqAt` names (`hdrAt` is a definition over the program's own map), `r.ctx` is `nil`, `Context()` is `Background()`, whose `Done()` is `nil` (`context/context.go:188-190`): Go panics (`TestProgramBuiltRequest`). The axiom would give `isContext`, whose `HDone` returns a channel with `isContextDone`, so `isChan` and `ch ≠ nil` (`isChan_ne_nil`, Perennial `Proof/context/Base.lean:993`): the `panic` branch is unreachable in the proof. Blocked in the real theory: `srvHandedRaw` is opaque and nothing but the serve boundary gives it. This is ledger D.1's defect (2026-12-08), fixed by `srvHanded`. |
| A request the program builds with its own context (`WithContext`, `NewRequestWithContext`, `Clone`) | blocked: no `reqAt` (no `srvHanded`); and `WithContext_spec`'s result is `reqOwn` (`Boundary.lean:807`, with the opaque `reqRest`), which gives no `Method`/`URL`/`Body` points-to. |
| Overwrite a handed request's `ctx` (`*r = *r2`) | not provable: `reqAt` gives read-only points-tos of five fields only, no spec gives a whole `Request`'s points-to; Go code outside `net/http` cannot name `ctx`. |
| **A program's `BaseContext`/`ConnContext`** (a context type whose `Deadline` panics, or whose `Done` is `nil`) | unreachable today: only `http.Serve` has a spec (`Serve_spec`, `Boundary.lean:1277`), and it builds a `Server` with neither hook. Would refute the axiom if a spec of `(*Server).Serve` let the program set them unrestricted: such a spec must require `isContext` (or more) of what they return. |
| A deadline on the request context (`Server.ReadTimeout`/`WriteTimeout`) | none: those are connection deadlines (`SetReadDeadline`), not context deadlines; and `cd.Deadline` is existential anyway. |
| HTTP/2 (TLS listener, ALPN `h2`) | holds: the stream's `*cancelCtx` over the connection's (`TestHTTP2OverTLSListener`). |
| The context after the handler returns (a goroutine keeps `r`; `reqAt` is persistent) | holds: `r.ctx` unchanged, cancelled with `Canceled`; `isContext` covers a cancelled context (`TestHTTP*`). |
| Two calls, two existential descriptions `cd₁`, `cd₂` | no contradiction: the axiom never says they differ; the same `cd` witnesses both. |
| `HErr`'s `isCtxErr` (`Canceled`/`DeadlineExceeded` only) | holds: every cancel in the chain is a plain `cancel()`, so `Canceled` (`TestHTTP*` check `Err` and `Cause`). |
| `HParentCC`: `parentCancelCtx(ctx)` finds a `*cancelCtx` once the Done channel is known and not `closedchan` | holds: `ctx` is itself a `*cancelCtx`; `Value(&cancelCtxKey)` returns it and its `done` is that channel. |
| `isClosedchanInit` without `isPkgInit` in the premise | holds of Go (`net/http` imports `context`, initialized first); the premise-free form is shared with every serve-boundary axiom. |

## Users

- `leasehttp.leaseHandler.ServeHTTP.wp_proof` takes it as the callee hypothesis `hCtx : http.ReqContextCtx_spec`
  (`Proof/go_etcd_io/etcd/server/v3/lease/leasehttp/leaseHandler__ServeHTTP.lean:140`), at `r.Context()`; the
  link passes the axiom (`Proof/go_etcd_io/etcd/server/v3/etcdserver/Link.lean:2895`, from
  `etc/link-lean-first-server.txt:526-528`).
- The handler hands `srvReqCtxOk ctx` to its functions (`renewFnOk`/`ttlFnOk`,
  `Proof/go_etcd_io/etcd/server/v3/lease/leasehttp/Defs.lean:104-135`); `EtcdServer.LeaseHandler`
  (`EtcdServer__LeaseHandler.lean:121,138`) unfolds it for `isContext`, which the server's
  `leaseRenewAsPrimary`/`leaseTimeToLiveAsPrimary` specs take (`leaseCtx false`).
- It reaches a root for the first time with this landing (the server's `Link` links the lease handler);
  collection `etc/tcb-collections/lease-timing.txt:43`. axiom-tok entry: `etc/axiom-tok-allow.txt:490`
  (`7:cd`, the existential description).

## Why interim, and what retires it

The ledger: 2026-12-07 (the `EtcdServer.LeaseHandler.spec` entry, "Context step axiom", the coordinator's
ruling) replaced the handler proof's `sorry` (`srvReqCtx` has no law, and `leaseCtx false` needs
`isContext`) by this step axiom; 2026-12-08 "`http.reqAt` carries `srvHanded r`" (#90 D.1, coordinator-E
7511145239) restricted its premise to server-handed requests. It is interim because it states a fact of
net/http's server (what it puts in `r.ctx`) as a fact of `Request.Context`, with nothing modeling the field.

It retires when net/http's server context is modeled and `Request.Context` is proved over it: `srvHanded r`
(or `reqAt`) carries the field fact `reqF "ctx" r ↦□ c` with `isContext c cd` of the server's context, which the
serve boundary (`Serve_ok`'s text) then states and is reviewed for, and `Request.Context`'s two-line body
(`request.go:357-362`, translated) proves `ReqContextCtx_spec` from it. The trusted claim then moves into
`Serve_ok`, where it belongs, instead of being a separate axiom about a names-only method.

## Not tried

- A Lean proof of the `srvHandedRaw := True` program (the argument is a few steps: `reqAt` from the struct
  literal's points-tos, the axiom, `HDone`, `isChan_ne_nil`); not needed, since that reading is not the
  theory's.
- `Hijack`ed connections and `Server.Shutdown` mid-request (argued: neither writes `r.ctx`; both cancel it).
