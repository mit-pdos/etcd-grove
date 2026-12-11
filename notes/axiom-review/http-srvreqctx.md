# The trusted opaque `http.srvReqCtxRaw`: the context of a server-handed request (2026-12-10, lease timing M6)

Review for the M6 packet (`notes/lease-m6-packet.md` §3.4) of a trusted opaque: what it stands for, and
whether every statement over it means what its reader takes it to mean. Branch
`lease-s4lease-swap2-wip/2026-12-09` at `527343b22e`; Go go1.27.3 (`.lake/goose/goroot-go1.27.3/src`).
Companions: `http-srvhanded.md`, `http-reqcontext-interim.md`.

## The text

`Proof/net/http/ReqContext.lean:38-63`:

```lean
opaque srvReqCtxRaw (ctx : GoInterfaceOk) : IProp GF
def srvReqCtx (ctx : GoInterfaceOk) : IProp GF := iprop(□ srvReqCtxRaw ctx)

def ReqContext_spec : Prop :=
  ∀ (r : Loc) (R : HReq) (rd : GoInterface),
    ⊢ {{ reqAt (GF := GF) r R rd }}
        (App (Val (r @!! go.GoType.PointerType _root_.Perennial.net.http.Request.ty @!! go!"Context"))
          (Val #()))
      {{ (ctx : GoInterfaceOk), RET #(GoInterface.ok ctx); srvReqCtx ctx }}
axiom ReqContext_ok : ReqContext_spec (GF := GF)
```

and `srvReqCtxOk ctx := srvReqCtx ctx ∗ ∃ cd, context.isContext ctx cd` (`ReqContextInterim.lean:32-33`), the
interim axiom's post.

## What it stands for

`srvReqCtx ctx`: **`ctx` is the context of a request net/http's server handed a handler**: the `*cancelCtx`
`conn.readRequest` sets (`server.go:1089-1090`; for HTTP/2 the stream's, `internal/http2/server.go:2087,2212`),
never `Background()` and never a context the program chose. Persistent.

## Who gives it, who takes it

- **Given only** by `ReqContext_ok` and `ReqContext_isContext_interim` (inside `srvReqCtxOk`), both at `r.Context()`
  of a request with `reqAt`, which carries `srvHanded r` (`http-srvhanded.md`).
- **No law**: nothing derives anything from it, and nothing else introduces it.
- **Taken** as a premise by proved specs only: `leasehttp.renewFnOk`/`ttlFnOk` (`Proof/go_etcd_io/etcd/server/v3/
  lease/leasehttp/Defs.lean:109-135`, through `srvReqCtxOk`), the contracts of the functions etcd's lease handler
  calls with `r.Context()`; `EtcdServer.LeaseHandler`'s proof (`EtcdServer__LeaseHandler.lean:121,138`) unfolds
  `srvReqCtxOk` and uses only its `isContext` half. No axiom takes it as a premise, and no top-level statement
  names it.

## Is it sound at `True`? Yes

Unlike `srvHandedRaw`, every statement over `srvReqCtxRaw` stays true at `srvReqCtxRaw := True`:

- `ReqContext_ok` then claims only that `r.Context()` returns a non-`nil` interface value. Always true:
  `request.go:357-362` returns `r.ctx` or `context.Background()`, both non-`nil`, and reads only `r.ctx`.
- `ReqContext_isContext_interim`'s post is `srvReqCtx ctx ∗ isContext …`: its truth is the `isContext` half's,
  reviewed in `http-reqcontext-interim.md`.
- The specs that take it are proved: a premise with no law only narrows what they claim.

So no axiom's truth depends on what `srvReqCtx` means: it is a marker, read by the reader as "the server's
request context", which no statement contradicts.

## Why a statement over it means what its reader takes it to mean

- **In `renewFnOk`/`ttlFnOk`'s premise**: "called at the context of a request the server handed the handler". As
  a premise of a function contract the handler is given, it makes the contract ask less of etcd's functions
  (only at such contexts). The server's proof of those functions (`EtcdServer.LeaseHandler`) does not use it: it
  proves them at every context with `isContext`, so the narrowing is not exploited, and nothing in the proof rests
  on it being the server's context.
- **In `ReqContext_ok`'s post**: what the reader takes (the server's context) is true of every context it is given
  of, because the premise is a server-handed request (`srvHanded`); before #90 D.1 (2026-12-08) the premise was
  field facts only and `srvReqCtx` could be given of `Background()`, which is what the reading excluded
  (ledger 2026-12-08, "`http.reqAt` carries `srvHanded r`").

What a reader must not assume: any property of the context. Its properties (a context, a `*cancelCtx`, cancelled
when the handler returns) are not in `srvReqCtx`; the one used (`isContext`) is stated beside it, by the interim
axiom.

## What would break it

A law added to it (a fact about the server's context: its type, its parent, when it is cancelled) is a trusted
statement and needs its own review and Go evidence (`ReqContext.lean`'s header: "each a named axiom with its
evidence"). Until then nothing can be broken by its reading.

## Fingerprints

`srvReqCtxRaw` is reached only through `ReqContext_isContext_interim` (and `ReqContext_ok`, which no linked result
reaches yet: `grep` finds no user). It is NEW in `etc/tcb-baseline.txt` with this landing.

## Retirement

It goes with the interim axiom, when net/http's server context is modeled (`http-reqcontext-interim.md`, "Why
interim"): `srvReqCtx` then becomes a definition (the server's context and its facts) or is dropped in favour of
`isContext`.
