/-
**A server request's context** (lease timing S5, 2026-12-06): `r.Context()` of a request net/http's server
hands a handler (`reqAt`, which holds only of such a request: its `srvHanded r`, #90 D.1), and the predicate `srvReqCtx` of what it returns, with the axiom `ReqContext_ok`.
First used by etcd's peer lease handler (`leasehttp.leaseHandler.ServeHTTP`), which passes the context to the
server's `leaseRenewAsPrimary`/`leaseTimeToLiveAsPrimary` (`leasehttp.renewFnOk`, `ttlFnOk`).

`srvReqCtx` is opaque, with no law yet: the axiom claims only that `Context()` returns a non-`nil` context
(go1.27.3 `net/http/request.go:357-362`: `r.ctx`, which the server sets on every request it reads,
`server.go:1089-1090`), so it is sound at `srvReqCtx := True`. (#90 D.1, 2026-12-08, coordinator-E's review
7511145239: until then its premise `reqAt` was field facts only, which a request the program allocates
could give, of whose `Context()`, `context.Background()` or a `WithContext` argument, `srvReqCtx` would
then hold; `reqAt` now carries `srvHanded r`, which only the serve boundary gives a handler, so
`srvReqCtx` holds only of a context Go's server made for a request it read.) A proof that calls
the context's methods needs laws of it (what Go's server context is: a `*cancelCtx` child of the
connection's context, `server.go:1089`), each a named axiom with its evidence. Kept out of `Boundary.lean`
so that adding it rebuilds only its importers.
-/
module

public import Proof.net.http.Boundary

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `srvReqCtx`'s fact, raw (opaque). -/
opaque srvReqCtxRaw [HeapGS HasLC.hasLC GF] [go.Semantics] (ctx : GoInterfaceOk) : IProp GF

/-- **`ctx` is the context of a request net/http's server handed a handler** (persistent; trusted,
opaque, no law yet: see the file header): the server's `*cancelCtx` (`server.go:1089`), never
`Background()` (the axiom's premise `reqAt` holds only of a server-handed request, `srvHanded`). -/
def srvReqCtx (ctx : GoInterfaceOk) : IProp GF := iprop(□ srvReqCtxRaw ctx)

instance srvReqCtx_persistent (ctx : GoInterfaceOk) : Persistent (srvReqCtx (GF := GF) ctx) := by
  unfold srvReqCtx; infer_instance

/-- **`r.Context()` of a request the server handed a handler** (`reqAt`, whose `srvHanded r` only the
serve boundary gives: `handlerOk`/`handlerFor`; never of a request the program allocated): a non-`nil`
context, the request's (`srvReqCtx`). Go: `if r.ctx != nil { return r.ctx }; return context.Background()`
(go1.27.3 `net/http/request.go:357-362`); the server sets `r.ctx` on every request it reads
(`server.go:1089-1090`), and it only reads `r.ctx`, which nothing writes once the server has handed the
request over (`WithContext` and `Clone` return a copy). -/
def ReqContext_spec : Prop :=
  ∀ (r : Loc) (R : HReq) (rd : GoInterface),
    ⊢ {{ reqAt (GF := GF) r R rd }}
        (App (Val (r @!! go.GoType.PointerType _root_.Perennial.net.http.Request.ty @!! go!"Context"))
          (Val #()))
      {{ (ctx : GoInterfaceOk), RET #(GoInterface.ok ctx); srvReqCtx ctx }}

/-- `Request.Context` (`ReqContext_spec`): see the file header for why it is sound. -/
axiom ReqContext_ok : ReqContext_spec (GF := GF)

end defs

end http
end EtcdGrove
end Perennial
