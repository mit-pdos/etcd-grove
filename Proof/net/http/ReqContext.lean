/-
**A server request's context** (lease timing S5, 2026-12-06): `r.Context()` of a request net/http's server
hands a handler (`reqAt`), and the predicate `srvReqCtx` of what it returns, with the axiom `ReqContext_ok`.
First used by etcd's peer lease handler (`leasehttp.leaseHandler.ServeHTTP`), which passes the context to the
server's `leaseRenewAsPrimary`/`leaseTimeToLiveAsPrimary` (`leasehttp.renewFnOk`, `ttlFnOk`).

`srvReqCtx` is opaque, with no law yet: the axiom claims only that `Context()` returns a non-`nil` context
(go1.27.3 `net/http/request.go:357-362`: `r.ctx`, which the server sets on every request it reads,
`server.go:1089-1090`, else `context.Background()`), so it is sound at `srvReqCtx := True`. A proof that calls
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
opaque srvReqCtxRaw (ctx : GoInterfaceOk) : IProp GF

/-- **`ctx` is the context of a request net/http's server handed a handler** (persistent; trusted,
opaque, no law yet: see the file header). -/
def srvReqCtx (ctx : GoInterfaceOk) : IProp GF := iprop(□ srvReqCtxRaw ctx)

instance srvReqCtx_persistent (ctx : GoInterfaceOk) : Persistent (srvReqCtx (GF := GF) ctx) := by
  unfold srvReqCtx; infer_instance

/-- **`r.Context()` of a request the server handed a handler** (`reqAt`): a non-`nil` context, the
request's (`srvReqCtx`). Go: `if r.ctx != nil { return r.ctx }; return context.Background()`
(go1.27.3 `net/http/request.go:357-362`); it only reads `r.ctx`, which nothing writes once the server
has handed the request over (`WithContext` and `Clone` return a copy). -/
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
