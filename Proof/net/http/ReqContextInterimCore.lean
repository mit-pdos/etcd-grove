/-
**A server request's context is a context** (lease timing S5 stage B, 2026-12-07, ledger; interim, a step
axiom): `r.Context()` of a request net/http's server hands a handler returns a context Perennial's `context`
models (`context.isContext`), beside `ReqContext_ok`'s `srvReqCtx`. First used by etcd's peer lease handler,
which passes `r.Context()` to the server's `leaseRenewAsPrimary`/`leaseTimeToLiveAsPrimary`, whose specs take
`context.isContext` of it (`leaseCtx false`). Interim: it goes once net/http's server context is modeled (the
request's `ctx` field set by the server's `readRequest`) and `Request.Context` is proved over it.
-/
module

public import Proof.net.http.ReqContext
public import Proof.net.http.Preds
public import Perennial.Proof.context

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

/-- `k` is not one of the keys net/http's server sets (`ServerContextKey`, `LocalAddrContextKey`, both
`*http.contextKey`), nor a `*int` (the `context` package's own `&cancelCtxKey`). -/
def notSrvCtxKey (k : GoInterface) : Prop :=
  context.notIntPtrKey k ∧ ∀ ki : GoInterfaceOk, k = GoInterface.ok ki →
    ki.ty ≠ go.GoType.PointerType _root_.Perennial.net.http.contextKey.ty

/-- A server request's context holds no value of the program's (persistent). -/
def srvReqCtxVals (ctx : GoInterfaceOk) : IProp GF :=
  iprop(□ ∀ k : GoInterface, ⌜notSrvCtxKey k⌝ -∗ context.ctxValue ctx k (· = GoInterface.nil))

instance srvReqCtxVals_persistent (ctx : GoInterfaceOk) : Persistent (srvReqCtxVals (GF := GF) ctx) := by
  unfold srvReqCtxVals; infer_instance

/-- **`ctx` is a server request's context, and a context** (persistent): `srvReqCtx ctx`, a `*cancelCtx`
(etcd-grove#94 N2b, 2026-12-15: HTTP/1's `context.WithCancel` at go1.27.3 `server.go:1089`, HTTP/2's at
`internal/http2/server.go:2087`; `context/context.go:274-281`), whose methods `context.Assumptions` pin to their
translated bodies, `context.isContext ctx cd` at some description `cd`, and (#102 item 9 T5, 2026-12-22) nothing at
any key but net/http's own (`srvReqCtxVals`). -/
def srvReqCtxOk (ctx : GoInterfaceOk) : IProp GF :=
  iprop(srvReqCtx ctx ∗ ⌜ctx.ty = go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty⌝ ∗
    (∃ cd : context.ContextDesc (IProp GF), context.isContext ctx cd) ∗ srvReqCtxVals ctx)

instance srvReqCtxOk_persistent (ctx : GoInterfaceOk) : Persistent (srvReqCtxOk (GF := GF) ctx) := by
  unfold srvReqCtxOk; infer_instance

/-- **`r.Context()` of a request the server handed a handler is a context** (`ReqContext_spec`'s step, its
post `srvReqCtxOk`). Only of a server-handed request: `reqAt` carries `srvHanded r`, which only the serve
boundary gives a handler (#90 D.1, 2026-12-08); never of a request the program allocated, whose context
(`Background()`, a `WithContext` argument) the program chose. -/
def ReqContextCtx_spec : Prop :=
  ∀ (r : Loc) (R : HReq) (rd : GoInterface),
    ⊢ {{ reqAt (GF := GF) r R rd }}
        (App (Val (r @!! go.GoType.PointerType _root_.Perennial.net.http.Request.ty @!! go!"Context"))
          (Val #()))
      {{ (ctx : GoInterfaceOk), RET #(GoInterface.ok ctx); srvReqCtxOk ctx }}

/-- `ReqContextCtx_spec` of the body `impl` in place of the method's entry (etcd-grove#94 N2). -/
def ReqContextCtx_implSpec (impl : val) : Prop :=
  ∀ (r : Loc) (R : HReq) (rd : GoInterface),
    ⊢ {{ reqAt (GF := GF) r R rd }}
        (App (App (Val impl) (Val #r)) (Val #()))
      {{ (ctx : GoInterfaceOk), RET #(GoInterface.ok ctx); srvReqCtxOk ctx }}

/-- `srvReqCtxOk` over the predicates `Q` (etcd-grove#94 pinH H0, `Preds.lean`). -/
def srvReqCtxOkP (Q : HttpPreds GF) (ctx : GoInterfaceOk) : IProp GF :=
  iprop(srvReqCtxP Q ctx ∗ ⌜ctx.ty = go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty⌝ ∗
    (∃ cd : context.ContextDesc (IProp GF), context.isContext ctx cd) ∗ srvReqCtxVals ctx)

/-- `ReqContextCtx_implSpec` over the predicates `Q` (etcd-grove#94 pinH H0, `Preds.lean`). -/
def ReqContextCtx_implSpecP (impl : val) (Q : HttpPreds GF) : Prop :=
  ∀ (r : Loc) (R : HReq) (rd : GoInterface),
    ⊢ {{ reqAtP Q r R rd }}
        (App (App (Val impl) (Val #r)) (Val #()))
      {{ (ctx : GoInterfaceOk), RET #(GoInterface.ok ctx); srvReqCtxOkP Q ctx }}

/-- `Request.Context`, interim (see the file header). Go (go1.27.3): `Context` returns `r.ctx` if non-`nil`,
else `context.Background()` (`net/http/request.go:357-362`); for a request the server hands a handler, `r.ctx`
is set by `conn.readRequest` (`server.go:1089`: `ctx, cancelCtx := context.WithCancel(ctx)`), a `*cancelCtx`
child of the connection's context, itself a cancel child of value contexts over the server's `BaseContext`
(`context.Background()` by default, `server.go:3427-3440`, `3472`): every one a context of the standard
library, which Perennial's `context` model covers (`isContext`: `Deadline`, `Done`, `Err`, `Value` at
`&cancelCtxKey`). Of a request the program allocated it would not be (a `WithContext` of the program's own
context), hence `reqAt`'s `srvHanded r` (#90 D.1).
(#102 item 9 T5, 2026-12-22) Its values: `reqAt` comes only of `http.Serve`, whose `&Server{Handler: handler}`
(`server.go:3036`) has no `BaseContext` or `ConnContext`, so the chain is `Background()` (`:3562`),
`WithValue(ServerContextKey, s)` (`:3572`), `WithValue(LocalAddrContextKey, addr)` (`:1953`) and two `WithCancel`s
(`:2050`, `:1089`); both keys are `*contextKey` (`:245`, `:251`), so at a key of any other type `Value` answers
`Background()`'s `nil`. Checked at go1.27.3 by `TestValuesHTTP1`, `TestValuesHTTP2` and the control
`TestValuesServerKeys` (`examples/axiomcx/reqctx/reqctx_test.go`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`), so that
the statement names each opaque it speaks of (pin gate G-6); the old statement is the theorem `ReqContext_implOk_lit`. -/
axiom ReqContext_implOk [_root_.Perennial.net.http.Assumptions] [_root_.Perennial.context.Assumptions] :
    ReqContextCtx_implSpecP _root_.Perennial.net.http.Request.Context.impl (httpPredsLit : HttpPreds GF)

/-- `ReqContext_implOk`'s old statement, `ReqContextCtx_implSpec` of the body, from the axiom at the literal record
(`rfl`). -/
theorem ReqContext_implOk_lit [_root_.Perennial.net.http.Assumptions] [_root_.Perennial.context.Assumptions] :
    ReqContextCtx_implSpec (GF := GF) _root_.Perennial.net.http.Request.Context.impl :=
  ReqContext_implOk

/-- `ReqContextCtx_spec` from `ReqContext_implOk`, on the body net/http's `Assumptions` pin the method to
(etcd-grove#94 N2, 2026-12-15; until then this was the axiom, naming the method table's entry). -/
theorem ReqContext_isContext_interim [_root_.Perennial.context.Assumptions]
    [package_sem : _root_.Perennial.net.http.Assumptions] :
    ReqContextCtx_spec (GF := GF) := by
  intro r R rd
  wp_start as Hpre
  wp_apply (ReqContext_implOk_lit r R rd) $$ [$Hpre]
  iexact HΦ

end defs

end http
end EtcdGrove
end Perennial
