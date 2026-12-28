/-
**The witnesses of net/http's server-side axioms, consistency-only** (etcd-grove#94 pinH H1v, 2026-12-16; the
reading: `Interp.lean`). For each axiom `X_implOk` of the server side (`Axioms.lean`, `ReqContextInterim.lean`),
`X_implOk_witness` is its statement with the predicate record `httpPredsLit` read as `httpPredsInterp`
(`InterpAll.lean`: each sealed predicate `c` as `c.interp`) and each `opaque` body `X.impl` replaced by a closed
model, a behaviour of go1.27.3's code cited in its docstring (pin gate G-6, `etc/PinCheck.lean`, "Witnesses").
Untrusted: nothing here enters the trust base.

Under the reading no server accepts a connection: `Serve` returns an `Accept` error (`serverServeModel`), so
no handler ever gets a response writer, a request body or a request the server handed over. The writer's and
body's methods and `Request.Context` are therefore witnessed vacuously (their preconditions read `False`), and so
are the handler claims of `mux_handlerOk_okP` (and of `probing.NewHandler.implOk`, `NewHandlerWit.lean`), whose
handler triples assume a `reqAt`, which holds `srvHanded` (read `False`). `NewServeMux`, `Handle` and
`HandleFunc` are witnessed over `muxOwn.interp` (`True`). The models are models only (never trusted, never run).
-/
module

public import Proof.net.http.AxiomsCore
public import Proof.net.http.ReqContextInterimCore
public import Proof.net.http.InterpAll

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI Iris.ProofMode

/-! ### The models (go1.27.3) -/

section models
variable [GooseExts] [GoGlobalContext]

/-- `errors.New(s)` (go1.27.3 `errors/errors.go:61-63`, `return &errorString{text}`), inlined: net/http's error
variables (`ErrHijacked`, ...) are such values, but their declarations are skipped in this translation
(`Code/net/http.toml`), so a model allocates its own, equal to Go's but for the pointer. -/
def errNewE (s : GoString) : Expr :=
  App (Val (GoInstruction (Convert (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) go.error)))
    (App (Val (GoInstruction (GoAlloc _root_.Perennial.errors.errorString.ty)))
      (App (Val (GoInstruction (CompositeLiteral _root_.Perennial.errors.errorString.ty)))
        (LiteralValue [KeyedElement none (ElementExpression go.string (Val #s))])))

/-- **`(*http.Server).Serve(l)`'s model**: the error it returns when the first `Accept` of a listener fails for good:
go1.27.3 `server.go:3529`, whose loop calls `l.Accept()` and returns an error that is not temporary. A listener that meets the
contract may return any error `netErrOk` allows, here one like `errors.New("use of closed network connection")`. (Until
2026-12-24 `http.Serve`'s model, which built the closed `*net.TCPListener`'s own `*OpError`.) -/
def serverServeModel : val :=
  LamV "srv" (Lam "l" (errNewE go!"use of closed network connection"))

/-- **`(*response).Write`'s model**: `(0, ErrHijacked)`, as on a hijacked connection. go1.27.3: `Write` calls
`w.write` (`server.go:1670-1672`), which returns `0, ErrHijacked` once `w.conn.hijacked()` (`server.go:1680-1686`;
the log line it may print is output, not state); `ErrHijacked` is `errors.New("http: connection has been hijacked")`
(`server.go:51`, `errNewE`). -/
def respWriteModel : val :=
  LamV "w" (Lam "data" (Pair (Val #(W64 0)) (errNewE go!"http: connection has been hijacked")))

/-- **`(*response).WriteHeader`'s model**: it returns, as on a hijacked connection (go1.27.3 `server.go:1202-1206`:
`if w.conn.hijacked() { ...logf...; return }`; the log line is output, not state). -/
def respWriteHeaderModel : val := LamV "w" (Lam "code" (Val #()))

/-- **`(*response).Header`'s model**: `w.calledHeader = true; return w.handlerHeader`, its body when the header has
not been logically written (go1.27.3 `server.go:1144-1152`: the clone branch needs `w.wroteHeader`). -/
def respHeaderModel : val :=
  LamV "w" (Lam BAnon
    (Seq (App (Val (GoInstruction (GoStore go.bool)))
        (Pair (App (Val (GoInstruction (StructFieldRef _root_.Perennial.net.http.response.ty go!"calledHeader")))
          (Var "w")) (Val #true)))
      (App (Val (GoInstruction (GoLoad _root_.Perennial.net.http.Header.ty)))
        (App (Val (GoInstruction (StructFieldRef _root_.Perennial.net.http.response.ty go!"handlerHeader")))
          (Var "w")))))

/-- **`(*response).Flush`'s model**: it returns. go1.27.3: `Flush` calls `w.FlushError()` and drops its error
(`server.go:1776-1791`): with the header written, it flushes the writer's buffers into the connection (`w.w.Flush()`,
`w.cw.flush()`), state of the `*response` and its connection that no model here reads. -/
def respFlushModel : val := LamV "w" (Lam BAnon (Val #()))

/-- **`(*response).SetReadDeadline`'s model** (2026-12-28): it returns `nil` (go1.27.3 `server.go:501`: the connection's
deadline is state no model here reads). -/
def respSetReadDeadlineModel : val := LamV "w" (Lam "deadline" (Val #interface.nil))

/-- **`http.Error(w, error, code)`'s model**: its body (go1.27.3 `server.go:2373-2390`): `h := w.Header()`,
`h.Del("Content-Length")`, `h.Set("Content-Type", "text/plain; charset=utf-8")`,
`h.Set("X-Content-Type-Options", "nosniff")`, `w.WriteHeader(code)`, `fmt.Fprintln(w, error)`. -/
def errorModel : val :=
  LamV "w" (Lam "error" (Lam "code"
    (Let "h" (App (App (Val (GoInstruction (MethodResolve _root_.Perennial.net.http.ResponseWriter.ty go!"Header")))
        (Var "w")) (Val #()))
    (Seq (App (App (Val (GoInstruction (MethodResolve _root_.Perennial.net.http.Header.ty go!"Del"))) (Var "h"))
        (Val #(go!"Content-Length")))
    (Seq (App (App (App (Val (GoInstruction (MethodResolve _root_.Perennial.net.http.Header.ty go!"Set")))
        (Var "h")) (Val #(go!"Content-Type"))) (Val #(go!"text/plain; charset=utf-8")))
    (Seq (App (App (App (Val (GoInstruction (MethodResolve _root_.Perennial.net.http.Header.ty go!"Set")))
        (Var "h")) (Val #(go!"X-Content-Type-Options"))) (Val #(go!"nosniff")))
    (Seq (App (App (Val (GoInstruction (MethodResolve _root_.Perennial.net.http.ResponseWriter.ty go!"WriteHeader")))
        (Var "w")) (Var "code"))
    (Seq (App (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.fmt.Fprintln []))) (Val #()))
        (App (Val (GoInstruction (Convert _root_.Perennial.net.http.ResponseWriter.ty _root_.Perennial.io.Writer.ty)))
          (Var "w")))
        (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType go.any))))
          (LiteralValue [KeyedElement (some (KeyInteger 0)) (ElementExpression go.any
            (App (Val (GoInstruction (Convert go.string go.any))) (Var "error")))])))
      (Val #())))))))))

/-- **A server request body's `Close` once closed** (`(*body).Close`, `(*expectContinueReader).Close`): `nil`.
go1.27.3: `(*body).Close` returns `nil` if `b.closed` (`transfer.go:1003-1011`); `(*expectContinueReader).Close`
returns `nil` if it was closed (`server.go:1011-1017`, `ecr.closed.Swap(true)`). -/
def bodyCloseModel : val := LamV "b" (Lam BAnon (Val #GoInterface.nil))

/-- **`(*Request).Context`'s model**: its body (go1.27.3 `request.go:357-362`): `r.ctx` if not `nil`, else
`context.Background()`. -/
def reqContextModel : val :=
  LamV "r" (Lam BAnon
    (Let "c" (App (Val (GoInstruction (GoLoad _root_.Perennial.context.Context.ty)))
        (App (Val (GoInstruction (StructFieldRef _root_.Perennial.net.http.Request.ty go!"ctx"))) (Var "r")))
    (If (App (Val (GoInstruction (Convert go.untypedBool go.bool)))
          (App (Val (GoInstruction (GoUnOp GoNot go.bool)))
            (App (Val (GoInstruction (GoOp GoEquals _root_.Perennial.context.Context.ty)))
              (Pair (Var "c") (App (Val (GoInstruction (Convert go.untypedNil _root_.Perennial.context.Context.ty)))
                (Val UntypedNil))))))
      (Var "c")
      (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.context.Background []))) (Val #())) (Val #())))))

/-- **`http.NewServeMux()`'s model**: a fresh address. Go's body is `return &ServeMux{}` (go1.27.3
`server.go:2655-2657`), the address of a fresh zero `ServeMux`; this translation keeps `ServeMux`'s representation
opaque (`ServeMux.underlying`, its typed points-to a `sorry -- axiomatized type`, `GeneratedProof/net/http/chunk2.lean`),
so no proof can allocate one (`GoAlloc ServeMux.ty`) without that `sorry`. The model allocates a fresh heap cell
(`Alloc`) instead: like Go's, a fresh address, distinct from every other, whose contents no model reads (`Handle`'s,
`HandleFunc`'s; `ServeHTTP` is reached on no request in this reading). -/
def newServeMuxModel : val :=
  LamV BAnon (Alloc (Val #()))

/-- **`(*ServeMux).Handle`'s and `HandleFunc`'s model**: they return. go1.27.3 (`server.go:2934-2953`): each
registers the pattern in the mux's routing tree (`mux.register`), state that only `(*ServeMux).ServeHTTP` reads, on a
request the server hands it (none in this reading, `srvHandedRaw.interp`); it panics only on a pattern or handler the
axioms' premises exclude. -/
def muxHandleModel : val := LamV "mux" (Lam "pattern" (Lam "handler" (Val #())))

/-- **`(*response).requestTooLarge`'s model**: `w.closeAfterReply = true; w.requestBodyLimitHit = true`, its body when
the header has been written (go1.27.3 `server.go:566-572`: the `Connection: close` branch needs `!w.wroteHeader`). -/
def requestTooLargeModel : val :=
  LamV "w" (Lam BAnon
    (Seq (App (Val (GoInstruction (GoStore go.bool)))
        (Pair (App (Val (GoInstruction (StructFieldRef _root_.Perennial.net.http.response.ty go!"closeAfterReply")))
          (Var "w")) (Val #true)))
      (App (Val (GoInstruction (GoStore go.bool)))
        (Pair (App (Val (GoInstruction (StructFieldRef _root_.Perennial.net.http.response.ty go!"requestBodyLimitHit")))
          (Var "w")) (Val #true)))))

end models

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! ### The interpreted predicates that read `False` -/

theorem respWriterP_interp_false (H : HttpNet GF) (wr : GoInterface) (a : GoString) (R : HReq) (γk : GName)
    (st : Option w64) (w : List w8) :
    respWriterP (httpPredsInterp : HttpPreds GF) H wr a R γk st w ⊢ False := by
  dsimp only [respWriterP, respWriterOpq.interp]
  iintro ⟨H, -⟩
  iexact H

theorem respHdrsP_interp_false (wr : GoInterface) (hs : List (GoString × GoString)) :
    respHdrsP (httpPredsInterp : HttpPreds GF) wr hs ⊢ False := by
  dsimp only [respHdrsP, respHdrsOpq.interp]
  iintro ⟨H, -⟩
  iexact H

theorem bodyReaderP_interp_false (rd : GoInterface) (R : HReq) (r : List w8) :
    bodyReaderP (httpPredsInterp : HttpPreds GF) rd R r ⊢ False := by
  dsimp only [bodyReaderP, bodyReaderOpq.interp]
  iintro ⟨H, -⟩
  iexact H

theorem bodyFailedP_interp_false (rd : GoInterface) (R : HReq) (r : List w8) :
    bodyFailedP (httpPredsInterp : HttpPreds GF) rd R r ⊢ False := by
  dsimp only [bodyFailedP, bodyFailedOpq.interp]
  iintro ⟨H, -⟩
  iexact H

theorem bodyStreamP_interp_false (rd : GoInterface) (Pre Φ : List w8 → Prop) (r : List w8) :
    bodyStreamP (httpPredsInterp : HttpPreds GF) rd Pre Φ r ⊢ False := by
  dsimp only [bodyStreamP, bodyStreamRawP, bodyStreamOpq.interp]
  iintro ⟨⟨H, -⟩, -⟩
  iexact H

theorem reqAtP_interp_false (r : Loc) (R : HReq) (rd : GoInterface) :
    reqAtP (httpPredsInterp : HttpPreds GF) r R rd ⊢ False := by
  dsimp only [reqAtP, srvHandedP, srvHandedRaw.interp]
  iintro ⟨-, -, -, -, -, -, #H⟩
  iexact H

/-! ### The witnesses -/

variable [package_sem : _root_.Perennial.net.http.Assumptions]

/-- `respWrite_implOk`'s witness (model `respWriteModel`): vacuous, no writer exists. -/
theorem respWrite_implOk_witness (H : HttpNet GF) :
    respWrite_implSpecP respWriteModel (httpPredsInterp : HttpPreds GF) H := by
  intro wr wi a R γk st w b bs dq _ _
  wp_start as ⟨Hw, -⟩
  iexfalso
  iapply respWriterP_interp_false $$ Hw

/-- `respWriteHeader_implOk`'s witness (model `respWriteHeaderModel`): vacuous. -/
theorem respWriteHeader_implOk_witness (H : HttpNet GF) :
    respWriteHeader_implSpecP respWriteHeaderModel (httpPredsInterp : HttpPreds GF) H := by
  intro wr wi a R γk st _ _
  wp_start as ⟨Hw, -⟩
  iexfalso
  iapply respWriterP_interp_false $$ Hw

/-- `RespHeader_implOk`'s witness (model `respHeaderModel`): vacuous, no writer's header exists. -/
theorem RespHeader_implOk_witness :
    RespHeader_implSpecP respHeaderModel (httpPredsInterp : HttpPreds GF) := by
  intro wr wi hs _ _
  wp_start as Hh
  iexfalso
  iapply respHdrsP_interp_false $$ Hh

/-- `requestTooLarge_implOk`'s witness (model `requestTooLargeModel`): vacuous, no writer's header exists. -/
theorem requestTooLarge_implOk_witness :
    requestTooLarge_implSpecP requestTooLargeModel (httpPredsInterp : HttpPreds GF) := by
  intro wr wi hs _ _
  wp_start as Hh
  iexfalso
  iapply respHdrsP_interp_false $$ Hh

/-- `respSetReadDeadline_implOk`'s witness (model `respSetReadDeadlineModel`): vacuous. -/
theorem respSetReadDeadline_implOk_witness (H : HttpNet GF) :
    respSetReadDeadline_implSpecP respSetReadDeadlineModel (httpPredsInterp : HttpPreds GF) H := by
  intro wr wi a R γk st w _ _
  iintro Hw
  iexfalso
  iapply respWriterP_interp_false $$ Hw

/-- `Flush_implOk`'s witness (model `respFlushModel`): vacuous. -/
theorem Flush_implOk_witness (H : HttpNet GF) :
    Flush_implSpecP respFlushModel (httpPredsInterp : HttpPreds GF) H := by
  intro wr wi a R γk st w _ _ _
  wp_start as Hw
  iexfalso
  iapply respWriterP_interp_false $$ Hw

/-- `Error_implOk`'s witness (model `errorModel`): vacuous. -/
theorem Error_implOk_witness (H : HttpNet GF) :
    Error_implSpecP errorModel (httpPredsInterp : HttpPreds GF) H := by
  intro wr a R γk msg code
  wp_start as ⟨Hw, -⟩
  iexfalso
  iapply respWriterP_interp_false $$ Hw

/-- `bodyRead_implOk`'s witness uses the same `readEOFModel` as the client response
reader since both statements mention `*body.Read`. In go1.27.3, once the body has
seen EOF, `readLocked` returns `0, io.EOF` (`transfer.go:847-863`), as does
`noBody.Read` (`http.go:194`). `(*expectContinueReader).Read` delegates to the body
(`server.go:994-1008`). The proof is vacuous as no server request body exists. -/
theorem bodyRead_implOk_witness :
    bodyRead_implSpecP readEOFModel readEOFModel readEOFModel (httpPredsInterp : HttpPreds GF) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro rd ri R r p xs e _ _
    wp_start as ⟨Hb, -⟩
    iexfalso
    iapply bodyReaderP_interp_false $$ Hb

/-- `bodyStreamRead_implOk`'s witness (as `bodyRead_implOk_witness`): vacuous. -/
theorem bodyStreamRead_implOk_witness :
    bodyStreamRead_implSpecP readEOFModel readEOFModel readEOFModel
      (httpPredsInterp : HttpPreds GF) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro rd ri Pre Φs r p xs e _ _
    wp_start as ⟨Hb, -⟩
    iexfalso
    iapply bodyStreamP_interp_false $$ Hb

/-- `ReqBodyClose_implOk`'s witness (models `bodyCloseModel` for `*body` and `*expectContinueReader`; `noBody.Close`
is translated, kept): vacuous. -/
theorem ReqBodyClose_implOk_witness :
    ReqBodyClose_implSpecP bodyCloseModel _root_.Perennial.net.http.noBody.Close.impl bodyCloseModel
      (httpPredsInterp : HttpPreds GF) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro rd ri R r _ _
    wp_start as Hb
    iexfalso
    icases Hb with (Hb | Hb)
    · iapply bodyReaderP_interp_false $$ Hb
    · iapply bodyFailedP_interp_false $$ Hb

/-- `ReqContext_implOk`'s witness (model `reqContextModel`): vacuous, no request the server handed exists. -/
theorem ReqContext_implOk_witness [_root_.Perennial.context.Assumptions] :
    ReqContextCtx_implSpecP reqContextModel (httpPredsInterp : HttpPreds GF) := by
  intro r R rd
  wp_start as Hr
  iexfalso
  iapply reqAtP_interp_false $$ Hr

/-- `NewServeMux_implOk`'s witness (model `newServeMuxModel`): a fresh address, `muxOwn.interp` being `True`. -/
theorem NewServeMux_implOk_witness :
    NewServeMux_implSpecP newServeMuxModel (httpPredsInterp : HttpPreds GF) := by
  unfold NewServeMux_implSpecP
  wp_start
  wp_apply (wp_alloc_untyped _ (by simp)) with %m Hm
  iapply HΦ
  dsimp only [muxOwn.interp]
  itrivial

/-- `Handle_implOk`'s witness (model `muxHandleModel`). -/
theorem Handle_implOk_witness :
    Handle_implSpecP muxHandleModel (httpPredsInterp : HttpPreds GF) := by
  intro m regs pat h
  wp_start
  iapply HΦ
  dsimp only [muxOwn.interp]
  itrivial

/-- `HandleFunc_implOk`'s witness (model `muxHandleModel`). -/
theorem HandleFunc_implOk_witness :
    HandleFunc_implSpecP muxHandleModel (httpPredsInterp : HttpPreds GF) := by
  intro _ m regs pat f
  wp_start
  iapply HΦ
  dsimp only [muxOwn.interp]
  itrivial

/-- `mux_handlerOk_okP`'s witness (no body to model): `handlerOkP`'s triple assumes a `reqAtP`, which reads `False`. -/
theorem mux_handlerOk_okP_witness (H : HttpNet GF) :
    mux_handlerOk_specP (httpPredsInterp : HttpPreds GF) H := by
  intro _ m regs a Rs
  iintro - - - -
  dsimp only [handlerOkP]
  iexists _
  isplitr
  · ipureintro; rfl
  imodintro
  iintro %wi %r %R %γk %rd Hr
  iexfalso
  iapply reqAtP_interp_false $$ Hr

/-- `ServerServe_implOk`'s witness (model `serverServeModel`): it returns the error of a failed `Accept`. -/
theorem ServerServe_implOk_witness [_root_.Perennial.errors.Assumptions] (H : HttpNet GF) :
    ServerServe_implSpecP serverServeModel (httpPredsInterp : HttpPreds GF) H := by
  intro s sv l a Rs
  wp_start as ⟨-, -, -, -, -⟩
  wp_alloc e as He
  wp_auto
  iapply HΦ
  itrivial

end witnesses

end http
end EtcdGrove
end Perennial
