/-
**Witnesses of net/http's client-side axioms that produce no error, consistency-only** (etcd-grove#94 pinH H1v,
2026-12-16). Each `<axiom>_witness` is the axiom's statement (`Axioms.lean`) with the literal record of the sealed
predicates `httpPredsLit` read as `httpPredsInterp` (`InterpAll.lean`) and each trusted body `X.impl` replaced by a
closed model body below (the pin gate's rule G-6, `etc/PinCheck.lean`, "Witnesses"). Untrusted: nothing here enters
the trust base; never run.

Under the shared reading (`Interp.lean`: no dial ever succeeds, so `RoundTrip` never returns a response) a client
response's body predicates `respReaderOpq`, `respCloserRaw` and `respReadAnyRaw` read `False`, so the consumers of a
response body (`respRead`, `RespClose`, `RespCloseAny`, `respReadAny_of`, `ReadAll_any`) hold vacuously, whatever the
bodies do; the models are still go1.27.3 behaviours of the methods they stand for (each docstring). `reqURL_okP` holds
by the reading of `reqRestRaw` (the request, whole and persistent, with a URL).

`NewRequest_implOk` and `WithContext_implOk` allocate an `*http.Request` (a translated struct type since 2026-12-16,
`Code/net/http.toml`), `CloseIdleConnections_implOk` (restated 2026-12-16 over `transportOk`, coordinator-E 7782600396;
its old statement proved `False`, `/shared/tmp/ps2/pinH/cli/ScratchCICFalse.lean`) returns.
-/
module

public import Proof.net.http.AxiomsCore
public import Proof.net.http.InterpAll

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI Iris.ProofMode

section models
variable [GooseExts] [GoGlobalContext]

/-- The model of a client response body's `Read` (each of `noBody`, `*body`, `*bodyEOFSignal`, `*gzipReader`,
`*cancelTimerBody`): `return 0, io.EOF`. A go1.27.3 behaviour of each: `noBody.Read` always (`http.go:194`); `*body`'s
on a nil body (`transfer.go:847-849`) and once its source is at EOF; `*bodyEOFSignal`'s once a read returned `io.EOF`
(its sticky `rerr`, `transport.go:3257-3258`); `*gzipReader`'s and `*cancelTimerBody`'s pass on their source's
(`transport.go:3401-3408`, `client.go:997-1003`), at its end. -/
def readEOFModel : val :=
  LamV "b" (Lam "p"
    (Pair (Val #(W64 0))
      (App (Val (GoInstruction (GoLoad go.error)))
        (App (Val (GoInstruction (GlobalVarAddr _root_.Perennial.io.EOF))) (Val #())))))

/-- The model of a client response body's `Close` (`*body`, `*bodyEOFSignal`, `*gzipReader`, `*cancelTimerBody`;
`noBody.Close` is translated, kept): `return nil`. A go1.27.3 behaviour of each: `*body`'s on a nil or closed body
(`transfer.go:1003-1011`), `*bodyEOFSignal`'s once closed (`transport.go:3273-3278`), `*gzipReader`'s and
`*cancelTimerBody`'s return their wrapped body's `Close` (`transport.go:3411-3414`, `client.go:1011-1014`), `nil` on a
closed one. -/
def closeNilModel : val :=
  LamV "b" (Lam BAnon (Val #GoInterface.nil))

/-- The model of `(*Transport).CloseIdleConnections`: it returns. A go1.27.3 behaviour: `transport.go:949-990` takes
the transport's own locks, closes the idle connections it holds and returns nothing; on a transport that never
dialled (the reading: no dial succeeds) there are none. -/
def closeIdleModel : val := LamV "t" (Lam BAnon (Val #()))

/-- The model of `http.NewRequest(method, url, body)`: a fresh `*Request` with `Method`, `URL`, `Proto`, `ProtoMajor`,
`ProtoMinor` and `Header` set, and no error: go1.27.3 `request.go:917-925`'s `req := &Request{ctx, Method: method,
URL: u, Proto: "HTTP/1.1", ProtoMajor: 1, ProtoMinor: 1, Header: make(Header), Body: rc, Host: u.Host}` (with
`NewRequest`'s `ctx = context.Background()`, `request.go:868-870`), as a fresh allocation followed by field stores.
**Where it differs from Go**: the `URL` it stores is a fresh zero `url.URL`, not `url.Parse(url)`'s (the model would
need `isPkgInit net/url`, which the axiom does not give), and it leaves `ctx`, `Body`, `GetBody`, `ContentLength` and
`Host` zero. Nothing the reading lets a client see reads them: the axiom's post exposes the `Header` field and map
(`reqOwnP`) and the reading's `reqRestRaw` only that some `url.URL` is at the `URL` field; the rest is read only by
`RoundTrip` (and `WithContext`'s copy), which fails before reading it. -/
def newRequestModel : val :=
  LamV "method" (Lam "url" (Lam "body"
    (Let "req" (App (Val (GoInstruction (GoAlloc _root_.Perennial.net.http.Request.ty)))
        (App (Val (GoInstruction (GoZeroVal _root_.Perennial.net.http.Request.ty))) (Val #())))
    (Let "u" (App (Val (GoInstruction (GoAlloc _root_.Perennial.net.url.URL.ty)))
        (App (Val (GoInstruction (GoZeroVal _root_.Perennial.net.url.URL.ty))) (Val #())))
    (Let "h" (App (App (Val (GoInstruction (FuncResolve go.make1 [_root_.Perennial.net.http.Header.ty]))) (Val #()))
        (Val #()))
    (Seq (App (Val (GoInstruction (GoStore go.string)))
        (Pair (App (Val (GoInstruction (StructFieldRef _root_.Perennial.net.http.Request.ty go!"Method"))) (Var "req"))
          (Var "method")))
    (Seq (App (Val (GoInstruction (GoStore (go.GoType.PointerType _root_.Perennial.net.url.URL.ty))))
        (Pair (App (Val (GoInstruction (StructFieldRef _root_.Perennial.net.http.Request.ty go!"URL"))) (Var "req"))
          (Var "u")))
    (Seq (App (Val (GoInstruction (GoStore go.string)))
        (Pair (App (Val (GoInstruction (StructFieldRef _root_.Perennial.net.http.Request.ty go!"Proto"))) (Var "req"))
          (Val #go!"HTTP/1.1")))
    (Seq (App (Val (GoInstruction (GoStore go.int)))
        (Pair (App (Val (GoInstruction (StructFieldRef _root_.Perennial.net.http.Request.ty go!"ProtoMajor")))
          (Var "req")) (Val #(W64 1))))
    (Seq (App (Val (GoInstruction (GoStore go.int)))
        (Pair (App (Val (GoInstruction (StructFieldRef _root_.Perennial.net.http.Request.ty go!"ProtoMinor")))
          (Var "req")) (Val #(W64 1))))
    (Seq (App (Val (GoInstruction (GoStore _root_.Perennial.net.http.Header.ty)))
        (Pair (App (Val (GoInstruction (StructFieldRef _root_.Perennial.net.http.Request.ty go!"Header"))) (Var "req"))
          (Var "h")))
      (Pair (Var "req") (Val #GoInterface.nil)))))))))))))

/-- The model of `(*Request).WithContext(ctx)` on a non-nil `ctx`: its body, go1.27.3 `request.go:373-381`:
`r2 := new(Request); *r2 = *r; r2.ctx = ctx; return r2` (the `ctx == nil` panic, `request.go:374-376`, is dead: the
axiom's `ctx` is an `ok` interface). -/
def withContextModel : val :=
  LamV "r" (Lam "ctx"
    (Let "r2" (App (Val (GoInstruction (GoAlloc _root_.Perennial.net.http.Request.ty)))
        (App (Val (GoInstruction (GoZeroVal _root_.Perennial.net.http.Request.ty))) (Val #())))
    (Seq (App (Val (GoInstruction (GoStore _root_.Perennial.net.http.Request.ty)))
        (Pair (Var "r2") (App (Val (GoInstruction (GoLoad _root_.Perennial.net.http.Request.ty))) (Var "r"))))
    (Seq (App (Val (GoInstruction (GoStore _root_.Perennial.context.Context.ty)))
        (Pair (App (Val (GoInstruction (StructFieldRef _root_.Perennial.net.http.Request.ty go!"ctx"))) (Var "r2"))
          (Var "ctx")))
      (Var "r2")))))

end models

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! The response-side predicates under the reading: never inhabited. -/

theorem respReaderP_interp_false (H : HttpNet GF) (rd : GoInterface) (R : HReq) (γk : GName) (st : w64)
    (r : List w8) : respReaderP (httpPredsInterp : HttpPreds GF) H rd R γk st r ⊢ False := by
  show iprop(respReaderOpq.interp H rd R γk st r ∗ ⌜cliBodyTy rd⌝) ⊢ False
  unfold respReaderOpq.interp
  iintro ⟨Hf, -⟩
  iexact Hf

theorem respCloserP_interp_false (rd : GoInterface) :
    respCloserP (httpPredsInterp : HttpPreds GF) rd ⊢ False := by
  show iprop(□ respCloserRaw.interp rd ∗ ⌜cliBodyTy rd⌝) ⊢ False
  unfold respCloserRaw.interp
  iintro ⟨#Hf, -⟩
  iexact Hf

theorem respReadAnyP_interp_false (rd : GoInterface) :
    respReadAnyP (httpPredsInterp : HttpPreds GF) rd ⊢ False := by
  show iprop(□ respReadAnyRaw.interp rd) ⊢ False
  unfold respReadAnyRaw.interp
  iintro #Hf
  iexact Hf

/-- `respRead_implOk`'s witness: vacuous (`respReaderP_interp_false`); every body's `Read` is `readEOFModel`. -/
theorem respRead_implOk_witness [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) :
    respRead_implSpecP readEOFModel readEOFModel readEOFModel readEOFModel readEOFModel
      (httpPredsInterp : HttpPreds GF) H := by
  unfold respRead_implSpecP
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro rd ri R γk st r p xs eof _ _
    wp_start as ⟨Hr, -, -⟩
    iexfalso
    iapply respReaderP_interp_false
    iexact Hr

/-- `respReadAny_of_okP`'s witness: vacuous (`respReaderP_interp_false`). -/
theorem respReadAny_of_okP_witness (H : HttpNet GF) :
    respReadAny_of_specP (httpPredsInterp : HttpPreds GF) H := by
  intro rd R γk st r
  iintro Hr
  iexfalso
  iapply respReaderP_interp_false
  iexact Hr

/-- `ReadAll_any_okP`'s witness: vacuous (`respReadAnyP_interp_false`). -/
theorem ReadAll_any_okP_witness [_root_.Perennial.io.Assumptions] :
    ReadAll_any_specP (httpPredsInterp : HttpPreds GF) := by
  intro rd
  wp_start as Hr
  iexfalso
  iapply respReadAnyP_interp_false
  iexact Hr

/-- `RespClose_implOk`'s witness: vacuous (`respReaderP_interp_false`); `noBody.Close` is the translated body, the
others `closeNilModel`. -/
theorem RespClose_implOk_witness [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) :
    RespClose_implSpecP _root_.Perennial.net.http.noBody.Close.impl closeNilModel closeNilModel closeNilModel
      closeNilModel (httpPredsInterp : HttpPreds GF) H := by
  unfold RespClose_implSpecP
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro rd ri R γk st r _ _
    wp_start as Hr
    iexfalso
    iapply respReaderP_interp_false
    iexact Hr

/-- `RespCloseAny_implOk`'s witness: vacuous (`respCloserP_interp_false`); `noBody.Close` is the translated body, the
others `closeNilModel`. -/
theorem RespCloseAny_implOk_witness [_root_.Perennial.net.http.Assumptions] :
    RespCloseAny_implSpecP _root_.Perennial.net.http.noBody.Close.impl closeNilModel closeNilModel closeNilModel
      closeNilModel (httpPredsInterp : HttpPreds GF) := by
  unfold RespCloseAny_implSpecP
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro rd ri _ _
    wp_start as Hr
    iexfalso
    iapply respCloserP_interp_false
    iexact Hr

/-- A read-only request's `URL` field. -/
theorem req_URL_field (r : Loc) (v : _root_.Perennial.net.http.Request) :
    (r ↦□ v : IProp GF) ⊢ reqF go!"URL" r ↦□ v.URL' := by
  iintro #H
  iStructNamed H
  iexact URL

/-- A read-only request's `Header` field. -/
theorem req_Header_field (r : Loc) (v : _root_.Perennial.net.http.Request) :
    (r ↦□ v : IProp GF) ⊢ reqF go!"Header" r ↦□ v.Header' := by
  iintro #H
  iStructNamed H
  iexact Header

/-- A points-to made read-only. -/
theorem typedPointsto_persist' {V : Type} [TypedPointsto (GF := GF) V] (l : Loc) (v : V) (dq : DFrac) :
    typedPointsto (GF := GF) l v dq ⊢ |==> l ↦□ v :=
  (typedPointsto_dfractional (GF := GF) l v).dfractional_persist dq

/-- `reqURL_okP`'s witness: `reqRestRaw.interp` is the request, read-only, and its URL (`Interp.lean`), which give
the `URL` field and its `*url.URL`. -/
theorem reqURL_okP_witness : reqURL_specP (httpPredsInterp : HttpPreds GF) := by
  intro r R
  show reqRestRaw.interp r R.meth R.host R.path R.body ⊢ reqRestRaw.interp r R.meth R.host R.path R.body ∗
    ∃ (up : Loc) (u : _root_.Perennial.net.url.URL), reqF go!"URL" r ↦□ up ∗ up ↦□ u
  unfold reqRestRaw.interp
  iintro ⟨%v, %u, #H1, #H2⟩
  isplitr
  · iexists v, u
    isplitr
    · iexact H1
    · iexact H2
  · iexists v.URL', u
    isplitr
    · iapply req_URL_field
      iexact H1
    · iexact H2

/-- **`CloseIdleConnections_implOk` under the reading**, of `closeIdleModel`: it returns. -/
theorem CloseIdleConnections_implOk_witness [_root_.Perennial.net.http.Assumptions] :
    CloseIdleConnections_implSpecP closeIdleModel (httpPredsInterp : HttpPreds GF) := by
  intro tr
  iintro #_ %Φ !> - HΦ
  unfold closeIdleModel
  wp_auto
  iapply HΦ
  itrivial

/-- **`NewRequest_implOk` under the reading**, of `newRequestModel`. -/
theorem NewRequest_implOk_witness [_root_.Perennial.net.http.Assumptions] :
    NewRequest_implSpecP newRequestModel (httpPredsInterp : HttpPreds GF) := by
  intro meth u body K host path _ _ _ _
  iintro %Φ !> - HΦ
  unfold newRequestModel
  iapply wp_fupd
  wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := GoSlice) go.string (go.GoType.SliceType go.string)) as %hm Hhm
  try wp_auto
  imod typedPointsto_persist' $$ req with #Hreq
  imod typedPointsto_persist' $$ u with #Hu
  ihave #Hhf := req_Header_field _ _ $$ Hreq
  imodintro
  iapply HΦ
  isplitl
  · iunfold reqOwnP
    iexists hm
    isplitr
    · iexact Hhf
    isplitl [Hhm]
    · unfold hdrOwn hdrMap
      iexists ∅
      iframe Hhm
      isplitr
      · iintro !> %k %sl %Hk
        simp at Hk
      · ipureintro; intro k _; rfl
    isplitr
    · dsimp only [reqRestP, reqRestRaw.interp]
      iexists _, _
      isplitr
      · iexact Hreq
      · iexact Hu
    · ipureintro; exact hdrsCanon_nil
  · cases K <;> simp only [reqStreamP] <;> (try itrivial)
    dsimp only [reqStreamRaw.interp]
    itrivial

/-- **`WithContext_implOk` under the reading**, of `withContextModel` (Go's body). -/
theorem WithContext_implOk_witness [_root_.Perennial.net.http.Assumptions] :
    WithContext_implSpecP withContextModel (httpPredsInterp : HttpPreds GF) := by
  intro r R K ctx
  iintro %Φ !> ⟨Hown, Hstr⟩ HΦ
  iunfold reqOwnP at Hown
  icases Hown with ⟨%hm, #Hhf, Hhdr, Hrest, %Hcanon⟩
  iunfold reqRestP at Hrest
  ihave ⟨%v, %u, #Hr, #Hu⟩ := (show reqRestRaw.interp r R.meth R.host R.path R.body ⊢
    iprop(∃ (v : _root_.Perennial.net.http.Request) (u : _root_.Perennial.net.url.URL), r ↦□ v ∗ v.URL' ↦□ u)
    from .rfl) $$ Hrest
  ihave #Hhf' := req_Header_field r v $$ Hr
  icombine Hhf Hhf' gives %Heq
  unfold withContextModel
  iapply wp_fupd
  wp_auto
  -- The copy is fresh. Expose only its Cancel cell for writing, keeping
  -- the other fields for the one-shot return of the read-only request.
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ r2
  iStructNamedPrefix r2 "c"
  ipersist cHeader
  imodintro
  iapply HΦ
  isplitl [Hstr]
  · cases K <;> simp only [reqStreamP] <;> (try itrivial)
    dsimp only [reqStreamRaw.interp]
    itrivial
  isplitr
  · dsimp only [reqCtxP, reqCtxRaw.interp]
    iintro !>
    itrivial
  iexists hm, v.Cancel'
  isplitr
  · rw [Heq]
    iexact cHeader
  iframe Hhdr
  isplitr
  · ipureintro; exact Hcanon
  isplitl [cCancel]
  · iexact cCancel
  iintro %ch Hch -
  -- The interpretation accepts any returned channel. The URL witness
  -- remains valid because WithContext shallow-copies the URL pointer.
  ipersist Hch
  ipersist cMethod
  ipersist cURL
  ipersist cProto
  ipersist cProtoMajor
  ipersist cProtoMinor
  ipersist cBody
  ipersist cGetBody
  ipersist cContentLength
  ipersist cTransferEncoding
  ipersist cClose
  ipersist cHost
  ipersist cForm
  ipersist cPostForm
  ipersist cMultipartForm
  ipersist cTrailer
  ipersist cRemoteAddr
  ipersist cRequestURI
  ipersist cTLS
  ipersist cResponse
  ipersist cPattern
  ipersist cctx
  ipersist cpat
  ipersist cmatches'
  ipersist cotherValues
  imodintro
  dsimp only [reqRestP, reqRestRaw.interp]
  iexists { v with ctx' := GoInterface.ok ctx, Cancel' := ch }, u
  isplitr
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe #
  · iexact Hu

end witnesses

end http
end EtcdGrove
end Perennial
