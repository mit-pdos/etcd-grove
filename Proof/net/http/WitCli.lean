/-
**Witnesses of net/http's client-side axioms that produce no error, consistency-only** (etcd-grove#94 pinH H1v,
2026-12-16). Each `<axiom>_witness` is the axiom's statement (`Axioms.lean`) with the literal record of the sealed
predicates `httpPredsLit` read as `httpPredsInterp` (`InterpAll.lean`) and each trusted body `X.impl` replaced by a
closed model body below (the pin gate's rule G-6, `etc/PinCheck.lean`, "Witnesses"). Untrusted: nothing here enters
the trust base; never run.

Under the shared reading (`Interp.lean`: no dial ever succeeds, so `RoundTrip` never returns a response) a client
response's body predicates `respReaderOpq`, `respCloserRaw` and `respReadAnyRaw` read `False`, so the consumers of a
response body (`respRead`, `RespClose`, `RespCloseAny`, `ReadAll_any`) hold vacuously, whatever the
bodies do; the models are still go1.27.3 behaviours of the methods they stand for (each docstring).

`NewRequest_implOk` and `Request.WithContext.wp_proofImplOk` allocate an `*http.Request` (a translated struct type since 2026-12-16,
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
**Where it differs from Go**: the `URL` it stores is a fresh `url.URL` with only the scheme `http`, not `url.Parse(url)`'s (the
model would need `isPkgInit net/url`, which the axiom does not give), and it leaves `ctx`, `Body`, `GetBody`, `ContentLength` and
`Host` zero. Nothing the reading lets a client see reads them: the axiom's post exposes the `Header` field and map
(`reqOwnP`), and of the `URL` field only that a `url.URL` of `urlRenders` is there (`reqRestP`); the rest is read only by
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
    (Seq (App (Val (GoInstruction (GoStore go.string)))
        (Pair (App (Val (GoInstruction (StructFieldRef _root_.Perennial.net.url.URL.ty go!"Scheme"))) (Var "u"))
          (Val #go!"http")))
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
      (Pair (Var "req") (Val #GoInterface.nil))))))))))))))

end models

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! The response-side predicates under the reading: never inhabited. -/

theorem respReaderP_interp_false (H : HttpNet GF) (rd : GoInterface) (R : HReq) (γk : GName) (st : w64)
    (r : List w8) : respReaderP (httpPredsInterp : HttpPreds GF) H rd R γk st r ⊢ False := by
  iintro Hr
  iunfold respReaderP at Hr
  icases Hr with ⟨Hf, -⟩
  iunfold respReaderChoice at Hf
  ihave Hraw := (and_elim_l (PROP := IProp GF)) $$ Hf
  iunfold respReaderOpq.interp at Hraw
  iexact Hraw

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
  intro meth u body K host path _ _ _ hmeth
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
    · unfold reqRestP reqRestOf reqSaysRaw.interp
      isplitr
      · iexists _, _
        isplitr
        · iexact Hreq
        isplitr
        · iexact Hu
        isplitr
        · ipureintro; rfl
        isplitr
        · iintro !>; ipureintro; exact hmeth.symm
        ileft; ipureintro; rfl
      iexists _, _
      isplitr
      · iapply req_URL_field
        iexact Hreq
      isplitr
      · iexact Hu
      ipureintro
      exact ⟨List.cons_ne_nil _ _, rfl, rfl, rfl, rfl⟩
    · ipureintro; exact hdrsCanon_nil
  · unfold reqStreamP reqStreamOf reqSendRaw.interp
    ihave ⟨#Hb, #Hg, #Hn⟩ := req_body_fields _ _ $$ Hreq
    iexists _, _, _
    iframe #

/-- **One fact covers all a request sends** (whatever `reqSaysRaw` and `reqSendRaw` are): `reqOwn` and `reqStream` of a
request give one `reqSaysRaw` of `R`'s method, host, path and body, over one value of each field, and the right to send the
same three body fields. So a request made of parts of two others needs a `reqSaysRaw` over the mixture, which `NewRequest`
gave of neither (`notes/axiom-review/http-request-struct.md`, attack 6). -/
theorem reqOwnP_says (Q : HttpPreds GF) (r : Loc) (R : HReq) (K : Body) :
    reqOwnP Q r R ∗ reqStreamP Q r K ⊢
      ∃ (h : GoString) (u : _root_.Perennial.net.url.URL) (b : GoInterface) (g : GoFunc) (n : w64),
        □ Q.reqSaysRaw R.meth h u b g n R.host R.path R.body ∗ Q.reqSendRaw b g n K := by
  iintro ⟨Hown, Hstr⟩
  iunfold reqOwnP at Hown
  icases Hown with ⟨%hm, -, -, Hrest, -⟩
  iunfold reqRestP at Hrest
  icases Hrest with ⟨Hrest, -⟩
  iunfold reqRestOf at Hrest
  icases Hrest with ⟨%v, %u, #Hr, -, %Hshape, #Hsays, -⟩
  iunfold reqStreamP at Hstr
  iunfold reqStreamOf at Hstr
  icases Hstr with ⟨%b, %g, %n, #Hb, #Hg, #Hn, Hsend⟩
  ihave ⟨#Hb', #Hg', #Hn'⟩ := req_body_fields r v $$ Hr
  icombine Hb Hb' gives %Heb
  icombine Hg Hg' gives %Heg
  icombine Hn Hn' gives %Hen
  have hmeth : v.Method' = R.meth := by unfold reqShape at Hshape; rw [Hshape]
  iexists v.Host', u, b, g, n
  rw [Heb, Heg, Hen, ← hmeth]
  iframe # ∗

/-- **A consistency check under one interpretation**, `httpPredsInterp`: there, `reqOwn`'s method is one of the two that
`NewRequest_spec` allows, so `reqOwn` with the method `""` (the counterexample of the independent review of 2026-12-28) is
false. This lemma says nothing of the real, opaque predicates, and nothing in Lean checks more. That no proof can reach
`reqOwn` with `""` from the axioms is reasoning: a proof cannot look inside the opaque predicates, so it would also be one
under this interpretation, if every axiom that names them holds there (their witnesses, each a separate theorem;
nothing checks that the list is complete). What the real predicates guarantee is `reqOwnP_says` (one `reqSaysRaw` covers
all of the request's fields), with the fact that among the axioms only `NewRequest_implOk` produces a `reqSaysRaw`. -/
theorem reqOwnP_interp_meth (r : Loc) (R : HReq) :
    reqOwnP (httpPredsInterp : HttpPreds GF) r R ⊢ ⌜R.meth = go!"GET" ∨ R.meth = go!"POST"⌝ := by
  iintro Hown
  iunfold reqOwnP at Hown
  icases Hown with ⟨%hm, -, -, Hrest, -⟩
  iunfold reqRestP at Hrest
  icases Hrest with ⟨Hrest, -⟩
  iunfold reqRestOf at Hrest
  icases Hrest with ⟨%v, %u, -, -, %Hshape, #Hsays, -⟩
  have hmeth : v.Method' = R.meth := by unfold reqShape at Hshape; rw [Hshape]
  unfold reqSaysRaw.interp
  icases Hsays with %h
  ipureintro
  rw [← hmeth]; exact h

end witnesses

end http
end EtcdGrove
end Perennial
