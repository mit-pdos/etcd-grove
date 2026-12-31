/-
**The HTTP boundary's predicates as one record** (etcd-grove#94 pinH H0, 2026-12-16, approved by coordinator-E,
#94 7776616491). Each sealed (`opaque`) predicate of the boundary (`Boundary.lean`, `ReqContext.lean`) is a field
of `HttpPreds GF`, and every definition the trust-boundary axioms reach them through has a version over a record
`Q` (`XP Q …`). The axioms are stated at the literal record of the real opaques, `httpPredsLit`, so that each
axiom's statement names every opaque it speaks of (the pin gate's G-6 reads a sealed `c` as `c.interp` only where
the statement names `c`, and unfolds no definition to find it: `etc/PinCheck.lean`, "Witnesses").

The reader field now carries the choice of tracked or untracked reads (#102). Each `XP httpPredsLit …` is
`X …` by `rfl` (the `XP_lit` theorems below; the specs' old statements, theorems of the axioms in `Axioms.lean`, by
the same `rfl`).
-/
module

public import Proof.net.http.Boundary
public import Proof.net.http.ReqContext
public import Proof.net.ListenerOk
public import Perennial.Proof.sync.atomic.Base
public import Perennial.GeneratedProof.log

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI

/-- **The sealed predicates of the HTTP boundary** (etcd-grove#94 pinH H0; see the file header): one field per
`opaque` of `Boundary.lean` and `ReqContext.lean`, typed as the opaque. -/
structure HttpPreds [GooseExts] (GF : BundledGFunctors) where
  respWriterOpq : HttpNet GF → GoInterface → GoString → HReq → GName → Option w64 → List w8 → IProp GF
  respHdrsOpq : GoInterface → List (GoString × GoString) → IProp GF
  bodyReaderOpq : GoInterface → HReq → List w8 → IProp GF
  bodyFailedOpq : GoInterface → HReq → List w8 → IProp GF
  bodyStreamOpq : GoInterface → (List w8 → Prop) → (List w8 → Prop) → List w8 → IProp GF
  respReaderOpq : HttpNet GF → GoInterface → HReq → GName → w64 → List w8 → IProp GF
  respCloserRaw : GoInterface → IProp GF
  netErrRaw : GoInterface → IProp GF
  readErrOfRaw : GoInterface → GoInterface → IProp GF
  respReadAnyRaw : GoInterface → IProp GF
  reqSaysRaw : GoString → GoString → _root_.Perennial.net.url.URL → GoInterface → GoFunc → w64 → GoString → GoString →
    List w8 → IProp GF
  reqSendRaw : GoInterface → GoFunc → w64 → Body → IProp GF
  srvHandedRaw : Loc → IProp GF
  srvReqCtxRaw : GoInterfaceOk → IProp GF
  muxOwn : Loc → List (GoString × GoInterface) → IProp GF
  transportErrRaw : GoInterfaceOk → GoInterface → IProp GF
  httpCliP : Proto GF → Net.Proto GF
  httpSrvP : Proto GF → Net.Proto GF
  transportOkRaw : Loc → IProp GF

/-- **The literal record of the real opaques** (etcd-grove#94 pinH H0): a notation, so that a statement written
with it contains each opaque constant itself (a definition would hide them behind its name). -/
scoped notation "httpPredsLit" => HttpPreds.mk respWriterOpq respHdrsOpq bodyReaderOpq bodyFailedOpq bodyStreamOpq
  (respReaderChoice respReaderOpq respReadAnyRaw
    _root_.Perennial.net.http.body.Read.impl _root_.Perennial.net.http.bodyEOFSignal.Read.impl
    _root_.Perennial.net.http.gzipReader.Read.impl _root_.Perennial.net.http.cancelTimerBody.Read.impl)
  respCloserRaw netErrRaw readErrOfRaw respReadAnyRaw reqSaysRaw reqSendRaw srvHandedRaw
  srvReqCtxRaw muxOwn transportErrRaw httpCliP httpSrvP transportOkRaw

section global
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- `httpProtoAtG` over the predicates `Q`. -/
def httpProtoAtGP (Q : HttpPreds GF) (a : GoString) (P : Proto GF) : IProp GF :=
  iprop(⌜P.srvOk ∧ P.namesOnlyOk⌝ ∗ ∃ (_ : HasExt Net.netExt) (π : Net.NetProtoGS),
    Net.addrProto (Gg := Gg) (π := π) a (Q.httpCliP P) (Q.httpSrvP P))

end global

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `httpProtoAt` over `Q`. -/
def httpProtoAtP (Q : HttpPreds GF) (a : GoString) (P : Proto GF) : IProp GF :=
  iprop(httpProtoAtGP (Gg := hG.goose_globalGS) Q a P ∗ proxyOk (hG := hG) a)

/-- **The right to serve the listener `l` at `a` by the HTTP protocol `P`, once**, whatever `l`'s type
(`Proof/net/ListenerOk.lean`: `lisServe`), or `l` a `*net.TCPListener` that others may close (#102's `netListenerServe`).
The second form is a case of the first: `netListenerServe_lisServe_net` (`Proof/net/ListenerTcpLinked.lean`) proves it, in a
linking module, so that the proofs that serve a TCP listener need not take that law. -/
def httpLisServeP (Q : HttpPreds GF) (l : GoInterface) (a : GoString) (P : Proto GF) : IProp GF :=
  iprop(⌜P.srvOk ∧ P.namesOnlyOk⌝ ∗ ∃ (_ : HasExt Net.netExt) (π : Net.NetProtoGS),
    Net.addrProto (Gg := hG.goose_globalGS) (π := π) a (Q.httpCliP P) (Q.httpSrvP P) ∗
    (lisServe l (netAccepted a (fun _ => Q.httpCliP P) (fun _ => Q.httpSrvP P)) ∨
      netListenerServe (hG := hG) l a))

/-- **A server's configuration that `ServerServe_implOk` is claimed of** (`&http.Server{...}`, not served yet): only
the handler, the four timeouts, the error log and the HTTP/2 settings may be set (etcd's `embed` sets these).

* `ErrorLog`: `nil`, or a logger that discards (`log.New(io.Discard, ...)`, etcd's): `log`'s `output` returns at once
  (go1.27.3 `log/log.go`, `isDiscard`). The server logs through it, and another logger's writer could panic.
* `HTTP2`: `nil`, or settings the server can read. It serves HTTP/2 only over TLS, or if `Protocols` asks for it.
* All else zero: no TLS, no hook (`ConnState`, `BaseContext`, `ConnContext`: Go calls them and panics if one returns
  `nil`), no `TLSNextProto`, and the unexported state of a server that was not used. -/
def httpSrvCfgOk (sv : _root_.Perennial.net.http.Server) : IProp GF :=
  iprop(⌜sv = { (zeroValDef : _root_.Perennial.net.http.Server) with
      Handler' := sv.Handler', ReadTimeout' := sv.ReadTimeout', ReadHeaderTimeout' := sv.ReadHeaderTimeout',
      WriteTimeout' := sv.WriteTimeout', IdleTimeout' := sv.IdleTimeout', ErrorLog' := sv.ErrorLog',
      HTTP2' := sv.HTTP2' }⌝ ∗
    (⌜sv.ErrorLog' = null⌝ ∨
      sync.atomic.ownBool (structFieldRef _root_.Perennial.log.Logger go!"isDiscard" sv.ErrorLog') (DFrac.own 1) true) ∗
    (⌜sv.HTTP2' = null⌝ ∨ ∃ (h2 : _root_.Perennial.net.http.HTTP2Config) (dq : DFrac), sv.HTTP2' ↦{dq} h2))

/-- `httpListenerServe` over `Q`. -/
def httpListenerServeP (Q : HttpPreds GF) (l : GoInterface) (a : GoString) (P : Proto GF) : IProp GF :=
  iprop(netListenerServe (hG := hG) l a ∗ httpProtoAtGP (Gg := hG.goose_globalGS) Q a P)

/-- `respHdrs` over `Q`. -/
def respHdrsP (Q : HttpPreds GF) (wr : GoInterface) (hs : List (GoString × GoString)) : IProp GF :=
  iprop(Q.respHdrsOpq wr hs ∗ ⌜srvWriterTy wr⌝)

/-- `reqRest` over `Q`. -/
def reqRestP (Q : HttpPreds GF) (r : Loc) (R : HReq) : IProp GF :=
  iprop(reqRestOf Q.reqSaysRaw r R.meth R.host R.path R.body ∗
    ∃ (up : Loc) (u : _root_.Perennial.net.url.URL), reqF go!"URL" r ↦□ up ∗ up ↦□ u ∗ ⌜urlRenders u⌝)

/-- `reqOwn` over `Q`. -/
def reqOwnP (Q : HttpPreds GF) (r : Loc) (R : HReq) : IProp GF :=
  iprop(∃ hm : Loc, reqF go!"Header" r ↦□ hm ∗ hdrOwn hm R.hdr ∗ reqRestP Q r R ∗ ⌜hdrsCanon R.hdr⌝)

/-- `reqCtx` over `Q`. -/
def reqCtxP (_Q : HttpPreds GF) (r : Loc) (ctx : GoInterfaceOk) : IProp GF := reqCtx r ctx

instance reqCtxP_persistent (Q : HttpPreds GF) (r : Loc) (ctx : GoInterfaceOk) :
    Persistent (reqCtxP Q r ctx) := by
  unfold reqCtxP; infer_instance

/-- `reqCtxBg` over `Q`. -/
def reqCtxBgP (Q : HttpPreds GF) (r : Loc) : IProp GF :=
  iprop(∃ ctx : GoInterfaceOk, reqCtxP Q r ctx ∗ context.bgCancelChild ctx)

instance reqCtxBgP_persistent (Q : HttpPreds GF) (r : Loc) : Persistent (reqCtxBgP Q r) := by
  unfold reqCtxBgP; infer_instance

/-- `reqStream` over `Q`. -/
def reqStreamP (Q : HttpPreds GF) (r : Loc) (K : Body) : IProp GF := reqStreamOf Q.reqSendRaw r K

/-- `respReader` over `Q`. -/
def respReaderP (Q : HttpPreds GF) (H : HttpNet GF) (rd : GoInterface) (R : HReq) (γk : GName) (st : w64)
    (r : List w8) : IProp GF :=
  iprop(Q.respReaderOpq H rd R γk st r ∗ ⌜cliBodyTy rd⌝)

/-- `respCloser` over `Q`. -/
def respCloserP (Q : HttpPreds GF) (rd : GoInterface) : IProp GF := iprop(□ Q.respCloserRaw rd ∗ ⌜cliBodyTy rd⌝)

instance respCloserP_persistent (Q : HttpPreds GF) (rd : GoInterface) : Persistent (respCloserP Q rd) := by
  unfold respCloserP; infer_instance

/-- `netErr` over `Q`. -/
def netErrP (Q : HttpPreds GF) (e : GoInterface) : IProp GF := iprop(□ Q.netErrRaw e)

instance netErrP_persistent (Q : HttpPreds GF) (e : GoInterface) : Persistent (netErrP Q e) := by
  unfold netErrP; infer_instance

/-- `transportOk` over `Q`. -/
def transportOkP (Q : HttpPreds GF) (tr : Loc) : IProp GF := iprop(□ Q.transportOkRaw tr)

instance transportOkP_persistent (Q : HttpPreds GF) (tr : Loc) : Persistent (transportOkP Q tr) := by
  unfold transportOkP; infer_instance

/-- `roundTripperOk`'s triple, of the call `call r` (the method value applied to the request `r`), over `Q`. -/
def rtTripleP (Q : HttpPreds GF) (H : HttpNet GF) (callOf : Loc → Expr) : IProp GF :=
  iprop(∀ (r : Loc) (R : HReq) (γk : GName) (K : Body),
      {{ reqOwnP Q r R ∗ reqStreamP Q r K ∗ reqCtxBgP Q r ∗ reqSendOk H R γk K ∗ reqTicket γk ∗
          httpProtoAtP Q R.host (H.proto R.host) ∗ □ (H.proto R.host).req R γk }}
        (callOf r)
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); reqOwnP Q r R ∗
          (⌜err ≠ GoInterface.nil⌝ ∗ errStrOk err ∗ netErrP Q err ∨
           ⌜err = GoInterface.nil⌝ ∗ ∃ (st : w64) (rd : GoInterface),
            respAt resp st rd (fun hc => ∃ hs, (H.proto R.host).rhdr R hs ∧ srvView hs hc) ∗
            (□ ∃ w, (H.proto R.host).resp R γk st w) ∗
            respReaderP Q H rd R γk st [] ∗ respCloserP Q rd) }})

/-- `roundTripperOk` over `Q`. -/
def roundTripperOkP (Q : HttpPreds GF) (H : HttpNet GF) (rt : GoInterface) : IProp GF :=
  iprop(∃ ti : GoInterfaceOk, ⌜rt = GoInterface.ok ti⌝ ∗
    □ (⌜ti.ty = go.GoType.PointerType _root_.Perennial.net.http.Transport.ty⌝ -∗
      ∃ tr : Loc, ⌜ti.v = #tr⌝ ∗ transportOkP Q tr) ∗
    □ (∀ (r : Loc) (R : HReq) (γk : GName) (K : Body),
      {{ reqOwnP Q r R ∗ reqStreamP Q r K ∗ reqCtxBgP Q r ∗ reqSendOk H R γk K ∗ reqTicket γk ∗
          httpProtoAtP Q R.host (H.proto R.host) ∗ □ (H.proto R.host).req R γk }}
        (App (Val #(methods ti.ty go!"RoundTrip" ti.v)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); reqOwnP Q r R ∗
          (⌜err ≠ GoInterface.nil⌝ ∗ errStrOk err ∗ netErrP Q err ∨
           ⌜err = GoInterface.nil⌝ ∗ ∃ (st : w64) (rd : GoInterface),
            respAt resp st rd (fun hc => ∃ hs, (H.proto R.host).rhdr R hs ∧ srvView hs hc) ∗
            (□ ∃ w, (H.proto R.host).resp R γk st w) ∗
            respReaderP Q H rd R γk st [] ∗ respCloserP Q rd) }}))

/-- **An `*http.Transport` at `tr` whose `RoundTrip` body is `rtImpl` is a round tripper of `H`** (persistent;
etcd-grove#94 pinH H0): `roundTripperOk`'s triple, over `Q`, of the call `rtImpl #tr r` (the body applied to the
receiver and the request), in place of the method table's entry: what `transport.NewTimeoutTransport.implOk`
claims of `Transport.RoundTrip.impl`, so that its statement names the body (net/http's `Assumptions` pin the
entry to it: `roundTripperOk_of_transportRtOk`). -/
def transportRtOkP (Q : HttpPreds GF) (H : HttpNet GF) (rtImpl : val) (tr : Loc) : IProp GF :=
  iprop(□ rtTripleP Q H (fun r => App (App (Val rtImpl) (Val #tr)) (Val #r)))

instance transportRtOkP_persistent (Q : HttpPreds GF) (H : HttpNet GF) (rtImpl : val) (tr : Loc) :
    Persistent (transportRtOkP Q H rtImpl tr) := by
  unfold transportRtOkP; infer_instance

/-- `srvHanded` over `Q`. -/
def srvHandedP (Q : HttpPreds GF) (r : Loc) : IProp GF := iprop(□ Q.srvHandedRaw r)

/-- `reqAt` over `Q`. -/
def reqAtP (Q : HttpPreds GF) (r : Loc) (R : HReq) (rd : GoInterface) : IProp GF :=
  iprop(reqF go!"Method" r ↦□ R.meth ∗
    (∃ u : Loc, reqF go!"URL" r ↦□ u ∗
      urlF go!"Path" u ↦□ R.path ∗ urlF go!"RawQuery" u ↦□ go!"") ∗
    (∃ (hm : Loc) (hs : List (GoString × GoString)), reqF go!"Header" r ↦□ hm ∗ hdrAt hm hs ∗
      ⌜reqHdrView R.hdr hs⌝) ∗
    (∃ ra : GoString, reqF go!"RemoteAddr" r ↦□ ra ∗ ⌜asciiStr ra⌝) ∗
    reqF go!"Body" r ↦□ rd ∗ ⌜rd ≠ GoInterface.nil⌝ ∗ srvHandedP Q r)

/-- `bodyReader` over `Q`. -/
def bodyReaderP (Q : HttpPreds GF) (rd : GoInterface) (R : HReq) (r : List w8) : IProp GF :=
  iprop(Q.bodyReaderOpq rd R r ∗ ⌜srvBodyTy rd⌝)

/-- `bodyFailed` over `Q`. -/
def bodyFailedP (Q : HttpPreds GF) (rd : GoInterface) (R : HReq) (r : List w8) : IProp GF :=
  iprop(Q.bodyFailedOpq rd R r ∗ ⌜srvBodyTy rd⌝)

/-- `bodyStreamRaw` over `Q`. -/
def bodyStreamRawP (Q : HttpPreds GF) (rd : GoInterface) (Pre Φ : List w8 → Prop) (r : List w8) : IProp GF :=
  iprop(Q.bodyStreamOpq rd Pre Φ r ∗ ⌜srvBodyTy rd⌝)

/-- `bodyStream` over `Q`. -/
def bodyStreamP (Q : HttpPreds GF) (rd : GoInterface) (Pre Φ : List w8 → Prop) (r : List w8) : IProp GF :=
  iprop(bodyStreamRawP Q rd Pre Φ r ∗ ⌜Pre r ∧ rd ≠ GoInterface.nil ∧ (r ≠ [] → copyReadsOnly (GF := GF) rd)⌝)

/-- `reqBody` over `Q`. -/
def reqBodyP (Q : HttpPreds GF) (H : HttpNet GF) (a : GoString) (R : HReq) (γk : GName) (rd : GoInterface) :
    IProp GF :=
  iprop((⌜¬ (H.proto a).streamed R⌝ ∗ bodyReaderP Q rd R []) ∨
    (⌜(H.proto a).streamed R⌝ ∗ ∃ Pre Φ : List w8 → Prop,
      □ (H.proto a).sreq R γk Pre Φ ∗ ⌜prefixClosed Pre⌝ ∗ bodyStreamP Q rd Pre Φ []))

/-- `respWriter` over `Q`. -/
def respWriterP (Q : HttpPreds GF) (H : HttpNet GF) (wr : GoInterface) (a : GoString) (R : HReq) (γk : GName)
    (st : Option w64) (w : List w8) : IProp GF :=
  iprop(Q.respWriterOpq H wr a R γk st w ∗ ⌜srvWriterTy wr⌝)

/-- `handlerDone` over `Q`. -/
def handlerDoneP (Q : HttpPreds GF) (H : HttpNet GF) (wr : GoInterface) (a : GoString) (R : HReq) (γk : GName)
    (v : val) : IProp GF :=
  iprop((∃ st w, respWriterP Q H wr a R γk (some st) w) ∨
    ⌜v.isPanic = true⌝ ∗ respWriterP Q H wr a R γk none [])

/-- `handlerOk` over `Q`. -/
def handlerOkP (Q : HttpPreds GF) (H : HttpNet GF) (a : GoString) (Rs : IProp GF) (h : GoInterface) :
    IProp GF :=
  iprop(∃ hi : GoInterfaceOk, ⌜h = GoInterface.ok hi⌝ ∗
    □ (∀ (wi : GoInterfaceOk) (r : Loc) (R : HReq) (γk : GName) (rd : GoInterface),
      reqAtP Q r R rd -∗ ⌜R.host = a⌝ -∗ □ (H.proto a).req R γk -∗ reqTicketOnce R γk -∗
        reqBodyP Q H a R γk rd -∗ respWriterP Q H (GoInterface.ok wi) a R γk none [] -∗
        respHdrsP Q (GoInterface.ok wi) [] -∗
        ⌜go.typeSetContains wi.ty _root_.Perennial.net.http.Flusher.ty = true⌝ -∗ Rs -∗
        WP (App (App (Val #(methods hi.ty go!"ServeHTTP" hi.v)) (Val #(GoInterface.ok wi)))
          (Val #r)) {{ v, Rs ∗ handlerDoneP Q H (GoInterface.ok wi) a R γk v }}))

/-- `hdrsReady` over `Q`. -/
def hdrsReadyP (Q : HttpPreds GF) (H : HttpNet GF) (wr : GoInterface) (a : GoString) (R : HReq) :
    Option w64 → IProp GF
  | none => iprop(∃ hs, respHdrsP Q wr hs ∗ ⌜(H.proto a).rhdr R hs ∧ respHdrsOk hs⌝)
  | some _ => iprop(True)

/-- **`(*http.Server).Serve(l)`** (`serve`: its body), over `Q`: a server of a configuration as `httpSrvCfgOk` says, not
served yet, serves the listener `l` at `a` (`httpLisServeP`) with its handler, which it calls as `handlerOk` says, at most
`httpProcSlots` calls at once, each lent one of the copies of `Rs` and its goroutine's token; `Serve` returns an error if it
returns. The server is `Serve`'s for good: nobody calls its `Shutdown` or `Close`. -/
def ServerServe_specOfP (serve : val) (Q : HttpPreds GF) (H : HttpNet GF) : Prop :=
  ∀ (s : Loc) (sv : _root_.Perennial.net.http.Server) (l : GoInterface) (a : GoString) (Rs : IProp GF),
    ⊢ {{ s ↦ sv ∗ httpSrvCfgOk sv ∗ httpLisServeP (GF := GF) Q l a (H.proto a) ∗
          handlerOkP Q H a iprop(Rs ∗ threadTok) sv.Handler' ∗
          [∗list] _x ∈ List.replicate httpProcSlots (), Rs }}
        (App (App (Val serve) (Val #s)) (Val #l))
      {{ (err : GoInterface), RET #err; True }}

/-- `readErrOf` over `Q`. -/
def readErrOfP (Q : HttpPreds GF) (rd err : GoInterface) : IProp GF := iprop(□ Q.readErrOfRaw rd err)

/-- `transportErr` over `Q`. -/
def transportErrP (Q : HttpPreds GF) (ctx : GoInterfaceOk) (err : GoInterface) : IProp GF :=
  iprop(□ Q.transportErrRaw ctx err)

/-- `respReadAny` over `Q`. -/
def respReadAnyP (Q : HttpPreds GF) (rd : GoInterface) : IProp GF := iprop(□ Q.respReadAnyRaw rd)

/-- `handlerFor` over `Q`. -/
def handlerForP (Q : HttpPreds GF) (H : HttpNet GF) (a : GoString) (Rs : IProp GF) (pats : List GoString)
    (pat : GoString) (h : GoInterface) : IProp GF :=
  iprop(∃ hi : GoInterfaceOk, ⌜h = GoInterface.ok hi⌝ ∗
    □ (∀ (wi : GoInterfaceOk) (r : Loc) (R : HReq) (γk : GName) (rd : GoInterface),
      reqAtP Q r R rd -∗ ⌜R.host = a ∧ muxRoute pats R = some pat⌝ -∗ □ (H.proto a).req R γk -∗
        reqTicketOnce R γk -∗ reqBodyP Q H a R γk rd -∗ respWriterP Q H (GoInterface.ok wi) a R γk none [] -∗
        respHdrsP Q (GoInterface.ok wi) [] -∗
        ⌜go.typeSetContains wi.ty _root_.Perennial.net.http.Flusher.ty = true⌝ -∗ Rs -∗
        WP (App (App (Val #(methods hi.ty go!"ServeHTTP" hi.v)) (Val #(GoInterface.ok wi)))
          (Val #r)) {{ v, Rs ∗ handlerDoneP Q H (GoInterface.ok wi) a R γk v }}))

/-- `srvReqCtx` over `Q`. -/
def srvReqCtxP (Q : HttpPreds GF) (ctx : GoInterfaceOk) : IProp GF := iprop(□ Q.srvReqCtxRaw ctx)

/-! Each definition at the literal record is the original one (`rfl`). -/

theorem httpProtoAtGP_lit (a : GoString) (P : Proto GF) :
    httpProtoAtGP (Gg := hG.goose_globalGS) (httpPredsLit : HttpPreds GF) a P = httpProtoAtG (Gg := hG.goose_globalGS) a P := rfl
theorem httpProtoAtP_lit (a : GoString) (P : Proto GF) :
    httpProtoAtP (httpPredsLit : HttpPreds GF) a P = httpProtoAt a P := rfl
theorem httpListenerServeP_lit (l : GoInterface) (a : GoString) (P : Proto GF) :
    httpListenerServeP (httpPredsLit : HttpPreds GF) l a P = httpListenerServe l a P := rfl
theorem respHdrsP_lit (wr : GoInterface) (hs : List (GoString × GoString)) :
    respHdrsP (httpPredsLit : HttpPreds GF) wr hs = respHdrs wr hs := rfl
theorem reqOwnP_lit (r : Loc) (R : HReq) : reqOwnP (httpPredsLit : HttpPreds GF) r R = reqOwn r R := rfl
theorem reqRestP_lit (r : Loc) (R : HReq) : reqRestP (httpPredsLit : HttpPreds GF) r R = reqRest r R := rfl
theorem reqCtxP_lit (r : Loc) (ctx : GoInterfaceOk) : reqCtxP (httpPredsLit : HttpPreds GF) r ctx = reqCtx r ctx := rfl
theorem reqCtxBgP_lit (r : Loc) : reqCtxBgP (httpPredsLit : HttpPreds GF) r = reqCtxBg r := rfl
theorem reqStreamP_lit (r : Loc) (K : Body) : reqStreamP (httpPredsLit : HttpPreds GF) r K = reqStream r K := rfl
theorem respReaderP_lit (H : HttpNet GF) (rd : GoInterface) (R : HReq) (γk : GName) (st : w64) (r : List w8) :
    respReaderP (httpPredsLit : HttpPreds GF) H rd R γk st r = respReader H rd R γk st r := rfl
theorem respCloserP_lit (rd : GoInterface) : respCloserP (httpPredsLit : HttpPreds GF) rd = respCloser rd := rfl
theorem netErrP_lit (e : GoInterface) : netErrP (httpPredsLit : HttpPreds GF) e = netErr e := rfl
theorem transportOkP_lit (tr : Loc) : transportOkP (httpPredsLit : HttpPreds GF) tr = transportOk tr := rfl
theorem roundTripperOkP_lit (H : HttpNet GF) (rt : GoInterface) :
    roundTripperOkP (httpPredsLit : HttpPreds GF) H rt = roundTripperOk H rt := rfl
theorem reqAtP_lit (r : Loc) (R : HReq) (rd : GoInterface) : reqAtP (httpPredsLit : HttpPreds GF) r R rd = reqAt r R rd := rfl
theorem bodyReaderP_lit (rd : GoInterface) (R : HReq) (r : List w8) :
    bodyReaderP (httpPredsLit : HttpPreds GF) rd R r = bodyReader rd R r := rfl
theorem bodyFailedP_lit (rd : GoInterface) (R : HReq) (r : List w8) :
    bodyFailedP (httpPredsLit : HttpPreds GF) rd R r = bodyFailed rd R r := rfl
theorem bodyStreamP_lit (rd : GoInterface) (Pre Φ : List w8 → Prop) (r : List w8) :
    bodyStreamP (httpPredsLit : HttpPreds GF) rd Pre Φ r = bodyStream rd Pre Φ r := rfl
theorem reqBodyP_lit (H : HttpNet GF) (a : GoString) (R : HReq) (γk : GName) (rd : GoInterface) :
    reqBodyP (httpPredsLit : HttpPreds GF) H a R γk rd = reqBody H a R γk rd := rfl
theorem respWriterP_lit (H : HttpNet GF) (wr : GoInterface) (a : GoString) (R : HReq) (γk : GName)
    (st : Option w64) (w : List w8) :
    respWriterP (httpPredsLit : HttpPreds GF) H wr a R γk st w = respWriter H wr a R γk st w := rfl
theorem handlerOkP_lit (H : HttpNet GF) (a : GoString) (Rs : IProp GF) (h : GoInterface) :
    handlerOkP (httpPredsLit : HttpPreds GF) H a Rs h = handlerOk H a Rs h := rfl
theorem hdrsReadyP_lit (H : HttpNet GF) (wr : GoInterface) (a : GoString) (R : HReq) (st : Option w64) :
    hdrsReadyP (httpPredsLit : HttpPreds GF) H wr a R st = hdrsReady H wr a R st := by
  cases st <;> rfl
theorem readErrOfP_lit (rd err : GoInterface) : readErrOfP (httpPredsLit : HttpPreds GF) rd err = readErrOf rd err := rfl
theorem transportErrP_lit (ctx : GoInterfaceOk) (err : GoInterface) :
    transportErrP (httpPredsLit : HttpPreds GF) ctx err = transportErr ctx err := rfl
theorem respReadAnyP_lit (rd : GoInterface) : respReadAnyP (httpPredsLit : HttpPreds GF) rd = respReadAny rd := rfl
theorem handlerForP_lit (H : HttpNet GF) (a : GoString) (Rs : IProp GF) (pats : List GoString)
    (pat : GoString) (h : GoInterface) :
    handlerForP (httpPredsLit : HttpPreds GF) H a Rs pats pat h = handlerFor H a Rs pats pat h := rfl
theorem srvReqCtxP_lit (ctx : GoInterfaceOk) : srvReqCtxP (httpPredsLit : HttpPreds GF) ctx = srvReqCtx ctx := rfl

end defs

section transport
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.net.http.Assumptions]

open Iris.ProofMode

/-- **An `*http.Transport` whose `RoundTrip` body keeps the round-tripper triple is a round tripper**
(etcd-grove#94 pinH H0): net/http's `Assumptions` pin `methods (ptr Transport) "RoundTrip"` to
`Transport.RoundTrip.impl` (`ptr_RoundTrip_unfold`), so `transportRtOkP` of that body is `roundTripperOk` of the
transport; (etcd-grove#94 pinH, 2026-12-16) with `transportOk tr`, which `roundTripperOk` keeps of a `*http.Transport`. -/
theorem roundTripperOk_of_transportRtOk (H : HttpNet GF) (tr : Loc) :
    transportRtOkP httpPredsLit H _root_.Perennial.net.http.Transport.RoundTrip.impl tr ∗ transportOk tr ⊢
      roundTripperOk H (interface.mkOk (go.GoType.PointerType _root_.Perennial.net.http.Transport.ty) #tr) := by
  unfold transportRtOkP rtTripleP roundTripperOk
  simp only [reqOwnP_lit, reqStreamP_lit, reqCtxBgP_lit, httpProtoAtP_lit, netErrP_lit, respCloserP_lit, respReaderP_lit]
  iintro ⟨#Ht, #Htok⟩
  iexists (interface.mk (go.GoType.PointerType _root_.Perennial.net.http.Transport.ty) #tr)
  isplitr
  · ipureintro; rfl
  isplitr
  · imodintro
    iintro %_
    iexists tr
    isplitr
    · ipureintro; rfl
    · iexact Htok
  imodintro
  iintro %r %R %γk %K
  ihave #Ht' := Ht $$ %r %R %γk %K
  dsimp only [interface.mk]
  wp_start as Hpre
  wp_apply Ht' $$ [$Hpre]
  iexact HΦ

end transport

end http
end EtcdGrove
end Perennial
