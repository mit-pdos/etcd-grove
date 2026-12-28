/-
**The HTTP boundary's axioms** (rafthttp stage 4e, 2026-10-23; D38a, D38b, D38c): the statements
of `Proof/net/http/Boundary.lean` the proofs use, assumed, and the registration of an address's
protocol (until #84 S3, 2026-12-04). Lean-first. Each is a fact about Go's `net/http`, `io` and `bytes` (read against the
statement's docstring in `Boundary.lean`); the specs not listed (`HeaderGet_spec`)
stay statements until a proof uses them. (prove-http3, 2026-11-21) `ReadFull_stream_ok` is proved
here over Perennial's `io.ReadFull` and `bodyStreamRead_ok`, and (#94 pinB r1, 2026-12-16) `ReadFull_resp_ok` over it
and `respRead_ok`; `Header.Set` and `Get`'s
(`Header.Set.wp_proof`, `Header.Get.wp_proof`, `Header.Get.wp_proofOwn`) are theorems of
`Proof/net/http/Proved.lean`, over net/http's and net/textproto's code.

Soundness of the specs stated for any `HttpNet` (`Error_ok`, ...): their resources
(`respWriter H`, `respReader H`) come only from `Serve` and `RoundTrip`, which need an address's
registered protocol (`httpListenerAt`, `httpProtoAt`, both over the one `httpProtoAtG a P` the net
extension's registry holds): a client and the server of one address agree on its protocol (the file
header of `Boundary.lean`). (#84 S3, 2026-12-04) The registration is no longer assumed here: `reserve`
and `register` are gone, `reserveAddr` is a theorem over `http_set_proto`.
-/
module

public import Proof.net.http.Boundary
public import Proof.net.http.Preds
public import Proof.net.http.Proved
public import Proof.net.http.AddrNet
public import Perennial.Proof.io.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI

section implSpecs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! ### The axioms over `opaque` bodies (etcd-grove#94 N2, 2026-12-15, coordinator-E 7742572960)

The functions and methods below are goose `trusted` (`Code/net/http.toml`): each body an `opaque X.impl`
(`TrustedCode/net/http.lean`), the same in every semantics instance, to which `net.http`'s `Assumptions` pin
the table entry. Each `X_implSpec impl` is `X_spec` (`Boundary.lean`) of the body `impl` in place of the
entry (`@! X`, `l @!! T @!! m`); the axiom `X_implOk` is `X_implSpec X.impl`, and `X_ok : X_spec` is a
theorem from it (until then the axiom `X_ok`, which named the entry: an instance binding it to another
body refuted it, vasnesterov/etcd-grove `Audit/NoGoSemantics.lean`). No witness yet: each needs a shared model of the predicates it is
stated in (`respWriter`, `reqOwn`, `muxOwn`, `httpListenerAt`, `handlerOk`, `readerOkUntil`, ...;
`notes/axiom-review/pinN2-http.md`; the net/http reference implementation, #24 phase 7). -/
def MaxBytesReader_implSpec (impl : val) : Prop :=
  ∀ (wr : GoInterface) (ri : GoInterfaceOk) (S F : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (n : w64) (hs : List (GoString × GoString)),
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗
          readerOkUntil (GF := GF) io.scratchOut ri S F E ∗ □ (∀ r e, E r e -∗ mbErrTree e) ∗ S [] ∗
          respHdrs wr hs }}
        (App (App (App (Val impl) (Val #wr))
          (Val #(GoInterface.ok ri))) (Val #n))
      {{ (lr : GoInterfaceOk), RET #(GoInterface.ok lr);
          -- (etcd-grove#94 N2b, 2026-12-15) a `*maxBytesReader` (`request.go:1213`), whose `Read` the
          -- `Assumptions` pin to `maxBytesReader.Read.impl`
          ⌜lr.ty = go.GoType.PointerType _root_.Perennial.net.http.maxBytesReader.ty⌝ ∗
          ∃ S' : List w8 → IProp GF,
            ⌜∀ r, S' r ⊢ ⌜r.length ≤ sint.nat n⌝⌝ ∗
            -- (lease 7(b), 2026-12-09, coordinator-E #84 7554579585) an `io.EOF` of `lr` after `r` is the wrapped
            -- reader's after the same `r`
            io.readerOkOut io.scratchOut lr S'
              (fun r e => iprop(mbErrTree e ∗ (∀ x, ioEOF x -∗ ⌜e = x⌝ -∗ E r e))) ∗ S' [] ∗
            □ (∀ r, S' r -∗ ∃ (r' : List w8) (hs' : List (GoString × GoString)),
              ⌜r <+: r'⌝ ∗ (S r' ∨ F r') ∗ respHdrs wr hs' ∗
              ⌜hs' = hs ∨ hs' = hdrSet hs go!"Connection" go!"close"⌝) }}

def Error_implSpec (impl : val) (H : HttpNet GF) : Prop :=
  ∀ (wr : GoInterface) (a : GoString) (R : HReq) (γk : GName) (msg : GoString) (code : w64),
    ⊢ {{ respWriter H wr a R γk none [] ∗ □ (H.proto a).resp R γk code (msg ++ [W8 10]) ∗
          ⌜200 ≤ sint.Z code ∧ sint.Z code ≤ 999 ∧ sint.Z code ≠ 204 ∧ sint.Z code ≠ 304⌝ ∗
          hdrsReady H wr a R none }}
        (App (App (App (Val impl) (Val #wr)) (Val #msg))
          (Val #code))
      {{ RET #(); respWriter H wr a R γk (some code) (msg ++ [W8 10]) }}

def NewRequest_implSpec (impl : val) : Prop :=
  ∀ (meth u : GoString) (body : GoInterface) (K : Body) (host path : GoString),
    (u = urlOf host path ∨ (u = go!"http://" ++ host ++ path ∧ (path = go!"/leases" ∨ path = go!"/members/hashkv"))) →
    urlHostOk host → path.head? = some (W8 47) →
    (meth = go!"POST" ∨ meth = go!"GET") →
    ⊢ {{ bodyHas (GF := GF) body K }}
        (App (App (App (Val impl) (Val #meth)) (Val #u))
          (Val #body))
      {{ (r : Loc), RET (PairV #r #GoInterface.nil);
          reqOwn r ⟨meth, host, path, [], K.bytes⟩ ∗ reqStream r K }}

def NewServeMux_implSpec (impl : val) : Prop :=
  ⊢ {{ (True : IProp GF) }}
      (App (Val impl) (Val #()))
    {{ (m : Loc), RET #m; muxOwn m [] }}

def WithContext_implSpec (impl : val) : Prop :=
  ∀ (r : Loc) (R : HReq) (K : Body) (ctx : GoInterfaceOk),
    ⊢ {{ reqOwn (GF := GF) r R ∗ reqStream r K }}
        (App (App (Val impl) (Val #r))
          (Val #(GoInterface.ok ctx)))
      {{ (r' : Loc), RET #r'; reqOwn r' R ∗ reqStream r' K ∗ reqCtx r' ctx }}

def ClientGet_implSpec (impl : val) (H : HttpNet GF) : Prop :=
  ∀ (c : Loc) (rt : GoInterface) (ti : GoInterfaceOk) (tmo : w64) (cr : GoFunc) (a path : GoString),
    rt = GoInterface.ok ti → ti.ty = go.GoType.PointerType _root_.Perennial.net.http.Transport.ty →
    urlHostOk a → path.head? = some (W8 47) → urlPathPlain path →
    ¬ go!"/members/promote/" <+: path →
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗ clientAt c rt tmo cr ∗ redirLastOk cr ∗
          roundTripperOk H rt ∗ httpProtoAt a (H.proto a) }}
        (App (App (Val impl) (Val #c))
          (Val #(go!"http://" ++ a ++ path)))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          ⌜err ≠ GoInterface.nil⌝ ∗ errStrOk err ∨
          ⌜err = GoInterface.nil⌝ ∗ ∃ (γk : GName) (st : w64) (rd : GoInterface),
            respAt resp st rd (fun hc => ∃ hs, (H.proto a).rhdr (getReq a path) hs ∧ srvView hs hc) ∗
            (□ ∃ w, (H.proto a).resp (getReq a path) γk st w) ∗
            respReader H rd (getReq a path) γk st [] ∗ respCloser rd }}

def Handle_implSpec (impl : val) : Prop :=
  ∀ (m : Loc) (regs : List (GoString × GoInterface)) (pat : GoString) (h : GoInterface),
    ⊢ {{ muxOwn (GF := GF) m regs ∗ ⌜litPathPat pat ∧ handlerRegOk h ∧ pat ∉ regs.map Prod.fst⌝ }}
        (App (App (App (Val impl) (Val #m)) (Val #pat)) (Val #h))
      {{ RET #(); muxOwn m (regs ++ [(pat, h)]) }}

def HandleFunc_implSpec (impl : val) : Prop :=
  _root_.Perennial.net.http.godebugHttpmuxgo121 ≠ go!"1" →
  ∀ (m : Loc) (regs : List (GoString × GoInterface)) (pat : GoString) (f : GoFunc),
    ⊢ {{ muxOwn (GF := GF) m regs ∗ ⌜litPathPat pat ∧ f ≠ func.nil ∧ pat ∉ regs.map Prod.fst⌝ }}
        (App (App (App (Val impl) (Val #m)) (Val #pat)) (Val #f))
      {{ RET #(); muxOwn m (regs ++ [(pat, interface.mkOk _root_.Perennial.net.http.HandlerFunc.ty #f)]) }}

def CloseIdleConnections_implSpec (impl : val) : Prop :=
  ∀ tr : Loc,
    ⊢ transportOk (GF := GF) tr -∗
      {{ True }} (App (App (Val impl) (Val #tr)) (Val #())) {{ RET #(); True }}

/-! ### The server-side consumer axioms, typed (etcd-grove#94 batch S http2, 2026-12-16)

Each `X_typedSpec` is `X_spec` (`Boundary.lean`) with the receiver's Go type as a premise: a server's writer is a
`*response` (`srvWriterTy`), its request body a `*body`, `noBody` or `*expectContinueReader` (`srvBodyTyOk`), whose
methods `net.http`'s `Assumptions` pin (goose `trusted`, opaque bodies in `TrustedCode/net/http.lean`, but
`noBody.Close`, translated). The axiom `X_typedOk : X_typedSpec` takes the `Assumptions`; `X_ok : X_spec` is a theorem,
the premise from the pre's predicate (`respWriter_ty`, `respHdrs_ty`, `bodyReader_ty`, `bodyFailed_ty`,
`bodyStream_ty`). Until then `X_ok` was the axiom, on a receiver of no fixed type (pin gate `dyn http.respWrite_ok
.Write`, ...: `notes/axiom-review/pinS-http2.md`). No witness: the claims are about the opaque `respWriterOpq`,
`respHdrsOpq`, `bodyReaderOpq`, `bodyFailedOpq`, `bodyStreamOpq` (a shared model of them needed). -/

def respWrite_typedSpec (H : HttpNet GF) : Prop :=
  ∀ (wr : GoInterface) (wi : GoInterfaceOk) (a : GoString) (R : HReq) (γk : GName)
    (st : Option w64) (w : List w8) (b : GoSlice) (bs : List w8) (dq : DFrac),
    wr = GoInterface.ok wi → wi.ty = go.GoType.PointerType _root_.Perennial.net.http.response.ty →
    ⊢ {{ respWriter H wr a R γk st w ∗ b ↦*{dq} bs ∗
          □ (H.proto a).resp R γk (st.getD (W64 200)) (w ++ bs) ∗ hdrsReady H wr a R st }}
        (App (Val #(methods wi.ty go!"Write" wi.v)) (Val #b))
      {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
          ∃ k : Nat, b ↦*{dq} bs ∗ respWriter H wr a R γk (some (st.getD (W64 200))) (w ++ bs.take k) ∗
          ⌜sint.Z n = k ∧ k ≤ bs.length ∧ (err = GoInterface.nil → k = bs.length)⌝ ∗ errStrOk err }}

def respWriteHeader_typedSpec (H : HttpNet GF) : Prop :=
  ∀ (wr : GoInterface) (wi : GoInterfaceOk) (a : GoString) (R : HReq) (γk : GName) (st : w64),
    wr = GoInterface.ok wi → wi.ty = go.GoType.PointerType _root_.Perennial.net.http.response.ty →
    ⊢ {{ respWriter H wr a R γk none [] ∗ □ (H.proto a).resp R γk st [] ∗
          ⌜200 ≤ sint.Z st ∧ sint.Z st ≤ 999⌝ ∗ hdrsReady H wr a R none }}
        (App (Val #(methods wi.ty go!"WriteHeader" wi.v)) (Val #st))
      {{ RET #(); respWriter H wr a R γk (some st) [] }}

def RespHeader_typedSpec : Prop :=
  ∀ (wr : GoInterface) (wi : GoInterfaceOk) (hs : List (GoString × GoString)),
    wr = GoInterface.ok wi → wi.ty = go.GoType.PointerType _root_.Perennial.net.http.response.ty →
    ⊢ {{ respHdrs (GF := GF) wr hs }}
        (App (Val #(methods wi.ty go!"Header" wi.v)) (Val #()))
      {{ (hm : Loc), RET #hm; hdrOwn hm hs ∗ (∀ hs', hdrOwn hm hs' -∗ respHdrs wr hs') }}

/-- (etcd-grove#94 pinB4, 2026-12-16, coordinator-E 7778942194) `(*response).requestTooLarge()` (go1.27.3
`net/http/server.go:566-572`) of a server's writer whose header map holds `hs`: `w.closeAfterReply = true`,
`w.requestBodyLimitHit = true` (not seen by `respHdrs`), and `w.Header().Set("Connection", "close")` if
`!w.wroteHeader`; so the map afterwards holds `hs` or `hdrSet hs "Connection" "close"`. -/
def requestTooLarge_typedSpec : Prop :=
  ∀ (wr : GoInterface) (wi : GoInterfaceOk) (hs : List (GoString × GoString)),
    wr = GoInterface.ok wi → wi.ty = go.GoType.PointerType _root_.Perennial.net.http.response.ty →
    ⊢ {{ respHdrs (GF := GF) wr hs }}
        (App (Val #(methods wi.ty go!"requestTooLarge" wi.v)) (Val #()))
      {{ RET #(); ∃ hs' : List (GoString × GoString), respHdrs wr hs' ∗
          ⌜hs' = hs ∨ hs' = hdrSet hs go!"Connection" go!"close"⌝ }}

def Flush_typedSpec (H : HttpNet GF) : Prop :=
  ∀ (wr : GoInterface) (wi : GoInterfaceOk) (a : GoString) (R : HReq) (γk : GName)
    (st : Option w64) (w : List w8),
    wr = GoInterface.ok wi → wi.ty = go.GoType.PointerType _root_.Perennial.net.http.response.ty → st.isSome →
    ⊢ {{ respWriter H wr a R γk st w }}
        (App (Val #(methods wi.ty go!"Flush" wi.v)) (Val #()))
      {{ RET #(); respWriter H wr a R γk st w }}

def bodyRead_typedSpec : Prop :=
  ∀ (rd : GoInterface) (ri : GoInterfaceOk) (R : HReq) (r : List w8) (p : GoSlice)
    (xs : List w8) (e : GoInterface),
    rd = GoInterface.ok ri → srvBodyTyOk ri.ty →
    ⊢ {{ bodyReader (GF := GF) rd R r ∗ p ↦* xs ∗ ioEOF e }}
        (App (Val #(methods ri.ty go!"Read" ri.v)) (Val #p))
      {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
          ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length⌝ ∗
          p ↦* (ys ++ xs.drop ys.length) ∗
          ((⌜(err = GoInterface.nil ∨ err = e) ∧ r ++ ys <+: R.body ∧
              (err = e → r ++ ys = R.body)⌝ ∗ bodyReader rd R (r ++ ys)) ∨
            (⌜err ≠ GoInterface.nil ∧ err ≠ e⌝ ∗ bodyFailed rd R (r ++ ys))) ∗
          io.errAt (fun _ err' => mbErrTree err') (r ++ ys) err ∗ ⌜io.ptrTyped err⌝ }}

def ReqBodyClose_typedSpec : Prop :=
  ∀ (rd : GoInterface) (ri : GoInterfaceOk) (R : HReq) (r : List w8),
    rd = GoInterface.ok ri → srvBodyTyOk ri.ty →
    ⊢ {{ bodyReader (GF := GF) rd R r ∨ bodyFailed rd R r }}
        (App (Val #(methods ri.ty go!"Close" ri.v)) (Val #()))
      {{ (err : GoInterface), RET #err; errStrOk err }}

def bodyStreamRead_typedSpec : Prop :=
  ∀ (rd : GoInterface) (ri : GoInterfaceOk) (Pre Φ : List w8 → Prop) (r : List w8) (p : GoSlice)
    (xs : List w8) (e : GoInterface),
    rd = GoInterface.ok ri → srvBodyTyOk ri.ty →
    ⊢ {{ bodyStream (GF := GF) rd Pre Φ r ∗ p ↦* xs ∗ ioEOF e }}
        (App (Val #(methods ri.ty go!"Read" ri.v)) (Val #p))
      {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
          ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ Pre (r ++ ys) ∧ (err = e → Φ (r ++ ys))⌝ ∗
          p ↦* (ys ++ xs.drop ys.length) ∗ bodyStream rd Pre Φ (r ++ ys) ∗ errStrOk err ∗
          ⌜_root_.Perennial.io.ptrTyped err⌝ }}

/-! The client-side consumer specs, typed (etcd-grove#94 batch B r3, 2026-12-16): `X_spec` with the response body's
type (`cliBodyTyOk`) as a premise; the `Assumptions` pin its methods. -/

def respRead_typedSpec (H : HttpNet GF) : Prop :=
  ∀ (rd : GoInterface) (ri : GoInterfaceOk) (R : HReq) (γk : GName) (st : w64) (r : List w8)
    (p : GoSlice) (xs : List w8) (eof : GoInterface),
    rd = GoInterface.ok ri → cliBodyTyOk ri.ty →
    ⊢ {{ respReader H rd R γk st r ∗ p ↦* xs ∗ globalAddr _root_.Perennial.io.EOF ↦□ eof }}
        (App (Val #(methods ri.ty go!"Read" ri.v)) (Val #p))
      {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
          ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length⌝ ∗
          (□ ∃ w, ⌜r ++ ys <+: w⌝ ∗ (H.proto R.host).resp R γk st w) ∗
          p ↦* (ys ++ xs.drop ys.length) ∗ respReader H rd R γk st (r ++ ys) ∗
          errStrOk err ∗ readErrOf rd err ∗ ⌜io.ptrTyped err⌝ ∗
          (⌜err = eof ∧ R.meth ≠ go!"HEAD" ∧ R.meth ≠ go!"CONNECT"⌝ →
            □ (H.proto R.host).resp R γk st (r ++ ys)) }}

def RespClose_typedSpec (H : HttpNet GF) : Prop :=
  ∀ (rd : GoInterface) (ri : GoInterfaceOk) (R : HReq) (γk : GName) (st : w64) (r : List w8),
    rd = GoInterface.ok ri → cliBodyTyOk ri.ty →
    ⊢ {{ respReader H rd R γk st r }}
        (App (Val #(methods ri.ty go!"Close" ri.v)) (Val #()))
      {{ (err : GoInterface), RET #err; True }}

def RespCloseAny_typedSpec : Prop :=
  ∀ (rd : GoInterface) (ri : GoInterfaceOk),
    rd = GoInterface.ok ri → cliBodyTyOk ri.ty →
    ⊢ {{ respCloser (GF := GF) rd }}
        (App (Val #(methods ri.ty go!"Close" ri.v)) (Val #()))
      {{ (err : GoInterface), RET #err; errStrOk err }}

end implSpecs

section predSpecs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! ### The specs over the predicate record (etcd-grove#94 pinH H0, 2026-12-16, approved by coordinator-E, #94 7776616491)

Each `X_implSpecP impl Q` / `X_specP Q` is `X_implSpec impl` / `X_spec` (`Boundary.lean`, above) with the sealed predicates
read from the record `Q` (`HttpPreds`, `Preds.lean`), and, for the methods of a server's writer and request body
(`response.{Write,WriteHeader,Header,Flush}`, `body`/`noBody`/`expectContinueReader`'s `Read` and `Close`), the body
`impl` applied to the receiver in place of the method table's entry. The axioms below are these at the literal
record `httpPredsLit` and the opaque bodies, so that each names every opaque it speaks of (pin gate G-6); each old
statement is a theorem from its axiom (`rfl` of the predicates, `MethodUnfold` of the entry). -/

def ServerServe_implSpecP (impl : val) (Q : HttpPreds GF) (H : HttpNet GF) : Prop := ServerServe_specOfP impl Q H

def Error_implSpecP (impl : val) (Q : HttpPreds GF) (H : HttpNet GF) : Prop :=
  ∀ (wr : GoInterface) (a : GoString) (R : HReq) (γk : GName) (msg : GoString) (code : w64),
    ⊢ {{ respWriterP Q H wr a R γk none [] ∗ □ (H.proto a).resp R γk code (msg ++ [W8 10]) ∗
          ⌜200 ≤ sint.Z code ∧ sint.Z code ≤ 999 ∧ sint.Z code ≠ 204 ∧ sint.Z code ≠ 304⌝ ∗
          hdrsReadyP Q H wr a R none }}
        (App (App (App (Val impl) (Val #wr)) (Val #msg))
          (Val #code))
      {{ RET #(); respWriterP Q H wr a R γk (some code) (msg ++ [W8 10]) }}

def NewRequest_implSpecP (impl : val) (Q : HttpPreds GF) : Prop :=
  ∀ (meth u : GoString) (body : GoInterface) (K : Body) (host path : GoString),
    (u = Q.urlOf host path ∨ (u = go!"http://" ++ host ++ path ∧ (path = go!"/leases" ∨ path = go!"/members/hashkv"))) →
    urlHostOk host → path.head? = some (W8 47) →
    (meth = go!"POST" ∨ meth = go!"GET") →
    ⊢ {{ bodyHas (GF := GF) body K }}
        (App (App (App (Val impl) (Val #meth)) (Val #u))
          (Val #body))
      {{ (r : Loc), RET (PairV #r #GoInterface.nil);
          reqOwnP Q r ⟨meth, host, path, [], K.bytes⟩ ∗ reqStreamP Q r K }}

def NewServeMux_implSpecP (impl : val) (Q : HttpPreds GF) : Prop :=
  ⊢ {{ (True : IProp GF) }}
      (App (Val impl) (Val #()))
    {{ (m : Loc), RET #m; Q.muxOwn m [] }}

/-- The descriptor shared with the context's Done method. Only that
method's channel or the copied Cancel field can close the request. -/
def cancelFromDone (ctx : GoInterfaceOk) (ch : GoChan) : IProp GF :=
  iprop(∃ (cd : context.ContextDesc (IProp GF)) (γch : ChanNames),
    (□ (∀ Φ : val → IProp GF, True -∗
      ▷ (∀ (d : GoChan) (γd : ChanNames), context.isContextDone cd d γd -∗ Φ #d) -∗
      WP (App (Val #(methods ctx.ty go!"Done" ctx.v)) (Val #())) {{ Φ }})) ∗
    context.isContextDone cd ch γch)

/-- Request.WithContext makes a fresh shallow copy (request.go:373-381).
The old request is consumed. Hand out the copy's Cancel exactly once,
before transfer to the transport, so the peer hash client can install
its Done channel. The close keeps the header map separate for Set. -/
def WithContext_implSpecP (impl : val) (Q : HttpPreds GF) : Prop :=
  ∀ (r : Loc) (R : HReq) (K : Body) (ctx : GoInterfaceOk),
    ⊢ {{ reqOwnP Q r R ∗ reqStreamP Q r K }}
        (App (App (Val impl) (Val #r))
          (Val #(GoInterface.ok ctx)))
      {{ (r' : Loc), RET #r';
          reqStreamP Q r' K ∗ reqCtxP Q r' ctx ∗
          ∃ (hm : Loc) (old : GoChan),
            reqF go!"Header" r' ↦□ hm ∗ hdrOwn hm R.hdr ∗ ⌜hdrsCanon R.hdr⌝ ∗
            reqF go!"Cancel" r' ↦ old ∗
            (∀ ch : GoChan, reqF go!"Cancel" r' ↦ ch -∗
              (⌜ch = old⌝ ∨ cancelFromDone ctx ch) -∗
              |==> reqRestP Q r' R) }}

def ClientGet_implSpecP (impl : val) (Q : HttpPreds GF) (H : HttpNet GF) : Prop :=
  ∀ (c : Loc) (rt : GoInterface) (ti : GoInterfaceOk) (tmo : w64) (cr : GoFunc) (a path : GoString),
    rt = GoInterface.ok ti → ti.ty = go.GoType.PointerType _root_.Perennial.net.http.Transport.ty →
    urlHostOk a → path.head? = some (W8 47) → urlPathPlain path →
    ¬ go!"/members/promote/" <+: path →
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗ clientAt c rt tmo cr ∗ redirLastOk cr ∗
          roundTripperOkP Q H rt ∗ httpProtoAtP Q a (H.proto a) }}
        (App (App (Val impl) (Val #c))
          (Val #(go!"http://" ++ a ++ path)))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          ⌜err ≠ GoInterface.nil⌝ ∗ errStrOk err ∨
          ⌜err = GoInterface.nil⌝ ∗ ∃ (γk : GName) (st : w64) (rd : GoInterface),
            respAt resp st rd (fun hc => ∃ hs, (H.proto a).rhdr (getReq a path) hs ∧ srvView hs hc) ∗
            (□ ∃ w, (H.proto a).resp (getReq a path) γk st w) ∗
            respReaderP Q H rd (getReq a path) γk st [] ∗ respCloserP Q rd }}

def Handle_implSpecP (impl : val) (Q : HttpPreds GF) : Prop :=
  ∀ (m : Loc) (regs : List (GoString × GoInterface)) (pat : GoString) (h : GoInterface),
    ⊢ {{ Q.muxOwn m regs ∗ ⌜litPathPat pat ∧ handlerRegOk h ∧ pat ∉ regs.map Prod.fst⌝ }}
        (App (App (App (Val impl) (Val #m)) (Val #pat)) (Val #h))
      {{ RET #(); Q.muxOwn m (regs ++ [(pat, h)]) }}

def HandleFunc_implSpecP (impl : val) (Q : HttpPreds GF) : Prop :=
  _root_.Perennial.net.http.godebugHttpmuxgo121 ≠ go!"1" →
  ∀ (m : Loc) (regs : List (GoString × GoInterface)) (pat : GoString) (f : GoFunc),
    ⊢ {{ Q.muxOwn m regs ∗ ⌜litPathPat pat ∧ f ≠ func.nil ∧ pat ∉ regs.map Prod.fst⌝ }}
        (App (App (App (Val impl) (Val #m)) (Val #pat)) (Val #f))
      {{ RET #(); Q.muxOwn m (regs ++ [(pat, interface.mkOk _root_.Perennial.net.http.HandlerFunc.ty #f)]) }}

def CloseIdleConnections_implSpecP (impl : val) (Q : HttpPreds GF) : Prop :=
  ∀ tr : Loc,
    ⊢ transportOkP Q tr -∗
      {{ True }} (App (App (Val impl) (Val #tr)) (Val #())) {{ RET #(); True }}

def respWrite_implSpecP (impl : val) (Q : HttpPreds GF) (H : HttpNet GF) : Prop :=
  ∀ (wr : GoInterface) (wi : GoInterfaceOk) (a : GoString) (R : HReq) (γk : GName)
    (st : Option w64) (w : List w8) (b : GoSlice) (bs : List w8) (dq : DFrac),
    wr = GoInterface.ok wi → wi.ty = go.GoType.PointerType _root_.Perennial.net.http.response.ty →
    ⊢ {{ respWriterP Q H wr a R γk st w ∗ b ↦*{dq} bs ∗
          □ (H.proto a).resp R γk (st.getD (W64 200)) (w ++ bs) ∗ hdrsReadyP Q H wr a R st }}
        (App (App (Val impl) (Val wi.v)) (Val #b))
      {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
          ∃ k : Nat, b ↦*{dq} bs ∗ respWriterP Q H wr a R γk (some (st.getD (W64 200))) (w ++ bs.take k) ∗
          ⌜sint.Z n = k ∧ k ≤ bs.length ∧ (err = GoInterface.nil → k = bs.length)⌝ ∗ errStrOk err }}

def respWriteHeader_implSpecP (impl : val) (Q : HttpPreds GF) (H : HttpNet GF) : Prop :=
  ∀ (wr : GoInterface) (wi : GoInterfaceOk) (a : GoString) (R : HReq) (γk : GName) (st : w64),
    wr = GoInterface.ok wi → wi.ty = go.GoType.PointerType _root_.Perennial.net.http.response.ty →
    ⊢ {{ respWriterP Q H wr a R γk none [] ∗ □ (H.proto a).resp R γk st [] ∗
          ⌜200 ≤ sint.Z st ∧ sint.Z st ≤ 999⌝ ∗ hdrsReadyP Q H wr a R none }}
        (App (App (Val impl) (Val wi.v)) (Val #st))
      {{ RET #(); respWriterP Q H wr a R γk (some st) [] }}

def RespHeader_implSpecP (impl : val) (Q : HttpPreds GF) : Prop :=
  ∀ (wr : GoInterface) (wi : GoInterfaceOk) (hs : List (GoString × GoString)),
    wr = GoInterface.ok wi → wi.ty = go.GoType.PointerType _root_.Perennial.net.http.response.ty →
    ⊢ {{ respHdrsP Q wr hs }}
        (App (App (Val impl) (Val wi.v)) (Val #()))
      {{ (hm : Loc), RET #hm; hdrOwn hm hs ∗ (∀ hs', hdrOwn hm hs' -∗ respHdrsP Q wr hs') }}

/-- `requestTooLarge_typedSpec` of the body `impl`, over the predicates `Q` (as H0's `_implSpecP`s). -/
def requestTooLarge_implSpecP (impl : val) (Q : HttpPreds GF) : Prop :=
  ∀ (wr : GoInterface) (wi : GoInterfaceOk) (hs : List (GoString × GoString)),
    wr = GoInterface.ok wi → wi.ty = go.GoType.PointerType _root_.Perennial.net.http.response.ty →
    ⊢ {{ respHdrsP Q wr hs }}
        (App (App (Val impl) (Val wi.v)) (Val #()))
      {{ RET #(); ∃ hs' : List (GoString × GoString), respHdrsP Q wr hs' ∗
          ⌜hs' = hs ∨ hs' = hdrSet hs go!"Connection" go!"close"⌝ }}

def Flush_implSpecP (impl : val) (Q : HttpPreds GF) (H : HttpNet GF) : Prop :=
  ∀ (wr : GoInterface) (wi : GoInterfaceOk) (a : GoString) (R : HReq) (γk : GName)
    (st : Option w64) (w : List w8),
    wr = GoInterface.ok wi → wi.ty = go.GoType.PointerType _root_.Perennial.net.http.response.ty → st.isSome →
    ⊢ {{ respWriterP Q H wr a R γk st w }}
        (App (App (Val impl) (Val wi.v)) (Val #()))
      {{ RET #(); respWriterP Q H wr a R γk st w }}

/-- **`(*response).SetReadDeadline`** of a writer the server made (2026-12-28; see `respSetReadDeadline_implOk`): while
the caller owns the writer it learns, for good, that a call with any deadline returns some error value. -/
def respSetReadDeadline_implSpecP (impl : val) (Q : HttpPreds GF) (H : HttpNet GF) : Prop :=
  ∀ (wr : GoInterface) (wi : GoInterfaceOk) (a : GoString) (R : HReq) (γk : GName)
    (st : Option w64) (w : List w8),
    wr = GoInterface.ok wi → wi.ty = go.GoType.PointerType _root_.Perennial.net.http.response.ty →
    respWriterP Q H wr a R γk st w ⊢ respWriterP Q H wr a R γk st w ∗
      □ ∀ dl : _root_.Perennial.time.Time,
        {{ True }} (App (App (Val impl) (Val wi.v)) (Val #dl)) {{ (err : GoInterface), RET #err; True }}

def bodyRead_implSpec1P (impl : val) (t : go.GoType) (Q : HttpPreds GF) : Prop :=
  ∀ (rd : GoInterface) (ri : GoInterfaceOk) (R : HReq) (r : List w8) (p : GoSlice)
    (xs : List w8) (e : GoInterface),
    rd = GoInterface.ok ri → ri.ty = t →
    ⊢ {{ bodyReaderP Q rd R r ∗ p ↦* xs ∗ ioEOF e }}
        (App (App (Val impl) (Val ri.v)) (Val #p))
      {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
          ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length⌝ ∗
          p ↦* (ys ++ xs.drop ys.length) ∗
          ((⌜(err = GoInterface.nil ∨ err = e) ∧ r ++ ys <+: R.body ∧
              (err = e → r ++ ys = R.body)⌝ ∗ bodyReaderP Q rd R (r ++ ys)) ∨
            (⌜err ≠ GoInterface.nil ∧ err ≠ e⌝ ∗ bodyFailedP Q rd R (r ++ ys))) ∗
          io.errAt (fun _ err' => mbErrTree err') (r ++ ys) err ∗ ⌜io.ptrTyped err⌝ }}

def bodyRead_implSpecP (bImpl nImpl eImpl : val) (Q : HttpPreds GF) : Prop :=
  bodyRead_implSpec1P bImpl (go.GoType.PointerType _root_.Perennial.net.http.body.ty) Q ∧ bodyRead_implSpec1P nImpl _root_.Perennial.net.http.noBody.ty Q ∧
    bodyRead_implSpec1P eImpl (go.GoType.PointerType _root_.Perennial.net.http.expectContinueReader.ty) Q

def ReqBodyClose_implSpec1P (impl : val) (t : go.GoType) (Q : HttpPreds GF) : Prop :=
  ∀ (rd : GoInterface) (ri : GoInterfaceOk) (R : HReq) (r : List w8),
    rd = GoInterface.ok ri → ri.ty = t →
    ⊢ {{ bodyReaderP Q rd R r ∨ bodyFailedP Q rd R r }}
        (App (App (Val impl) (Val ri.v)) (Val #()))
      {{ (err : GoInterface), RET #err; errStrOk err }}

def ReqBodyClose_implSpecP (bImpl nImpl eImpl : val) (Q : HttpPreds GF) : Prop :=
  ReqBodyClose_implSpec1P bImpl (go.GoType.PointerType _root_.Perennial.net.http.body.ty) Q ∧ ReqBodyClose_implSpec1P nImpl _root_.Perennial.net.http.noBody.ty Q ∧
    ReqBodyClose_implSpec1P eImpl (go.GoType.PointerType _root_.Perennial.net.http.expectContinueReader.ty) Q

def bodyStreamRead_implSpec1P (impl : val) (t : go.GoType) (Q : HttpPreds GF) : Prop :=
  ∀ (rd : GoInterface) (ri : GoInterfaceOk) (Pre Φ : List w8 → Prop) (r : List w8) (p : GoSlice)
    (xs : List w8) (e : GoInterface),
    rd = GoInterface.ok ri → ri.ty = t →
    ⊢ {{ bodyStreamP Q rd Pre Φ r ∗ p ↦* xs ∗ ioEOF e }}
        (App (App (Val impl) (Val ri.v)) (Val #p))
      {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
          ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ Pre (r ++ ys) ∧ (err = e → Φ (r ++ ys))⌝ ∗
          p ↦* (ys ++ xs.drop ys.length) ∗ bodyStreamP Q rd Pre Φ (r ++ ys) ∗ errStrOk err ∗
          ⌜_root_.Perennial.io.ptrTyped err⌝ }}

def bodyStreamRead_implSpecP (bImpl nImpl eImpl : val) (Q : HttpPreds GF) : Prop :=
  bodyStreamRead_implSpec1P bImpl (go.GoType.PointerType _root_.Perennial.net.http.body.ty) Q ∧ bodyStreamRead_implSpec1P nImpl _root_.Perennial.net.http.noBody.ty Q ∧
    bodyStreamRead_implSpec1P eImpl (go.GoType.PointerType _root_.Perennial.net.http.expectContinueReader.ty) Q

/-! The client-side consumer specs over the pinned bodies (etcd-grove#94 pinH H0 on pinB r3, 2026-12-16): `X_typedSpec`
with the method call replaced by the body `impl` applied to the receiver, one per type of `cliBodyTyOk`. -/

def respRead_implSpec1P (impl : val) (t : go.GoType) (Q : HttpPreds GF) (H : HttpNet GF) : Prop :=
  ∀ (rd : GoInterface) (ri : GoInterfaceOk) (R : HReq) (γk : GName) (st : w64) (r : List w8)
    (p : GoSlice) (xs : List w8) (eof : GoInterface),
    rd = GoInterface.ok ri → ri.ty = t →
    ⊢ {{ respReaderP Q H rd R γk st r ∗ p ↦* xs ∗ globalAddr _root_.Perennial.io.EOF ↦□ eof }}
        (App (App (Val impl) (Val ri.v)) (Val #p))
      {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
          ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length⌝ ∗
          (□ ∃ w, ⌜r ++ ys <+: w⌝ ∗ (H.proto R.host).resp R γk st w) ∗
          p ↦* (ys ++ xs.drop ys.length) ∗ respReaderP Q H rd R γk st (r ++ ys) ∗
          errStrOk err ∗ readErrOfP Q rd err ∗ ⌜io.ptrTyped err⌝ ∗
          (⌜err = eof ∧ R.meth ≠ go!"HEAD" ∧ R.meth ≠ go!"CONNECT"⌝ →
            □ (H.proto R.host).resp R γk st (r ++ ys)) }}

def respRead_implSpecP (nImpl bImpl eImpl gImpl cImpl : val) (Q : HttpPreds GF) (H : HttpNet GF) : Prop :=
  respRead_implSpec1P nImpl (_root_.Perennial.net.http.noBody.ty) Q H ∧
    respRead_implSpec1P bImpl (go.GoType.PointerType _root_.Perennial.net.http.body.ty) Q H ∧
    respRead_implSpec1P eImpl (go.GoType.PointerType _root_.Perennial.net.http.bodyEOFSignal.ty) Q H ∧
    respRead_implSpec1P gImpl (go.GoType.PointerType _root_.Perennial.net.http.gzipReader.ty) Q H ∧
    respRead_implSpec1P cImpl (go.GoType.PointerType _root_.Perennial.net.http.cancelTimerBody.ty) Q H

def ReadAll_any_specP (Q : HttpPreds GF) : Prop :=
  ∀ (rd : GoInterface),
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ respReadAnyP Q rd }}
        (App (Val (@! _root_.Perennial.io.ReadAll)) (Val #rd))
      {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
          ∃ bs : List w8, sl ↦* bs ∗ errStrOk err ∗ netErrP Q err }}

def ReadAll_resp_specP (Q : HttpPreds GF) (H : HttpNet GF) : Prop :=
  ∀ (rd : GoInterface) (R : HReq) (γk : GName) (st : w64),
    ⊢ {{ respReaderP Q H rd R γk st [] }}
        (App (Val (@! _root_.Perennial.io.ReadAll)) (Val #rd))
      {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
          ∃ bs : List w8, sl ↦* bs ∗ respReaderP Q H rd R γk st bs ∗ errStrOk err ∗
            □ ∃ w, ⌜bs <+: w⌝ ∗ (H.proto R.host).resp R γk st w }}

def RespClose_implSpec1P (impl : val) (t : go.GoType) (Q : HttpPreds GF) (H : HttpNet GF) : Prop :=
  ∀ (rd : GoInterface) (ri : GoInterfaceOk) (R : HReq) (γk : GName) (st : w64) (r : List w8),
    rd = GoInterface.ok ri → ri.ty = t →
    ⊢ {{ respReaderP Q H rd R γk st r }}
        (App (App (Val impl) (Val ri.v)) (Val #()))
      {{ (err : GoInterface), RET #err; True }}

def RespClose_implSpecP (nImpl bImpl eImpl gImpl cImpl : val) (Q : HttpPreds GF) (H : HttpNet GF) : Prop :=
  RespClose_implSpec1P nImpl (_root_.Perennial.net.http.noBody.ty) Q H ∧
    RespClose_implSpec1P bImpl (go.GoType.PointerType _root_.Perennial.net.http.body.ty) Q H ∧
    RespClose_implSpec1P eImpl (go.GoType.PointerType _root_.Perennial.net.http.bodyEOFSignal.ty) Q H ∧
    RespClose_implSpec1P gImpl (go.GoType.PointerType _root_.Perennial.net.http.gzipReader.ty) Q H ∧
    RespClose_implSpec1P cImpl (go.GoType.PointerType _root_.Perennial.net.http.cancelTimerBody.ty) Q H

def RespCloseAny_implSpec1P (impl : val) (t : go.GoType) (Q : HttpPreds GF) : Prop :=
  ∀ (rd : GoInterface) (ri : GoInterfaceOk),
    rd = GoInterface.ok ri → ri.ty = t →
    ⊢ {{ respCloserP Q rd }}
        (App (App (Val impl) (Val ri.v)) (Val #()))
      {{ (err : GoInterface), RET #err; errStrOk err }}

def RespCloseAny_implSpecP (nImpl bImpl eImpl gImpl cImpl : val) (Q : HttpPreds GF) : Prop :=
  RespCloseAny_implSpec1P nImpl (_root_.Perennial.net.http.noBody.ty) Q ∧
    RespCloseAny_implSpec1P bImpl (go.GoType.PointerType _root_.Perennial.net.http.body.ty) Q ∧
    RespCloseAny_implSpec1P eImpl (go.GoType.PointerType _root_.Perennial.net.http.bodyEOFSignal.ty) Q ∧
    RespCloseAny_implSpec1P gImpl (go.GoType.PointerType _root_.Perennial.net.http.gzipReader.ty) Q ∧
    RespCloseAny_implSpec1P cImpl (go.GoType.PointerType _root_.Perennial.net.http.cancelTimerBody.ty) Q

def URLString_specP (Q : HttpPreds GF) : Prop :=
  ∀ (p : Loc) (dq : DFrac) (u : _root_.Perennial.net.url.URL),
    u.Scheme' = go!"http" → u.Opaque' = "" → u.User' = null → u.Fragment' = "" →
    u.RawQuery' = "" → u.RawPath' = "" → u.RawFragment' = "" → u.ForceQuery' = false →
    u.OmitHost' = false →
    ⊢ {{ (isPkgInit (PROP := IProp GF) pkg_id.net.url ∗ p ↦{dq} u : IProp GF) }}
        (App (Val (p @!! go.GoType.PointerType _root_.Perennial.net.url.URL.ty @!! go!"String"))
          (Val #()))
      {{ RET #(Q.urlOf u.Host' u.Path'); p ↦{dq} u }}

def reqURL_specP (Q : HttpPreds GF) : Prop :=
  ∀ (r : Loc) (R : HReq),
    reqRestP Q r R ⊢ reqRestP Q r R ∗
      ∃ (up : Loc) (u : _root_.Perennial.net.url.URL), reqF go!"URL" r ↦□ up ∗ up ↦□ u

def mux_handlerOk_specP (Q : HttpPreds GF) (H : HttpNet GF) : Prop :=
  _root_.Perennial.net.http.godebugHttpmuxgo121 ≠ go!"1" →
  ∀ (m : Loc) (regs : List (GoString × GoInterface)) (a : GoString) (Rs : IProp GF),
    ⊢ Q.muxOwn m regs -∗
      ([∗list] reg ∈ regs, handlerForP Q H a Rs (regs.map Prod.fst) reg.1 reg.2) -∗
      (□ ∀ (R : HReq) (γk : GName) (w : List w8),
        ⌜muxRoute (regs.map Prod.fst) R = none⌝ → (H.proto a).req R γk -∗
          (⌜w = notFoundBody⌝ → (H.proto a).resp R γk (W64 404) w) ∗
          (⌜muxRedirects (regs.map Prod.fst) R = true ∧ muxRedirBody w⌝ → (H.proto a).resp R γk (W64 307) w)) -∗
      ⌜∀ (R : HReq) (loc : GoString), muxRoute (regs.map Prod.fst) R = none →
        (H.proto a).rhdr R [] ∧ (H.proto a).rhdr R (hdrSet [] go!"Location" loc)⌝ -∗
      handlerOkP Q H a Rs (interface.mkOk (go.GoType.PointerType
        _root_.Perennial.net.http.ServeMux.ty) #m)

end predSpecs

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Reservation of an address** (a theorem over the net extension; #84 S3, 2026-12-04,
`notes/net-http-multimachine-axioms.md` §1.1): the right to listen at `a` (`netAddrFree a`: the claim and `a` unset)
gives `a`'s HTTP protocol `P` (`httpProtoAtG`, set by `http_set_proto` at a fresh registry of the net library) and the
right to listen at `a` reserved for HTTP (`httpAddrFree`, what `net.Listen.specHttp` takes), of a protocol that
admits the server's own answers and the names-only clients' requests.

Until 2026-12-04 a theorem over the axiom `reserve` (D39a, 2026-10-23), which took the exclusive right
`httpProtoFree a` (from program start, single-process only) and gave the opaque `httpProtoAt a P` and the right to
serve `httpProtoOwn a P`, of an address whose net protocols were already net/http's (`httpAddrNet a`, since
2026-11-24, `examples/axiomcx/httpreserve/`; of a protocol with `srvOk` since 2026-11-14,
`examples/premisefix/httpsrvstatus`, and `namesOnlyOk` since 2026-12-03, `examples/axiomcx/renewhttpanyurl/`). The net
extension's `addrUnset a` is already exclusive per address and global, so the registry now rides on it: those
counterexamples fail at `http_set_proto`, which spends `a`'s pending set, and `httpProtoFree`, `reserve` and the
opaque `httpProtoAtRaw`/`httpProtoOwn` are gone. -/
theorem reserveAddr (E : CoPset) (a : GoString) (P : Proto GF) (hP : P.srvOk) (hN : P.namesOnlyOk) :
    ⊢ netAddrFree (hG := hG) a ={E}=∗
      httpProtoAtG (Gg := hG.goose_globalGS) a P ∗ httpAddrFree (hG := hG) a := by
  iintro Hf
  unfold netAddrFree
  icases Hf with ⟨Hc, %hX, Hu⟩
  haveI : HasExt Net.netExt := hX
  imod Net.netProto_alloc (Gg := hG.goose_globalGS) E with ⟨%π, #Hreg⟩
  imod http_set_proto (Gg := hG.goose_globalGS) (π := π) E a P hP hN $$ Hreg Hu with #Hp
  imodintro
  iunfold httpAddrFree
  iframe Hc Hp
  iunfold httpAddrNet
  iexists P
  iexact Hp

/-- **`reserveAddr`, for a client in this process** (#84 S3, 2026-12-04): with the address dialed directly
(`proxyOk a`, a loopback literal of program start's), the client-side fact `httpProtoAt a P` too, derived from the
one `httpProtoAtG a P` the reservation set. -/
theorem reserveAddr_at (E : CoPset) (a : GoString) (P : Proto GF) (hP : P.srvOk) (hN : P.namesOnlyOk) :
    ⊢ netAddrFree (hG := hG) a -∗ proxyOk (hG := hG) a ={E}=∗
      httpProtoAt a P ∗ httpAddrFree (hG := hG) a ∗ httpProtoAtG (Gg := hG.goose_globalGS) a P := by
  iintro Ha #Hx
  imod reserveAddr E a P hP hN $$ Ha with ⟨#Hp, Ha⟩
  imodintro
  iframe Ha Hp
  iunfold httpProtoAt
  iframe Hp Hx

/-- **`(*http.Server).Serve(l)`** (go1.27.3 `net/http/server.go:3529`): it serves each request that arrives on a connection
`l` accepts with the server's handler, on the connection's goroutine, and returns an error if it returns.

(real start-up, T2a, 2026-12-24) In place of the axiom `Serve_implOk` of the function `http.Serve`, whose body
(`(&Server{Handler: h}).Serve(l)`) is translated since, so that its specs are theorems (`Serve_sharedOk`, `Serve_ok`). It says
more: the server may have timeouts, an error log and HTTP/2 settings (`httpSrvCfgOk`), and `l` may be any listener that meets
the contract `lisServe` (`httpLisServeP`), which says what this function asks of it and of its connections, by the source
(`Proof/net/ListenerOk.lean`'s header). Why it is true of Go, case by case: `notes/axiom-review/serve-any-listener.md`.

Another thread may close `l`: `Serve` then returns `Accept`'s error (#102 item 6, `Serve_sharedSpecOf`). An `Accept` error
that is temporary is logged and retried.

**Its soundness depends on two seals**, `Proof/net/ListenerServe.lean`'s and `Proof/net/ListenerOk.lean`'s, which the kernel
does not check: `etc/import-all-check.py` does (`etc/gates.sh`, CI). A proof that sees inside could accept from `l` beside
`Serve` (`notes/axiom-review/http-serve-close.md`).

A connection whose `Read` failed must keep failing until the server sets its read deadline again (`RdSt.failed`): the header parser drops a
`Read` error and reads on. etcd's `timeoutConn` with a read timeout meets that since the fork's 886590a69, which keeps the error
(`issues/etcd-peer-read-timeout-truncated-header.md`).

**etcd's peer port, as `embed` builds it** (`embed/etcd.go:598-604`: cmux over transport's timeout listener with a 5 s read timeout): the timeout
listener meets the contract since the fork's 886590a69 (`transport.NewListenerWithOpts.spec`); `servePeers` itself is not proved.

**Not covered: HTTP/1 clients of etcd's client port** (`embed/serve.go:207`: cmux's `Match(HTTP1())`). `cmux.HTTP1.spec` has no proof and says
nothing of a client that speaks HTTP/1, and an address has one protocol, http's or grpc's, so one that serves both kinds of client has none here.

**Limit: it says nothing about a handler that reaches `(*response).EnableFullDuplex` or `(*response).SetReadDeadline`**, after which the server
may read on where a `Read` failed (`examples/stdlib/servelis/failedread_test.go`). Neither has a translation, model or spec, and
`etc/response-readfrom-check.py` fails if one appears.

**Limit: it says nothing about a handler that reaches `(*response).ReadFrom`** (go1.27.3 `server.go:609`: `io.Copy` to the
response writer, `http.ServeContent`). That method ignores a failed write of the header and can then send the body as the
response, on a listener that meets the contract (`connOptOk`, `Proof/net/ListenerOk.lean`; `examples/stdlib/servelis/readfrom_test.go`),
so the client would read a response the handler never made. No proof reaches it today: the method has no translation, model or
spec, and the specs of `io.Copy` exclude such a destination. Any future spec of it, or of `io.Copy` to a response writer, must
revisit the contract; `etc/response-readfrom-check.py` fails if one appears.

**Limit: it says nothing about a server with a nil `ErrorLog` in a program that gave the standard logger a writer that panics**
(`log.SetOutput`). The server then logs through `log.Printf`, for one when a handler panics, which `handlerOk` allows, and the writer's
panic ends the process. The old axiom had the same gap.

**None of these limits is a premise**: `handlerOkP` does not exclude the three methods, nor `httpSrvCfgOk` the logger. What keeps them out is
that no proof can run the calls. For the methods: they have no table entry, model or spec, and `etc/response-readfrom-check.py` fails if
one appears, or a claim about one of the functions it lists as reaching them (a list made by hand from Go's source). For the logger: `log.SetOutput` and the other functions
that change its writer (`log.Default`, `log.Writer`, `slog.SetDefault`, zap's `RedirectStdLog`, ...) have no translation, model or spec that
gives it, and nothing gives a proof the standard logger's memory; `etc/stdlog-check.py` fails if something may. This axiom must then ask that
a nil `ErrorLog` comes with a standard logger whose writer does not panic.

Stated over the literal record of the sealed predicates and the opaque body, so that it names each opaque it speaks of (pin
gate G-6). The postcondition says nothing of the error; in Go it is not nil. -/
axiom ServerServe_implOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) :
    ServerServe_implSpecP _root_.Perennial.net.http.Server.Serve.impl (httpPredsLit : HttpPreds GF) H

/-- A request body's `Read` (`bodyRead_spec`): Go's server body reader of a request's
`Content-Length` or chunked body; a body cut short is `io.ErrUnexpectedEOF`, not `EOF`.  (etcd-grove#94 batch S http2, 2026-12-16)
Typed (`bodyRead_typedSpec`): its body a `*body`, `noBody` or `*expectContinueReader` (`srvBodyTyOk`), whose method the `Assumptions` pin (goose `trusted`);
`bodyRead_ok` is a theorem from it (`notes/axiom-review/pinS-http2.md`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `bodyRead_typedOk`. -/
axiom bodyRead_implOk [_root_.Perennial.net.http.Assumptions] :
    bodyRead_implSpecP _root_.Perennial.net.http.body.Read.impl _root_.Perennial.net.http.noBody.Read.impl _root_.Perennial.net.http.expectContinueReader.Read.impl
      (httpPredsLit : HttpPreds GF)

/-- (D42, rafthttp stage 7e: the snapshot handler's) A streamed request body's `Read`
(`bodyStreamRead_spec`): Go's server reader of a chunked body, whose bytes are a prefix of what the
client's reader yielded, `EOF` only where its stream ended (the file header's physical assumption,
`Boundary.lean`). (#88 F1, 2026-12-06) It also keeps `bodyStream`'s `copyReadsOnly` clause: a body that
has yielded a byte is read by `io.Copy` only through `Read` (true of go1.27.3's server bodies:
`bodyStream`'s docstring; `examples/axiomcx/srvbodytypes`).  (etcd-grove#94 batch S http2, 2026-12-16)
Typed (`bodyStreamRead_typedSpec`): its body a `*body`, `noBody` or `*expectContinueReader` (`srvBodyTyOk`), whose method the `Assumptions` pin (goose `trusted`);
`bodyStreamRead_ok` is a theorem from it (`notes/axiom-review/pinS-http2.md`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `bodyStreamRead_typedOk`. -/
axiom bodyStreamRead_implOk [_root_.Perennial.net.http.Assumptions] :
    bodyStreamRead_implSpecP _root_.Perennial.net.http.body.Read.impl _root_.Perennial.net.http.noBody.Read.impl _root_.Perennial.net.http.expectContinueReader.Read.impl
      (httpPredsLit : HttpPreds GF)


/-- `(*response).requestTooLarge()` (`requestTooLarge_typedSpec`; etcd-grove#94 pinB4, 2026-12-16, coordinator-E
7778942194): go1.27.3 `net/http/server.go:566-572` sets `Connection: close` in the handler's header map unless the
header was already written, and two `*response` fields `respHdrs` does not see. Goose `trusted` (`response`'s type is not
translated); the `Assumptions` pin `*response`'s method to `response.requestTooLarge.impl`. Its one caller is
`maxBytesReader.Read` (translated, `request.go:1262-1268`), past its limit; Go check of both paths
(`examples/axiomcx/requesttoolarge`). Replaces `MaxBytesReader.wp_proofImplOk` (now a theorem over the translated
`MaxBytesReader` and `maxBytesReader.Read`).
(Stated, as H0's axioms, over the literal record of the sealed predicates and the opaque body, so that it names the
opaques it speaks of, pin gate G-6; `requestTooLarge_typedOk` is the theorem from it.) -/
axiom requestTooLarge_implOk [_root_.Perennial.net.http.Assumptions] :
    requestTooLarge_implSpecP _root_.Perennial.net.http.response.requestTooLarge.impl (httpPredsLit : HttpPreds GF)

/-- A request body's `Close()` (`ReqBodyClose_spec`; #85 R4, approved by Upamanyu, #85 7400889674).  (etcd-grove#94 batch S http2, 2026-12-16)
Typed (`ReqBodyClose_typedSpec`): its body a `*body`, `noBody` or `*expectContinueReader` (`srvBodyTyOk`), whose method the `Assumptions` pin (goose `trusted`, `noBody.Close` translated);
`ReqBodyClose_ok` is a theorem from it (`notes/axiom-review/pinS-http2.md`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `ReqBodyClose_typedOk`. -/
axiom ReqBodyClose_implOk [_root_.Perennial.net.http.Assumptions] :
    ReqBodyClose_implSpecP _root_.Perennial.net.http.body.Close.impl _root_.Perennial.net.http.noBody.Close.impl _root_.Perennial.net.http.expectContinueReader.Close.impl
      (httpPredsLit : HttpPreds GF)

/-- `ResponseWriter.WriteHeader` of a final status (`respWriteHeader_spec`).  (etcd-grove#94 batch S http2, 2026-12-16)
Typed (`respWriteHeader_typedSpec`): its writer a `*response`, whose method the `Assumptions` pin (goose `trusted`);
`respWriteHeader_ok` is a theorem from it (`notes/axiom-review/pinS-http2.md`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `respWriteHeader_typedOk`. -/
axiom respWriteHeader_implOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) :
    respWriteHeader_implSpecP _root_.Perennial.net.http.response.WriteHeader.impl (httpPredsLit : HttpPreds GF) H

/-- `ResponseWriter.Header()` before the commit (`RespHeader_spec`): the writer's header map, lent.  (etcd-grove#94 batch S http2, 2026-12-16)
Typed (`RespHeader_typedSpec`): its writer a `*response`, whose method the `Assumptions` pin (goose `trusted`);
`RespHeader_ok` is a theorem from it (`notes/axiom-review/pinS-http2.md`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `RespHeader_typedOk`. -/
axiom RespHeader_implOk [_root_.Perennial.net.http.Assumptions] :
    RespHeader_implSpecP _root_.Perennial.net.http.response.Header.impl (httpPredsLit : HttpPreds GF)

/-- `io.ReadAll` of a prefix reader (`ReadAll_spec`): it reads until `EOF` or an error. -/
axiom ReadAll_ok [_root_.Perennial.io.Assumptions] : ReadAll_spec (GF := GF)

/-- `Flusher.Flush` of a response writer (`Flush_spec`).  (etcd-grove#94 batch S http2, 2026-12-16)
Typed (`Flush_typedSpec`): its writer a `*response`, whose method the `Assumptions` pin (goose `trusted`);
`Flush_ok` is a theorem from it (`notes/axiom-review/pinS-http2.md`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `Flush_typedOk`. -/
axiom Flush_implOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) :
    Flush_implSpecP _root_.Perennial.net.http.response.Flush.impl (httpPredsLit : HttpPreds GF) H

/-- `(*response).SetReadDeadline(t)` of a server's response writer (2026-12-28): it returns, with any error value. go1.27.3
`net/http/server.go:501-503`: `return c.conn.rwc.SetReadDeadline(deadline)`. The writer's owner knows it is a `*response`
`readRequest` made (`server.go:1105`), whose `conn` and `conn.rwc` are set there and never cleared, so nothing panics; a
`net.Conn`'s `SetReadDeadline` may be called by several goroutines at once and on a closed connection (it then returns an
error), so the claim is persistent. Nothing is claimed of what the deadline does to the reads. -/
axiom respSetReadDeadline_implOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) :
    respSetReadDeadline_implSpecP _root_.Perennial.net.http.response.SetReadDeadline.impl (httpPredsLit : HttpPreds GF) H

/-- `http.Error` (`Error_spec`): its headers, `WriteHeader(code)`, `fmt.Fprintln(w, msg)`.
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `Error_implOk_lit`. -/
axiom Error_implOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) :
    Error_implSpecP _root_.Perennial.net.http.Error.impl (httpPredsLit : HttpPreds GF) H

/-- `Request.WithContext` (`WithContext_spec`): a shallow copy with the context.
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `WithContext_implOk_lit`. -/
axiom WithContext_implOk [_root_.Perennial.net.http.Assumptions] :
    WithContext_implSpecP _root_.Perennial.net.http.Request.WithContext.impl (httpPredsLit : HttpPreds GF)

/-- `io.ReadAll` of a response body (`ReadAll_resp_spec`).
(etcd-grove#94 pinH H1v, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`), so that
the statement names each opaque it speaks of (pin gate G-6, as H0 did for the others); the old statement is the
theorem `ReadAll_resp_ok`. -/
axiom ReadAll_resp_okP [_root_.Perennial.io.Assumptions] (H : HttpNet GF) :
    ReadAll_resp_specP (httpPredsLit : HttpPreds GF) H

/-- `ReadAll_resp_okP` at its old statement, `ReadAll_resp_spec` (`rfl` of the predicates). -/
theorem ReadAll_resp_ok [_root_.Perennial.io.Assumptions] (H : HttpNet GF) : ReadAll_resp_spec H :=
  ReadAll_resp_okP H

/-- A response body's `Read`, to `io.EOF` the whole body (`respRead_spec`; T1 (B) of `notes/ttlhttp-plan.md`).
(etcd-grove#94 batch B r3, 2026-12-16) Typed (`respRead_typedSpec`): its body a `noBody`, `*body`, `*bodyEOFSignal`,
`*gzipReader` or `*cancelTimerBody` (`cliBodyTyOk`), whose method the `Assumptions` pin (goose `trusted`); `respRead_ok`
is a theorem from it (`notes/axiom-review/pinB-r3.md`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `respRead_typedOk`. -/
axiom respRead_implOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) :
    respRead_implSpecP _root_.Perennial.net.http.noBody.Read.impl _root_.Perennial.net.http.body.Read.impl
      _root_.Perennial.net.http.bodyEOFSignal.Read.impl _root_.Perennial.net.http.gzipReader.Read.impl
      _root_.Perennial.net.http.cancelTimerBody.Read.impl
      (httpPredsLit : HttpPreds GF) H

/-- Dispatch shared reads only on a pinned client response body. -/
theorem respReadAny_of_ok [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) :
    respReadAny_of_spec H := by
  intro rd R γk st r
  iintro Hr
  ihave %ht := respReader_ty $$ Hr
  iunfold respReader at Hr
  icases Hr with ⟨Hr, -⟩
  iunfold respReaderChoice at Hr
  imod (and_elim_r (PROP := IProp GF)) $$ Hr with ⟨#Ha, Hd⟩
  imodintro
  iunfold respDrainImpl at Hd
  ihave #Hds := Hd
  isplitr
  · unfold respReadAny; imodintro; iexact Ha
  unfold respDrain
  imodintro
  iintro %ri %hr
  ihave ⟨%h0, Hb, He, Hg, Hc⟩ := Hds $$ %ri %hr
  isplitr
  · ipureintro; exact h0
  iintro %hne
  have hty := cliBodyTy_ok ht hr
  unfold _root_.Perennial.io.drainReader _root_.Perennial.io.drainRead
  imodintro
  iintro %p %xs
  rcases hty with hty|hty|hty|hty|hty
  · exact absurd hty hne
  · ihave Hread := Hb $$ %hty
    rw [hty]
    wp_start as Hpre
    wp_apply Hread $$ %p %xs [$Hpre]
    iexact HΦ
  · ihave Hread := He $$ %hty
    rw [hty]
    wp_start as Hpre
    wp_apply Hread $$ %p %xs [$Hpre]
    iexact HΦ
  · ihave Hread := Hg $$ %hty
    rw [hty]
    wp_start as Hpre
    wp_apply Hread $$ %p %xs [$Hpre]
    iexact HΦ
  · ihave Hread := Hc $$ %hty
    rw [hty]
    wp_start as Hpre
    wp_apply Hread $$ %p %xs [$Hpre]
    iexact HΦ

/-- `io.ReadAll` of a response body read without a guarantee (`ReadAll_any_spec`; stage 7d).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `ReadAll_any_ok`. -/
axiom ReadAll_any_okP [_root_.Perennial.io.Assumptions] : ReadAll_any_specP (httpPredsLit : HttpPreds GF)

/-- `ReadAll_any_okP` at its old statement, `ReadAll_any_spec` (`rfl` of the predicates). -/
theorem ReadAll_any_ok [_root_.Perennial.io.Assumptions] : ReadAll_any_spec (GF := GF) :=
  ReadAll_any_okP

/-- A response body's `Close` (`RespClose_spec`). (etcd-grove#94 batch B r3, 2026-12-16) Typed (`RespClose_typedSpec`):
its body of `cliBodyTyOk`, whose method the `Assumptions` pin (goose `trusted`, `noBody.Close` translated);
`RespClose_ok` is a theorem from it (`notes/axiom-review/pinB-r3.md`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `RespClose_typedOk`. -/
axiom RespClose_implOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) :
    RespClose_implSpecP _root_.Perennial.net.http.noBody.Close.impl _root_.Perennial.net.http.body.Close.impl
      _root_.Perennial.net.http.bodyEOFSignal.Close.impl _root_.Perennial.net.http.gzipReader.Close.impl
      _root_.Perennial.net.http.cancelTimerBody.Close.impl
      (httpPredsLit : HttpPreds GF) H

/-- (2026-10-23, stage 5e-3: the stream reader's `dial`) `http.NewRequest` (`NewRequest_spec`). Its host premise
`urlHostOk` is a grammar since hNS H7 N5 (2026-12-08, #84 7507725931 C; evidence `examples/premisefix/httphost`): every
grammar host keeps `Host = host`; it claims nothing about which listener the host reaches.
(lease 7(b) Phase B, 2026-12-19, coordinator-E #92 7856373158) Also of the literal URL `"http://" ++ host ++ "/leases"`
(`NewRequest_spec`'s docstring; evidence `examples/premisefix/httphost`).
(#99 gate, 2026-12-19, #99 7874298880) And of `"http://" ++ host ++ "/members/hashkv"` (`corrupt.go`'s `HashByRev`;
same evidence).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `NewRequest_implOk_lit`. -/
axiom NewRequest_implOk [_root_.Perennial.net.http.Assumptions] :
    NewRequest_implSpecP _root_.Perennial.net.http.NewRequest.impl (httpPredsLit : HttpPreds GF)

/-- (T1 of #85, 2026-12-04; approved, narrowed, by coordinator-E for Upamanyu, #85 7404301648, 7406929024)
`c.Get(url)` of a client built exactly as etcd's `getClusterFromRemotePeers` builds it (`ClientGet_spec`'s docstring;
evidence `examples/axiomcx/clientget/`, review `notes/axiom-review/http-clientget.md`). Its host premise `urlHostOk`
is a grammar since hNS H7 N5 (2026-12-08, #84 7507725931 C; `examples/premisefix/httphost`). Grammar hosts can alias
one listener (`127.0.0.1:0PORT`, `LocalHost:PORT`); what rules out an alias answering for a protocol is the premise
`httpProtoAt a`, whose only producer `addr_set_proto` spends `addrUnset a`, given only by `addrs_start` under the
canonical `Net.addrOk`.
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `ClientGet_implOk_lit`. -/
axiom ClientGet_implOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) :
    ClientGet_implSpecP _root_.Perennial.net.http.Client.Get.impl (httpPredsLit : HttpPreds GF) H

/-- (stage 5e-3) `url.URL.String` of a plain URL (`URLString_spec`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `URLString_ok`. -/
axiom URLString_okP [_root_.Perennial.net.url.Assumptions] : URLString_specP (httpPredsLit : HttpPreds GF)

/-- `URLString_okP` at its old statement, `URLString_spec` (`rfl` of the predicates). -/
theorem URLString_ok [_root_.Perennial.net.url.Assumptions] : URLString_spec (GF := GF) :=
  URLString_okP

/-- (rafthttp stage 6e) a request's `URL` field, read-only (`reqURL_spec`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `reqURL_ok`. -/
axiom reqURL_okP : reqURL_specP (httpPredsLit : HttpPreds GF)

/-- `reqURL_okP` at its old statement, `reqURL_spec` (`rfl` of the predicates). -/
theorem reqURL_ok : reqURL_spec (GF := GF) :=
  reqURL_okP

/-- (rafthttp stage 6e) `url.URL.String` of any URL (`URLStringAny_spec`; restated 2026-10-27, D22
J-T: a URL of only `http` and a plain host renders as `http://` and the host). -/
axiom URLStringAny_ok [_root_.Perennial.net.url.Assumptions] : URLStringAny_spec (GF := GF)

/-- (2026-10-23, stage 5f: the stream writer's) `ResponseWriter.Write` (`respWrite_spec`): writes a
prefix of its bytes, all unless it fails (`io.Writer`'s contract).  (etcd-grove#94 batch S http2, 2026-12-16)
Typed (`respWrite_typedSpec`): its writer a `*response`, whose method the `Assumptions` pin (goose `trusted`);
`respWrite_ok` is a theorem from it (`notes/axiom-review/pinS-http2.md`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `respWrite_typedOk`. -/
axiom respWrite_implOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) :
    respWrite_implSpecP _root_.Perennial.net.http.response.Write.impl (httpPredsLit : HttpPreds GF) H

/-- (stage 5f: the stream reader's `stop`) a response body's `Close` from any goroutine
(`RespCloseAny_spec`; Go's body supports a `Close` concurrent with a `Read`). (etcd-grove#94 batch B r3, 2026-12-16)
Typed (`RespCloseAny_typedSpec`): its body of `cliBodyTyOk`, whose method the `Assumptions` pin; `RespCloseAny_ok` is a
theorem from it (`notes/axiom-review/pinB-r3.md`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `RespCloseAny_typedOk`. -/
axiom RespCloseAny_implOk [_root_.Perennial.net.http.Assumptions] :
    RespCloseAny_implSpecP _root_.Perennial.net.http.noBody.Close.impl _root_.Perennial.net.http.body.Close.impl
      _root_.Perennial.net.http.bodyEOFSignal.Close.impl _root_.Perennial.net.http.gzipReader.Close.impl
      _root_.Perennial.net.http.cancelTimerBody.Close.impl
      (httpPredsLit : HttpPreds GF)

/-- (stage 6c: `rafthttp.Transport.Stop`) closing a `*http.Transport` round tripper's idle
connections (`CloseIdleConnections_spec`). (etcd-grove#94 pinH, 2026-12-16, coordinator-E 7782600396) Of a transport
etcd built, `transportOk tr`; until then of any `roundTripperOk` value of type `*http.Transport`, which proved `False`
(`/shared/tmp/ps2/pinH/cli/ScratchCICFalse.lean`, `notes/specs-only/ledger.md`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `CloseIdleConnections_implOk_lit`. -/
axiom CloseIdleConnections_implOk [_root_.Perennial.net.http.Assumptions] :
    CloseIdleConnections_implSpecP _root_.Perennial.net.http.Transport.CloseIdleConnections.impl (httpPredsLit : HttpPreds GF)

/-- (stage 6c: `rafthttp.Transport.Handler`) `http.NewServeMux()` (`NewServeMux_spec`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `NewServeMux_implOk_lit`. -/
axiom NewServeMux_implOk [_root_.Perennial.net.http.Assumptions] :
    NewServeMux_implSpecP _root_.Perennial.net.http.NewServeMux.impl (httpPredsLit : HttpPreds GF)

/-- (stage 6c) `m.Handle(pat, h)` of a pattern not yet registered (`Handle_spec`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `Handle_implOk_lit`. -/
axiom Handle_implOk [_root_.Perennial.net.http.Assumptions] :
    Handle_implSpecP _root_.Perennial.net.http.ServeMux.Handle.impl (httpPredsLit : HttpPreds GF)

/-- (#85 R4, approved by Upamanyu, #85 7400889674: `etcdhttp.newPeerHandler`) `m.HandleFunc(pat, f)` of a
non-nil function at a literal pattern not yet registered (`HandleFunc_spec`;
`notes/axiom-review/http-handlefunc.md`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `HandleFunc_implOk_lit`. -/
axiom HandleFunc_implOk [_root_.Perennial.net.http.Assumptions] :
    HandleFunc_implSpecP _root_.Perennial.net.http.ServeMux.HandleFunc.impl (httpPredsLit : HttpPreds GF)

/-- (stage 6c) a built mux's dispatch (`mux_handlerOk_spec`). (etcd-grove#94 batch S, 2026-12-16) It takes net/http's
`Assumptions`, which pin the `*ServeMux`'s `ServeHTTP` (goose `trusted`) to the `opaque` `ServeMux.ServeHTTP.impl`:
the claim is about that body, not about whatever an instance binds the method entry to. No witness: a shared model of
`muxOwn`, `handlerFor`, `respWriter`, `reqAt` needed (`notes/axiom-review/pinS-http.md`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `mux_handlerOk_ok`.
(#99 gate, 2026-12-19, #99 7875562633, 7876579717; PENDING coordinator-E's sign-off at landing) Its `307` premise asked
only for a request Go's mux redirects (`muxRedirects`, `mux_handlerOk_spec`'s docstring; evidence
`examples/premisefix/httpmux` `TestHashKVNoRedirect`): the premise asks less, the axiom claims more. -/
axiom mux_handlerOk_okP [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) : mux_handlerOk_specP (httpPredsLit : HttpPreds GF) H

/-- `mux_handlerOk_okP` at its old statement, `mux_handlerOk_spec` (`rfl` of the predicates). -/
theorem mux_handlerOk_ok [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) : mux_handlerOk_spec H :=
  mux_handlerOk_okP H

end axioms

section typedDerived
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.net.http.Assumptions]

open Iris.ProofMode

/-- (etcd-grove#94 pinH H0) The typed specs, old statements of the restated axioms, from them: the entry's body
by `MethodUnfold` (`ptr_*_unfold`), the predicates by `rfl` (`Preds.lean`'s `*_lit`). -/
theorem respWrite_typedOk (H : HttpNet GF) : respWrite_typedSpec H := by
  intro wr wi a R γk st w b bs dq hw hty
  have h := respWrite_implOk (GF := GF) H wr wi a R γk st w b bs dq hw hty
  simp only [respWriterP_lit, hdrsReadyP_lit] at h
  rw [hty]
  wp_start as Hpre
  wp_apply h $$ [$Hpre]
  iexact HΦ

theorem respWriteHeader_typedOk (H : HttpNet GF) : respWriteHeader_typedSpec H := by
  intro wr wi a R γk st hw hty
  have h := respWriteHeader_implOk (GF := GF) H wr wi a R γk st hw hty
  simp only [respWriterP_lit, hdrsReadyP_lit] at h
  rw [hty]
  wp_start as Hpre
  wp_apply h $$ [$Hpre]
  iexact HΦ

theorem RespHeader_typedOk : RespHeader_typedSpec (GF := GF) := by
  intro wr wi hs hw hty
  have h := RespHeader_implOk (GF := GF) wr wi hs hw hty
  simp only [respHdrsP_lit] at h
  rw [hty]
  wp_start as Hpre
  wp_apply h $$ [$Hpre]
  iexact HΦ

theorem requestTooLarge_typedOk : requestTooLarge_typedSpec (GF := GF) := by
  intro wr wi hs hw hty
  have h := requestTooLarge_implOk (GF := GF) wr wi hs hw hty
  simp only [respHdrsP_lit] at h
  rw [hty]
  wp_start as Hpre
  wp_apply h $$ [$Hpre]
  iexact HΦ

theorem Flush_typedOk (H : HttpNet GF) : Flush_typedSpec H := by
  intro wr wi a R γk st w hw hty hst
  have h := Flush_implOk (GF := GF) H wr wi a R γk st w hw hty hst
  simp only [respWriterP_lit] at h
  rw [hty]
  wp_start as Hpre
  wp_apply h $$ [$Hpre]
  iexact HΦ

theorem bodyRead_typedOk : bodyRead_typedSpec (GF := GF) := by
  intro rd ri R r p xs e hr hty
  obtain ⟨h1, h2, h3⟩ := bodyRead_implOk (GF := GF)
  rcases hty with hty | hty | hty
  · have h := h1 rd ri R r p xs e hr hty
    simp only [bodyReaderP_lit, bodyFailedP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ
  · have h := h2 rd ri R r p xs e hr hty
    simp only [bodyReaderP_lit, bodyFailedP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ
  · have h := h3 rd ri R r p xs e hr hty
    simp only [bodyReaderP_lit, bodyFailedP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ

theorem bodyStreamRead_typedOk : bodyStreamRead_typedSpec (GF := GF) := by
  intro rd ri Pre Φs r p xs e hr hty
  obtain ⟨h1, h2, h3⟩ := bodyStreamRead_implOk (GF := GF)
  rcases hty with hty | hty | hty
  · have h := h1 rd ri Pre Φs r p xs e hr hty
    simp only [bodyStreamP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ
  · have h := h2 rd ri Pre Φs r p xs e hr hty
    simp only [bodyStreamP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ
  · have h := h3 rd ri Pre Φs r p xs e hr hty
    simp only [bodyStreamP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ

theorem ReqBodyClose_typedOk : ReqBodyClose_typedSpec (GF := GF) := by
  intro rd ri R r hr hty
  obtain ⟨h1, h2, h3⟩ := ReqBodyClose_implOk (GF := GF)
  rcases hty with hty | hty | hty
  · have h := h1 rd ri R r hr hty
    simp only [bodyReaderP_lit, bodyFailedP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ
  · have h := h2 rd ri R r hr hty
    simp only [bodyReaderP_lit, bodyFailedP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ
  · have h := h3 rd ri R r hr hty
    simp only [bodyReaderP_lit, bodyFailedP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ

/-! The client-side typed consumer specs from the axioms over the pinned bodies (etcd-grove#94 pinH H0 on pinB r3):
the method entry unfolded by the `Assumptions`' `MethodUnfold` fields. -/

theorem respRead_typedOk (H : HttpNet GF) : respRead_typedSpec H := by
  intro rd ri R γk st r p xs eof hr hty
  obtain ⟨h1, h2, h3, h4, h5⟩ := respRead_implOk (GF := GF) H
  rcases hty with hty | hty | hty | hty | hty
  · have h := h1 rd ri R γk st r p xs eof hr hty
    simp only [respReaderP_lit, readErrOfP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ
  · have h := h2 rd ri R γk st r p xs eof hr hty
    simp only [respReaderP_lit, readErrOfP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ
  · have h := h3 rd ri R γk st r p xs eof hr hty
    simp only [respReaderP_lit, readErrOfP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ
  · have h := h4 rd ri R γk st r p xs eof hr hty
    simp only [respReaderP_lit, readErrOfP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ
  · have h := h5 rd ri R γk st r p xs eof hr hty
    simp only [respReaderP_lit, readErrOfP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ

theorem RespClose_typedOk (H : HttpNet GF) : RespClose_typedSpec H := by
  intro rd ri R γk st r hr hty
  obtain ⟨h1, h2, h3, h4, h5⟩ := RespClose_implOk (GF := GF) H
  rcases hty with hty | hty | hty | hty | hty
  · have h := h1 rd ri R γk st r hr hty
    simp only [respReaderP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ
  · have h := h2 rd ri R γk st r hr hty
    simp only [respReaderP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ
  · have h := h3 rd ri R γk st r hr hty
    simp only [respReaderP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ
  · have h := h4 rd ri R γk st r hr hty
    simp only [respReaderP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ
  · have h := h5 rd ri R γk st r hr hty
    simp only [respReaderP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ

theorem RespCloseAny_typedOk : RespCloseAny_typedSpec (GF := GF) := by
  intro rd ri hr hty
  obtain ⟨h1, h2, h3, h4, h5⟩ := RespCloseAny_implOk (GF := GF)
  rcases hty with hty | hty | hty | hty | hty
  · have h := h1 rd ri hr hty
    simp only [respCloserP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ
  · have h := h2 rd ri hr hty
    simp only [respCloserP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ
  · have h := h3 rd ri hr hty
    simp only [respCloserP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ
  · have h := h4 rd ri hr hty
    simp only [respCloserP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ
  · have h := h5 rd ri hr hty
    simp only [respCloserP_lit] at h
    rw [hty]
    wp_start as Hpre
    wp_apply h $$ [$Hpre]
    iexact HΦ

/-! The server-side consumer specs from the typed axioms (etcd-grove#94 batch S http2, 2026-12-16): the receiver's type
from the pre's predicate. -/

theorem respWrite_ok (H : HttpNet GF) : respWrite_spec H := by
  intro wr wi a R γk st w b bs dq hw
  iintro %Φ !> ⟨Hw, Hb, #Hp, Hr⟩ HΦ
  ihave %ht := respWriter_ty $$ Hw
  iapply (respWrite_typedOk H wr wi a R γk st w b bs dq hw (srvWriterTy_ok ht hw)) $$ [$Hw $Hb $Hr]
  · iexact Hp
  · iexact HΦ

theorem respWriteHeader_ok (H : HttpNet GF) : respWriteHeader_spec H := by
  intro wr wi a R γk st hw
  iintro %Φ !> ⟨Hw, #Hp, %hst, Hr⟩ HΦ
  ihave %ht := respWriter_ty $$ Hw
  iapply (respWriteHeader_typedOk H wr wi a R γk st hw (srvWriterTy_ok ht hw)) $$ [$Hw $Hr]
  · iframe Hp; ipureintro; exact hst
  · iexact HΦ

theorem RespHeader_ok : RespHeader_spec (GF := GF) := by
  intro wr wi hs hw
  iintro %Φ !> Hh HΦ
  ihave %ht := respHdrs_ty $$ Hh
  iapply (RespHeader_typedOk wr wi hs hw (srvWriterTy_ok ht hw)) $$ [$Hh]
  iexact HΦ

/-- **A response writer `rw` whose `SetReadDeadline` returns** (persistent; 2026-12-28): a server's `*response`. -/
def readDeadlineOk (rw : GoInterface) : IProp GF :=
  iprop(∃ wi : GoInterfaceOk, ⌜rw = GoInterface.ok wi ∧
      wi.ty = go.GoType.PointerType _root_.Perennial.net.http.response.ty⌝ ∗
    □ ∀ dl : _root_.Perennial.time.Time,
      {{ True }} (App (App (Val _root_.Perennial.net.http.response.SetReadDeadline.impl) (Val wi.v)) (Val #dl))
        {{ (err : GoInterface), RET #err; True }})

instance readDeadlineOk_persistent (rw : GoInterface) : Persistent (readDeadlineOk (GF := GF) rw) := by
  unfold readDeadlineOk; infer_instance

/-- A server's response writer is one (`respSetReadDeadline_implOk`). -/
theorem respWriter_readDeadlineOk (H : HttpNet GF) (wr : GoInterface) (a : GoString) (R : HReq)
    (γk : GName) (st : Option w64) (w : List w8) :
    respWriter H wr a R γk st w ⊢ respWriter H wr a R γk st w ∗ readDeadlineOk wr := by
  iintro Hw
  ihave %ht := respWriter_ty $$ Hw
  obtain ⟨wi, hw, hty⟩ := ht
  have h := respSetReadDeadline_implOk (GF := GF) H wr wi a R γk st w hw hty
  simp only [respWriterP_lit] at h
  icases h $$ Hw with ⟨Hw, #Hd⟩
  iframe Hw
  iunfold readDeadlineOk
  iexists wi
  iframe Hd
  ipureintro; exact ⟨hw, hty⟩

theorem Flush_ok (H : HttpNet GF) : Flush_spec H := by
  intro wr wi a R γk st w hw hst
  iintro %Φ !> Hw HΦ
  ihave %ht := respWriter_ty $$ Hw
  iapply (Flush_typedOk H wr wi a R γk st w hw (srvWriterTy_ok ht hw) hst) $$ [$Hw]
  iexact HΦ

theorem bodyRead_ok : bodyRead_spec (GF := GF) := by
  intro rd ri R r p xs e hr
  iintro %Φ !> ⟨Hb, Hp, He⟩ HΦ
  ihave %ht := bodyReader_ty $$ Hb
  iapply (bodyRead_typedOk rd ri R r p xs e hr (srvBodyTy_ok ht hr)) $$ [$Hb $Hp $He]
  iexact HΦ

theorem ReqBodyClose_ok : ReqBodyClose_spec (GF := GF) := by
  intro rd ri R r hr
  iintro %Φ !> Hb HΦ
  ihave %ht : ⌜srvBodyTy rd⌝ $$ [Hb]
  · icases Hb with (Hb | Hb)
    · iapply bodyReader_ty $$ Hb
    · iapply bodyFailed_ty $$ Hb
  iapply (ReqBodyClose_typedOk rd ri R r hr (srvBodyTy_ok ht hr)) $$ [$Hb]
  iexact HΦ

theorem bodyStreamRead_ok : bodyStreamRead_spec (GF := GF) := by
  intro rd ri Pre Φs r p xs e hr
  iintro %Φ !> ⟨Hs, Hp, He⟩ HΦ
  ihave %ht := bodyStream_ty $$ Hs
  iapply (bodyStreamRead_typedOk rd ri Pre Φs r p xs e hr (srvBodyTy_ok ht hr)) $$ [$Hs $Hp $He]
  iexact HΦ

/-! The client-side consumer specs from the typed axioms (etcd-grove#94 batch B r3, 2026-12-16): the body's type from
the pre's predicate. -/

theorem respRead_ok (H : HttpNet GF) : respRead_spec H := by
  intro rd ri R γk st r p xs eof hr
  iintro %Φ !> ⟨Hr, Hp, He⟩ HΦ
  ihave %ht := respReader_ty $$ Hr
  iapply (respRead_typedOk H rd ri R γk st r p xs eof hr (cliBodyTy_ok ht hr)) $$ [$Hr $Hp $He]
  iexact HΦ

theorem RespClose_ok (H : HttpNet GF) : RespClose_spec H := by
  intro rd ri R γk st r hr
  iintro %Φ !> Hr HΦ
  ihave %ht := respReader_ty $$ Hr
  iapply (RespClose_typedOk H rd ri R γk st r hr (cliBodyTy_ok ht hr)) $$ [$Hr]
  iexact HΦ

theorem RespCloseAny_ok : RespCloseAny_spec (GF := GF) := by
  intro rd ri hr
  iintro %Φ !> #Hc HΦ
  ihave %ht := respCloser_ty $$ Hc
  iapply (RespCloseAny_typedOk rd ri hr (cliBodyTy_ok ht hr)) $$ [$Hc]
  iexact HΦ

end typedDerived

section readFull
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [io_sem : _root_.Perennial.io.Assumptions] [errors_sem : _root_.Perennial.errors.Assumptions]
variable [package_sem : _root_.Perennial.net.http.Assumptions]

open Iris.ProofMode

/-- (D42, stage 7e: the snapshot handler's envelope) `io.ReadFull` of a streamed request body
(`ReadFull_stream_spec`): Perennial's `io.ReadFull` (prove-http3, 2026-11-21; until then an axiom)
over the body's `Read`s (`bodyStreamRead_ok`), the reader's contract `io.readerOk` with its
errors' `errStrOk`; `io.ErrUnexpectedEOF` is an `errors.New` error. -/
theorem ReadFull_stream_ok : ReadFull_stream_spec (GF := GF) := by
  intro rd Pre Φs r p xs
  iintro %Φ !> ⟨#Hpkg, Hs, Hp⟩ HΦ
  unfold bodyStream
  icases Hs with ⟨Hs, %Hpre⟩
  cases rd with
  | nil => exact absurd rfl Hpre.2.1
  | ok ri =>
  ihave Hi := _root_.Perennial.io.isInit_access $$ Hpkg
  unfold _root_.Perennial.io.isInit
  iNamed Hi
  iunfold _root_.Perennial.errors.newVar at HEOF HErrUnexpectedEOF
  icases HEOF with ⟨%xe, #He, -⟩
  icases HErrUnexpectedEOF with ⟨%xu, #Hu, #_, #HuM⟩
  ihave #Hrd : _root_.Perennial.io.readerOk ri (fun _ _ => True)
      (bodyStream (GoInterface.ok ri) Pre Φs) (fun _ e => errStrOk e) $$ []
  · unfold _root_.Perennial.io.readerOk
    iintro !> %r' %p' %xs' %Ψ !> ⟨-, Hs', Hp'⟩ HΨ
    ihave %Hl0 := ownSlice_len _ _ _ $$ Hp'
    iapply (bodyStreamRead_ok _ ri Pre Φs r' p' xs' _ rfl) $$ [$Hs' $Hp']
    · unfold ioEOF; iexact He
    iintro !> %n %err ⟨%ys, %Hy, Hp', Hs', #Herr, %Hpt⟩
    ihave %Hl1 := ownSlice_len _ _ _ $$ Hp'
    iapply HΨ
    iexists ys
    iframe Hp' Hs'
    isplitr
    · ipureintro
      refine ⟨Hy.1, ?_⟩
      have := Hl1.1
      rw [List.length_append, List.length_drop, ← Hl0.1] at this
      omega
    isplitr
    · unfold _root_.Perennial.io.errAt
      cases err with
      | nil => ileft; ipureintro; rfl
      | ok ei => iright; imodintro; iexact Herr
    · ipureintro; exact Hpt
  wp_apply (_root_.Perennial.io.wp_ReadFull ri (fun _ _ => True) (bodyStream (GoInterface.ok ri) Pre Φs)
      (fun _ e => errStrOk e) r p xs _ _) $$ [Hs Hp]
    as %n %err ⟨%ys, %Hys, Hp, Hs, #Hres⟩
  · iframe Hrd He Hu Hp
    isplitr
    · ipureintro; intro _ _; trivial
    unfold bodyStream; iframe Hs; ipureintro; exact Hpre
  unfold bodyStream
  icases Hs with ⟨Hs, %Hpre'⟩
  iapply HΦ
  iexists ys
  iframe Hp
  unfold _root_.Perennial.io.readFullRes
  icases Hres with (%Hok | ⟨%e, %He', #HE⟩)
  · iframe Hs
    isplitr
    · ipureintro; exact ⟨Hys.1, Hys.2, fun _ => Hok.1, Hpre'.1⟩
    isplitr
    · ipureintro; exact Hpre'
    rw [Hok.2]; iapply errStrOk_nil
  · have hnn : err ≠ GoInterface.nil := by
      by_cases h : e = interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe ∧ ys ≠ []
      · rw [He'.2.2.1 h]; intro h'; cases h'
      · rw [He'.2.2.2 h]; exact He'.2.1
    iframe Hs
    isplitr
    · ipureintro; exact ⟨Hys.1, Hys.2, fun h => absurd h hnn, Hpre'.1⟩
    isplitr
    · ipureintro; exact Hpre'
    by_cases h : e = interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe ∧ ys ≠ []
    · rw [He'.2.2.1 h]
      iapply errorString_errStrOk xu go!"unexpected EOF" $$ HuM
    · rw [He'.2.2.2 h]
      iexact HE

/-- (stage 5f: the stream reader's) `io.ReadFull` of a response body (`ReadFull_resp_spec`): Perennial's `io.ReadFull`
(#94 pinB r1, 2026-12-16; until then an axiom) over the body's `Read`s (`respRead_ok`), the reader's contract
`io.readerOk` with its state the reader and the prefix fact, its errors' `errStrOk`; `io.ErrUnexpectedEOF` is an
`errors.New` error. -/
theorem ReadFull_resp_ok (H : HttpNet GF) : ReadFull_resp_spec H := by
  intro rd R γk st r p xs hnn
  iintro %Φ !> ⟨#Hpkg, Hr, #Hw, Hp⟩ HΦ
  cases rd with
  | nil => exact absurd rfl hnn
  | ok ri =>
  ihave Hi := _root_.Perennial.io.isInit_access $$ Hpkg
  unfold _root_.Perennial.io.isInit
  iNamed Hi
  iunfold _root_.Perennial.errors.newVar at HEOF HErrUnexpectedEOF
  icases HEOF with ⟨%xe, #He, -⟩
  icases HErrUnexpectedEOF with ⟨%xu, #Hu, #_, #HuM⟩
  ihave #Hrd : _root_.Perennial.io.readerOk ri (fun _ _ => True)
      (fun r' => iprop(respReader H (GoInterface.ok ri) R γk st r' ∗
        □ ∃ w, ⌜r' <+: w⌝ ∗ (H.proto R.host).resp R γk st w))
      (fun _ e => errStrOk e) $$ []
  · unfold _root_.Perennial.io.readerOk
    iintro !> %r' %p' %xs' %Ψ !> ⟨-, ⟨Hr', -⟩, Hp'⟩ HΨ
    iapply (respRead_ok H _ ri R γk st r' p' xs' _ rfl) $$ [$Hr' $Hp']
    · iexact He
    iintro !> %n %err ⟨%ys, %Hy, #Hw', Hp', Hr', #Herr, -, %Hpt, -⟩
    iapply HΨ
    iexists ys
    isplitr
    · ipureintro; exact Hy
    isplitl [Hp']
    · iexact Hp'
    isplitl [Hr']
    · isplitl [Hr']
      · iexact Hr'
      · iexact Hw'
    isplitr
    · unfold _root_.Perennial.io.errAt
      cases err with
      | nil => ileft; ipureintro; rfl
      | ok ei => iright; imodintro; iexact Herr
    · ipureintro; exact Hpt
  wp_apply (_root_.Perennial.io.wp_ReadFull ri (fun _ _ => True)
      (fun r' => iprop(respReader H (GoInterface.ok ri) R γk st r' ∗
        □ ∃ w, ⌜r' <+: w⌝ ∗ (H.proto R.host).resp R γk st w))
      (fun _ e => errStrOk e) r p xs _ _) $$ [Hr Hp]
    as %n %err ⟨%ys, %Hys, Hp, ⟨Hr, #Hw'⟩, #Hres⟩
  · try simp only []
    iframe Hrd He Hu Hp Hr Hw
    ipureintro; intro _ _; trivial
  iapply HΦ
  iexists ys
  iframe Hp Hr Hw'
  unfold _root_.Perennial.io.readFullRes
  icases Hres with (%Hok | ⟨%e, %He', #HE⟩)
  · isplitr
    · ipureintro; exact ⟨Hys.1, Hys.2, fun _ => Hok.1⟩
    rw [Hok.2]; iapply errStrOk_nil
  · have hnn' : err ≠ GoInterface.nil := by
      by_cases h : e = interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe ∧ ys ≠ []
      · rw [He'.2.2.1 h]; intro h'; cases h'
      · rw [He'.2.2.2 h]; exact He'.2.1
    isplitr
    · ipureintro; exact ⟨Hys.1, Hys.2, fun h => absurd h hnn'⟩
    by_cases h : e = interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe ∧ ys ≠ []
    · rw [He'.2.2.1 h]
      iapply errorString_errStrOk xu go!"unexpected EOF" $$ HuM
    · rw [He'.2.2.2 h]
      iexact HE

end readFull


section maxBytes
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [io_sem : _root_.Perennial.io.Assumptions] [errors_sem : _root_.Perennial.errors.Assumptions]
variable [package_sem : _root_.Perennial.net.http.Assumptions]

open Iris.ProofMode

/-- (etcd-grove#94 pinB4) What an error of `MaxBytesReader`'s reader means after it delivered `r`: the post's error
predicate (`MaxBytesReader_spec`). -/
def mbrErr (E : List w8 → GoInterface → IProp GF) (r : List w8) (e : GoInterface) : IProp GF :=
  iprop(mbErrTree e ∗ (∀ x, ioEOF x -∗ ⌜e = x⌝ -∗ E r e))

/-- (etcd-grove#94 pinB4) **The state of `MaxBytesReader(wr, ri, n)`'s `*maxBytesReader` at `l`, having delivered
`r`** (go1.27.3 `net/http/request.go:1226-1232`): its fields, the limit `n0` (`n` clamped at `0`, `:1210-1212`) less
what it delivered left in `n`; with no sticky error, the wrapped reader at `S r` and the header map as it was; with
one, the error's meaning, and the wrapped reader somewhere past `r` (at `S` or, after its error, `F`) and the header map
unchanged or with `Connection: close` (past the limit, `requestTooLarge`). -/
def mbrState (l : Loc) (wr : GoInterface) (ri : GoInterfaceOk) (n0 : w64) (S F : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (hs : List (GoString × GoString)) (r : List w8) : IProp GF :=
  iprop(∃ (nr : w64) (err : GoInterface),
    l ↦ ({ w' := wr, r' := GoInterface.ok ri, i' := n0, n' := nr, err' := err } :
      _root_.Perennial.net.http.maxBytesReader) ∗
    ⌜0 ≤ sint.Z nr ∧ sint.Z nr + r.length = sint.Z n0⌝ ∗
    ((⌜err = GoInterface.nil⌝ ∗ S r ∗ respHdrs wr hs) ∨
     (⌜err ≠ GoInterface.nil ∧ io.ptrTyped err⌝ ∗ □ mbrErr E r err ∗
       ∃ (r' : List w8) (hs' : List (GoString × GoString)), ⌜r <+: r'⌝ ∗ (S r' ∨ F r') ∗ respHdrs wr hs' ∗
         ⌜hs' = hs ∨ hs' = hdrSet hs go!"Connection" go!"close"⌝)))

/-- A call of `Read` of a reader keeping `readerOkUntil`, kept folded in the caller's context. -/
theorem wp_readerOkUntil_Read (Out : io.ReadOut) (ri : GoInterfaceOk) (S F : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (r : List w8) (p : GoSlice) (xs : List w8) :
    {{ readerOkUntil (GF := GF) Out ri S F E ∗ S r ∗ p ↦* xs }}
      (App (Val #(methods ri.ty go!"Read" ri.v)) (Val #p))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        ∃ ys c : List w8, ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length ∧ Out xs ys c⌝ ∗
          p ↦* c ∗
          ((⌜err = GoInterface.nil⌝ ∗ S (r ++ ys)) ∨ (⌜err ≠ GoInterface.nil⌝ ∗ F (r ++ ys))) ∗
          io.errAt E (r ++ ys) err ∗ ⌜io.ptrTyped err⌝ }} := by
  iintro %Φ ⟨#Hr, HS, Hp⟩ HΦ
  unfold readerOkUntil
  iapply Hr $$ %r %p %xs [HS Hp] HΦ
  iframe HS Hp

/-- (etcd-grove#94 pinB4) `maxBytesReader.Read` (translated, go1.27.3 `net/http/request.go:1234-1270`) keeps
`io.readerOkOut io.scratchOut` from `mbrState`. -/
theorem maxBytesReader.Read.wp_proof (l : Loc) (wr : GoInterface) (ri : GoInterfaceOk) (n0 : w64) (S F : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (hs : List (GoString × GoString)) :
    isPkgInit (PROP := IProp GF) pkg_id.io ∗ readerOkUntil (GF := GF) io.scratchOut ri S F E ∗
      □ (∀ r e, E r e -∗ mbErrTree e) ⊢
    io.readerOkOut io.scratchOut
      ⟨go.GoType.PointerType _root_.Perennial.net.http.maxBytesReader.ty, #l⟩
      (mbrState l wr ri n0 S F E hs) (mbrErr E) := by
  iintro ⟨#Hio, #Hrd, #HEt⟩
  unfold io.readerOkOut
  iintro !> %r %p %xs %Φ !> ⟨HS, Hp⟩ HΦ
  simp only [method_unfold]
  unfold _root_.Perennial.net.http.maxBytesReader.Read.impl
  unfold mbrState
  icases HS with ⟨%nr, %err, Hl, %Hn, HS⟩
  ihave %Hlen := ownSlice_len $$ Hp
  ihave %Hwf := ownSlice_wf $$ Hp
  cases err with
  | ok ei =>
    -- the sticky error: `0, l.err` (`request.go:1235-1237`)
    icases HS with (⟨%Hc, -⟩ | ⟨%Hc, #He, Hrest⟩)
    · exact absurd Hc (by intro h; cases h)
    wp_auto
    iapply HΦ
    iexists [], xs
    simp only [List.append_nil, List.length_nil]
    iframe Hp
    isplitr
    · ipureintro; exact ⟨by rfl, by omega, io.scratchOut_law.refl xs⟩
    isplitl [Hl Hrest]
    · iexists nr, GoInterface.ok ei
      iframe Hl
      isplitr
      · ipureintro; exact Hn
      iright
      iframe He
      isplitr
      · ipureintro; exact Hc
      iexact Hrest
    isplitr
    · unfold io.errAt; iright; iexact He
    ipureintro; exact Hc.2
  | nil =>
  icases HS with (⟨-, HS, Hh⟩ | ⟨%Hc, -⟩)
  rotate_left
  · exact absurd rfl Hc.1
  wp_auto
  wp_if_destruct
  · -- `len(p) == 0`: `0, nil` (`request.go:1238-1240`)
    iapply HΦ
    iexists [], xs
    simp only [List.append_nil, List.length_nil]
    iframe Hp
    isplitr
    · ipureintro; exact ⟨by rfl, by omega, io.scratchOut_law.refl xs⟩
    isplitl [Hl HS Hh]
    · iexists nr, GoInterface.nil
      iframe Hl
      isplitr
      · ipureintro; exact Hn
      ileft; iframe HS Hh; ipureintro; rfl
    isplitr
    · unfold io.errAt; ileft; ipureintro; rfl
    ipureintro; exact io.ptrTyped_nil
  have Hp0 : 0 < sint.Z p.len := by
    have : p.len ≠ W64 0 := Hif
    have : sint.Z p.len ≠ 0 := by intro h; apply this; word
    omega
  -- `p = p[:l.n+1]` if `len(p)-1 > l.n` (`request.go:1245-1247`): the wrapped reader reads `k` bytes
  wp_join iprop(∃ (q : GoSlice) (k : Nat), "p" ∷ p_ptr ↦ q ∗ "Hq" ∷ q ↦* xs.take k ∗
      "Hback" ∷ (∀ c : List w8, ⌜c.length = k⌝ -∗ q ↦* c -∗ p ↦* (c ++ xs.drop k)) ∗
      "Hl" ∷ l ↦ ({ w' := wr, r' := GoInterface.ok ri, i' := n0, n' := nr, err' := GoInterface.nil } :
        _root_.Perennial.net.http.maxBytesReader) ∗
      "l" ∷ l_ptr ↦ l ∗
      "%Hk" ∷ ⌜0 < k ∧ k ≤ xs.length ∧ (k : Int) ≤ sint.Z nr + 1⌝) with [p Hp Hl l]
  · have Hlt : sint.Z (p.len - W64 1) = sint.Z p.len - 1 := by word
    have Hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (nr + W64 1) ∧
        sint.Z (nr + W64 1) ≤ sint.Z p.cap := by
      refine ⟨by decide, ?_, ?_⟩ <;> word
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_auto
    icases (ownSlice_split_all (nr + W64 1) p _ _ ⟨by word, by word⟩).1 $$ Hp with ⟨Hp1, Hp2⟩
    isplitr
    · ipureintro; rfl
    iexists _, sint.nat (nr + W64 1)
    iframe p Hp1 Hl l
    isplitl [Hp2]
    · iintro %c %hc Hc
      iapply ownSlice_trivial_slice_2
      iapply (ownSlice_combine (GF := GF) (V := w8) (nr + W64 1) p (DFrac.own 1) c
        (xs.drop (sint.nat (nr + W64 1))) (W64 0) p.len ⟨by rw [hc]; word, by decide, by word, by word⟩) $$ Hc Hp2
    ipureintro
    have h1 := Hlen.1
    refine ⟨by word, by word, by word⟩
  · iexists p, xs.length
    rw [List.take_length]
    iframe p Hp Hl l
    isplitr
    · iintro %c %hc Hc
      rw [List.drop_length, List.append_nil]
      iexact Hc
    ipureintro
    have : sint.Z (p.len - W64 1) = sint.Z p.len - 1 := by word
    have h1 := Hlen.1
    refine ⟨by word, Nat.le_refl _, by word⟩
  iintro ⟨%q, %k, HR⟩
  iNamed HR
  wp_auto
  wp_apply (wp_readerOkUntil_Read io.scratchOut ri S F E r q (xs.take k)) $$ [HS Hq]
    as %nw %errw ⟨%ys, %c, %Hys, Hq, HSF, #Herrw, %Htyw⟩
  · iframe Hrd HS Hq
  obtain ⟨Hnw, Hyk, Hc⟩ := Hys
  have Hkx : (xs.take k).length = k := by rw [List.length_take]; omega
  have Hcl : c.length = k := by rw [Hc.2, Hkx]
  ihave Hp := Hback $$ %c %Hcl Hq
  have Hout : io.scratchOut xs ys (c ++ xs.drop k) := by
    refine ⟨Hc.1.trans (List.prefix_append _ _), ?_⟩
    rw [List.length_append, List.length_drop, Hcl]; omega
  wp_if_destruct
  · -- `n <= l.n`: `l.n -= n; l.err = err; return n, err` (`request.go:1250-1254`)
    iapply HΦ
    iexists ys, (c ++ xs.drop k)
    iframe Hp
    isplitr
    · ipureintro; exact ⟨Hnw, by omega, Hout⟩
    cases errw with
    | nil =>
      icases HSF with (⟨-, HS⟩ | ⟨%Hne, -⟩)
      rotate_left
      · exact absurd rfl Hne
      isplitl [Hl HS Hh]
      · iexists _, GoInterface.nil
        iframe Hl
        isplitr
        · ipureintro
          simp only [List.length_append]
          constructor <;> word
        ileft; iframe HS Hh; ipureintro; rfl
      isplitr
      · unfold io.errAt; ileft; ipureintro; rfl
      ipureintro; exact io.ptrTyped_nil
    | ok ee =>
      icases HSF with (⟨%Hne, -⟩ | ⟨-, HF⟩)
      · exact absurd Hne (by intro h; cases h)
      unfold io.errAt
      icases Herrw with (%Hne | #HE)
      · exact absurd Hne (by intro h; cases h)
      ihave #Hme : iprop(□ mbrErr E (r ++ ys) (GoInterface.ok ee)) $$ []
      · imodintro
        unfold mbrErr
        isplitr
        · iapply HEt $$ HE
        iintro %x - -
        iexact HE
      isplitl [Hl HF Hh]
      · iexists _, GoInterface.ok ee
        iframe Hl
        isplitr
        · ipureintro
          simp only [List.length_append]
          constructor <;> word
        iright
        iframe Hme
        isplitr
        · ipureintro; exact ⟨(by intro h; cases h), Htyw⟩
        iexists (r ++ ys), hs
        iframe Hh
        isplitr
        · ipureintro; exact List.prefix_refl _
        isplitl [HF]
        · iright; iexact HF
        ipureintro; left; rfl
      isplitr
      · iright; iexact Hme
      ipureintro; exact Htyw
  -- past the limit (`request.go:1256-1269`)
  ihave %Hwty := respHdrs_ty $$ Hh
  obtain ⟨wi, rfl, hty⟩ := Hwty
  have hts : go.typeSetContains wi.ty _root_.Perennial.net.http.requestTooLarger.ty = true := by
    rw [hty]; go_type_set
  simp only [hts, ↓reduceIte]
  wp_auto
  wp_apply (requestTooLarge_typedOk (GoInterface.ok wi) wi hs rfl hty) $$ [$Hh] as ⟨%hs', Hh, %Hhs'⟩
  -- `l.err = &MaxBytesError{l.i}; return n, l.err` with `n = l.n` (as it was)
  wp_alloc me as Hme
  wp_auto
  have Hnr : sint.nat nr < ys.length := by word
  have Hty : (ys.take (sint.nat nr)).length = sint.nat nr := by rw [List.length_take]; omega
  have Hpt : io.ptrTyped (interface.mkOk
      (go.GoType.PointerType _root_.Perennial.net.http.MaxBytesError.ty) #me) := by
    intro ii T h1 _; cases h1; exact ⟨me, rfl⟩
  ihave #Hme : iprop(□ mbrErr E (r ++ ys.take (sint.nat nr)) (interface.mkOk
      (go.GoType.PointerType _root_.Perennial.net.http.MaxBytesError.ty) #me)) $$ []
  · imodintro
    unfold mbrErr
    isplitr
    · unfold mbErrTree
      iexists (· = interface.mkOk (go.GoType.PointerType _root_.Perennial.net.http.MaxBytesError.ty) #me)
      isplitr
      · ipureintro; rfl
      iapply _root_.Perennial.errors.isErrorTree_leaf
      · have h := fun m => go.method_set_is (t := go.GoType.PointerType _root_.Perennial.net.http.MaxBytesError.ty) m
        have hAs := h go!"As"; have hU := h go!"Unwrap"
        simp only [go.methodSetLookup_cons, go.methodSetLookup_nil, gooseReduceIteDecide] at hAs hU
        simp [_root_.Perennial.errors.isLeafError, hAs, hU]
      · unfold _root_.Perennial.errors.AsTypeTyped
        split
        · rename_i h; exfalso; simp [go.is_underlying, go.isInterfaceType] at h
        · intro _; exact ⟨me, rfl⟩
    iintro %x Hx %Heq
    ihave HEOF := io.eof_of_init $$ Hio
    iunfold errors.newVar at HEOF
    icases HEOF with ⟨%xe, #HEOF, -⟩
    unfold ioEOF
    ihave %Hx := typedPointsto_agree_wand _ _ _ _ _ $$ Hx HEOF
    subst Hx
    exfalso
    simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq] at Heq
    have h := Heq.1
    simp only [go.GoType.PointerType.injEq] at h
    unfold _root_.Perennial.net.http.MaxBytesError.ty _root_.Perennial.errors.errorString.ty at h
    simp at h
  iapply HΦ
  iexists ys.take (sint.nat nr), (c ++ xs.drop k)
  iframe Hp
  isplitr
  · ipureintro
    refine ⟨by rw [Hty]; word, by omega, (List.take_prefix _ _).trans Hout.1, Hout.2⟩
  isplitl [Hl HSF Hh]
  · iexists _, _
    iframe Hl
    isplitr
    · ipureintro
      simp only [List.length_append, Hty]
      constructor <;> word
    iright
    iframe Hme
    isplitr
    · ipureintro; exact ⟨(by intro h; cases h), Hpt⟩
    iexists (r ++ ys), hs'
    iframe Hh
    isplitr
    · ipureintro; exact (List.prefix_append_right_inj r).2 (List.take_prefix _ _)
    isplitl [HSF]
    · icases HSF with (⟨-, HS⟩ | ⟨-, HF⟩)
      · ileft; iexact HS
      · iright; iexact HF
    ipureintro; exact Hhs'
  isplitr
  · unfold io.errAt; iright; iexact Hme
  ipureintro; exact Hpt

/-- **`http.MaxBytesReader`** (`MaxBytesReader_implSpec` of the translated body, go1.27.3 `net/http/request.go:1209-1214`;
etcd-grove#94 pinB4, 2026-12-16: until then the axiom `MaxBytesReader.wp_proofImplOk` over a trusted body): `n` clamped at `0`,
a fresh `&maxBytesReader{w, r, n, n}`, whose `Read` keeps `mbrState` (`maxBytesReader.Read.wp_proof`). -/
theorem MaxBytesReader.wp_proofImplOk :
    MaxBytesReader_implSpec (GF := GF) _root_.Perennial.net.http.MaxBytesReader.impl := by
  intro wr ri S F E n hs
  iintro %Φ !> ⟨#Hio, #Hrd, #HEt, HS, Hh⟩ HΦ
  unfold _root_.Perennial.net.http.MaxBytesReader.impl
  wp_auto
  wp_join iprop(∃ n0 : w64, "n" ∷ n_ptr ↦ n0 ∗ "%Hn0" ∷ ⌜0 ≤ sint.Z n0 ∧ sint.nat n0 ≤ sint.nat n⌝) with [n]
  · iexists W64 0
    iframe n
    ipureintro; constructor <;> word
  · iexists n
    iframe n
    have h0 : sint.Z (W64 0) = 0 := rfl
    have h1 : 0 ≤ sint.Z n := by rw [h0] at Hif; omega
    ipureintro; exact ⟨h1, Nat.le_refl _⟩
  iintro ⟨%n0, HR⟩
  iNamed HR
  wp_auto
  wp_alloc l as Hl
  wp_auto
  iapply HΦ $$ %(⟨go.GoType.PointerType _root_.Perennial.net.http.maxBytesReader.ty, #l⟩ : GoInterfaceOk)
  isplitr
  · ipureintro; rfl
  iexists mbrState l wr ri n0 S F E hs
  isplitr
  · ipureintro
    intro r
    unfold mbrState
    iintro ⟨%nr, %err, -, %H, -⟩
    ipureintro
    word
  isplitr
  · have hmb := maxBytesReader.Read.wp_proof (GF := GF) l wr ri n0 S F E hs
    unfold mbrErr at hmb
    iapply hmb
    isplitr
    · iexact Hio
    isplitr
    · iexact Hrd
    iexact HEt
  isplitl [Hl HS Hh]
  · unfold mbrState
    iexists n0, GoInterface.nil
    iframe Hl
    isplitr
    · ipureintro; simp only [List.length_nil]; constructor <;> word
    ileft; iframe HS Hh; ipureintro; rfl
  imodintro
  iintro %r Hs
  unfold mbrState
  icases Hs with ⟨%nr, %err, -, -, Hc⟩
  icases Hc with (⟨-, HS, Hh⟩ | ⟨-, -, Hrest⟩)
  · iexists r, hs
    iframe Hh
    isplitr
    · ipureintro; exact List.prefix_refl _
    isplitl [HS]
    · ileft; iexact HS
    ipureintro; left; rfl
  iexact Hrest

/-- `MaxBytesReader_spec` from `MaxBytesReader.wp_proofImplOk` on the body the `Assumptions` pin the entry to. -/
theorem MaxBytesReader.wp_proof : MaxBytesReader_spec (GF := GF) := by
  unfold MaxBytesReader_spec
  simp only [func_unfold]
  exact MaxBytesReader.wp_proofImplOk

end maxBytes

section derived
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.net.http.Assumptions]

open Iris.ProofMode

/-- `Error_implOk`'s old statement, `Error_implSpec` of the body, from the axiom at the literal record (`rfl`). -/
theorem Error_implOk_lit (H : HttpNet GF) : Error_implSpec (GF := GF) _root_.Perennial.net.http.Error.impl H :=
  Error_implOk H

/-- Recover the ordinary post by sealing the copy without changing Cancel. -/
theorem WithContext_implOk_lit : WithContext_implSpec (GF := GF) _root_.Perennial.net.http.Request.WithContext.impl := by
  intro r R K ctx
  iintro %Φ !> Hpre HΦ
  iapply wp_fupd
  wp_apply (WithContext_implOk r R K ctx) $$ [Hpre] as %r' ⟨Hs, Hctx, %hm, %old, #Hf, Hhdr, %hc, Hcan, Hclose⟩
  · rw [reqOwnP_lit, reqStreamP_lit]; iexact Hpre
  imod Hclose $$ %old Hcan [] with Hrest
  · ileft; ipureintro; rfl
  imodintro
  iapply HΦ
  rw [reqStreamP_lit, reqCtxP_lit, reqRestP_lit]
  iframe Hs Hctx
  iunfold reqOwn
  iexists hm
  iframe Hf Hhdr Hrest
  ipureintro; exact hc

/-- `NewRequest_implOk`'s old statement, `NewRequest_implSpec` of the body, from the axiom at the literal record (`rfl`). -/
theorem NewRequest_implOk_lit : NewRequest_implSpec (GF := GF) _root_.Perennial.net.http.NewRequest.impl :=
  NewRequest_implOk

/-- `ClientGet_implOk`'s old statement, `ClientGet_implSpec` of the body, from the axiom at the literal record (`rfl`). -/
theorem ClientGet_implOk_lit (H : HttpNet GF) : ClientGet_implSpec (GF := GF) _root_.Perennial.net.http.Client.Get.impl H :=
  ClientGet_implOk H

/-- `CloseIdleConnections_implOk`'s old statement, `CloseIdleConnections_implSpec` of the body, from the axiom at the literal record (`rfl`). -/
theorem CloseIdleConnections_implOk_lit : CloseIdleConnections_implSpec (GF := GF) _root_.Perennial.net.http.Transport.CloseIdleConnections.impl :=
  CloseIdleConnections_implOk

/-- `NewServeMux_implOk`'s old statement, `NewServeMux_implSpec` of the body, from the axiom at the literal record (`rfl`). -/
theorem NewServeMux_implOk_lit : NewServeMux_implSpec (GF := GF) _root_.Perennial.net.http.NewServeMux.impl :=
  NewServeMux_implOk

/-- `Handle_implOk`'s old statement, `Handle_implSpec` of the body, from the axiom at the literal record (`rfl`). -/
theorem Handle_implOk_lit : Handle_implSpec (GF := GF) _root_.Perennial.net.http.ServeMux.Handle.impl :=
  Handle_implOk

/-- `HandleFunc_implOk`'s old statement, `HandleFunc_implSpec` of the body, from the axiom at the literal record (`rfl`). -/
theorem HandleFunc_implOk_lit : HandleFunc_implSpec (GF := GF) _root_.Perennial.net.http.ServeMux.HandleFunc.impl :=
  HandleFunc_implOk

/-- `ServerServe_implOk` of the method's table entry. -/
theorem ServerServe_ok (H : HttpNet GF) (s : Loc) (sv : _root_.Perennial.net.http.Server) (l : GoInterface) (a : GoString)
    (Rs : IProp GF) :
    ⊢ {{ s ↦ sv ∗ httpSrvCfgOk sv ∗ httpLisServeP (GF := GF) (httpPredsLit : HttpPreds GF) l a (H.proto a) ∗
          handlerOk H a iprop(Rs ∗ threadTok) sv.Handler' ∗ [∗list] _x ∈ List.replicate httpProcSlots (), Rs }}
        (App (Val (s @!! go.GoType.PointerType _root_.Perennial.net.http.Server.ty @!! go!"Serve")) (Val #l))
      {{ (err : GoInterface), RET #err; True }} := by
  iintro %Φ !> Hpre HΦ
  wp_method_call
  wp_apply (ServerServe_implOk H s sv l a Rs) $$ [Hpre] as %err -
  · rw [handlerOkP_lit]; iexact Hpre
  iapply HΦ; itrivial

/-- `http.Serve(l, h)`: a new server of the handler `h`, all else zero, serves `l`. (Until 2026-12-24 an axiom,
`Serve_implOk`.) -/
theorem Serve_sharedOk (H : HttpNet GF) : Serve_sharedSpecOf (@! _root_.Perennial.net.http.Serve) H := by
  intro l h a Rs
  wp_start as ⟨Hl, Hh, Hs⟩
  wp_auto
  wp_apply (ServerServe_ok H «$r0_ptr» _ l a Rs) $$ [«$r0» Hl Hh Hs] as %err -
  · iframe «$r0» Hh Hs
    iunfold httpListenerServe at Hl
    iunfold httpProtoAtG at Hl
    icases Hl with ⟨Hl, %hP, %hX, %π, #Hp⟩
    isplitr
    · unfold httpSrvCfgOk
      isplitr
      · ipureintro; rfl
      isplitr
      · ileft; ipureintro; rfl
      · ileft; ipureintro; rfl
    unfold httpLisServeP
    isplitr
    · ipureintro; exact hP
    iexists hX, π
    iframe Hp
    iright; iexact Hl
  iapply HΦ; itrivial

/-- `Serve_spec`, of a listener that is `Serve`'s own. -/
theorem Serve_ok (H : HttpNet GF) : Serve_spec H :=
  Serve_specOf_of_shared _ H (Serve_sharedOk H)

/-- `Error_spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem Error_ok (H : HttpNet GF) : Error_spec H := by
  unfold Error_spec
  simp only [func_unfold]
  exact Error_implOk_lit H

/-- `NewRequest_spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem NewRequest_ok : NewRequest_spec (GF := GF) := by
  unfold NewRequest_spec
  simp only [func_unfold]
  exact NewRequest_implOk_lit 

/-- `NewServeMux_spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem NewServeMux_ok : NewServeMux_spec (GF := GF) := by
  unfold NewServeMux_spec
  simp only [func_unfold]
  exact NewServeMux_implOk_lit 

/-- `WithContext_spec` from the axiom on the body the `Assumptions` pin the method to. -/
theorem WithContext_ok : WithContext_spec (GF := GF) := by
  intro r R K ctx
  wp_start as Hpre
  wp_apply (WithContext_implOk_lit r R K ctx) $$ [$Hpre]
  iexact HΦ

/-- `ClientGet_spec` from the axiom on the body the `Assumptions` pin the method to. -/
theorem ClientGet_ok (H : HttpNet GF) : ClientGet_spec H := by
  intro c rt ti tmo cr a path h1 h2 h3 h4 h5 h6
  wp_start as Hpre
  wp_apply (ClientGet_implOk_lit H c rt ti tmo cr a path h1 h2 h3 h4 h5 h6) $$ [$Hpre]
  iexact HΦ

/-- `Handle_spec` from the axiom on the body the `Assumptions` pin the method to. -/
theorem Handle_ok : Handle_spec (GF := GF) := by
  intro m regs pat h
  wp_start as Hpre
  wp_apply (Handle_implOk_lit m regs pat h) $$ [$Hpre]
  iexact HΦ

/-- `HandleFunc_spec` from the axiom on the body the `Assumptions` pin the method to. -/
theorem HandleFunc_ok : HandleFunc_spec (GF := GF) := by
  intro hdbg m regs pat f
  wp_start as Hpre
  wp_apply (HandleFunc_implOk_lit hdbg m regs pat f) $$ [$Hpre]
  iexact HΦ

/-- `CloseIdleConnections_spec` from the axiom on the body the `Assumptions` pin the method to. -/
theorem CloseIdleConnections_ok : CloseIdleConnections_spec (GF := GF) := by
  intro tr
  iintro #Htok
  ihave #Ht := CloseIdleConnections_implOk_lit tr $$ Htok
  wp_start
  wp_apply Ht
  iapply HΦ
  itrivial

end derived

end http
end EtcdGrove
end Perennial
