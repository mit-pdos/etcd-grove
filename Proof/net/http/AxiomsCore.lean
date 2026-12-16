/-
**The HTTP boundary's axioms** (rafthttp stage 4e, 2026-10-23; D38a, D38b, D38c): the statements
of `Proof/net/http/Boundary.lean` the proofs use, assumed, and the registration of an address's
protocol (until #84 S3, 2026-12-04). Lean-first. Each is a fact about Go's `net/http`, `io` and `bytes` (read against the
statement's docstring in `Boundary.lean`); the specs not listed (`HeaderGet_spec`)
stay statements until a proof uses them. (prove-http3, 2026-11-21) `ReadFull_stream_ok` is proved
here over Perennial's `io.ReadFull` and `bodyStreamRead_ok`, and (#94 pinB r1, 2026-12-16) `ReadFull_resp_ok` over it
and `respRead_ok`; `Header.Set` and `Get`'s
(`HeaderSet_ok`, `HeaderSetPtr_ok`, `HeaderGetPtr_ok`, `HeaderGetOwnPtr_ok`) are theorems of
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
def Serve_implSpec (impl : val) (H : HttpNet GF) : Prop := Serve_specOf impl H

def MaxBytesReader_implSpec (impl : val) : Prop :=
  ∀ (wr : GoInterface) (ri : GoInterfaceOk) (S F : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (n : w64) (hs : List (GoString × GoString)),
    ⊢ {{ readerOkUntil (GF := GF) io.scratchOut ri S F E ∗ □ (∀ r e, E r e -∗ mbErrTree e) ∗ S [] ∗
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
    u = urlOf host path → urlHostOk host → path.head? = some (W8 47) →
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

def CloseIdleConnections_implSpec (impl : val) (H : HttpNet GF) : Prop :=
  ∀ ti : GoInterfaceOk, ti.ty = go.GoType.PointerType _root_.Perennial.net.http.Transport.ty →
    ⊢ roundTripperOk H (GoInterface.ok ti) -∗ ∃ tr : Loc, ⌜ti.v = #tr⌝ ∗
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

def Serve_implSpecP (impl : val) (Q : HttpPreds GF) (H : HttpNet GF) : Prop := Serve_specOfP impl Q H

def MaxBytesReader_implSpecP (impl : val) (Q : HttpPreds GF) : Prop :=
  ∀ (wr : GoInterface) (ri : GoInterfaceOk) (S F : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (n : w64) (hs : List (GoString × GoString)),
    ⊢ {{ readerOkUntil (GF := GF) io.scratchOut ri S F E ∗ □ (∀ r e, E r e -∗ mbErrTree e) ∗ S [] ∗
          respHdrsP Q wr hs }}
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
              ⌜r <+: r'⌝ ∗ (S r' ∨ F r') ∗ respHdrsP Q wr hs' ∗
              ⌜hs' = hs ∨ hs' = hdrSet hs go!"Connection" go!"close"⌝) }}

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
    u = Q.urlOf host path → urlHostOk host → path.head? = some (W8 47) →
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

def WithContext_implSpecP (impl : val) (Q : HttpPreds GF) : Prop :=
  ∀ (r : Loc) (R : HReq) (K : Body) (ctx : GoInterfaceOk),
    ⊢ {{ reqOwnP Q r R ∗ reqStreamP Q r K }}
        (App (App (Val impl) (Val #r))
          (Val #(GoInterface.ok ctx)))
      {{ (r' : Loc), RET #r'; reqOwnP Q r' R ∗ reqStreamP Q r' K ∗ reqCtxP Q r' ctx }}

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

def CloseIdleConnections_implSpecP (impl : val) (Q : HttpPreds GF) (H : HttpNet GF) : Prop :=
  ∀ ti : GoInterfaceOk, ti.ty = go.GoType.PointerType _root_.Perennial.net.http.Transport.ty →
    ⊢ roundTripperOkP Q H (GoInterface.ok ti) -∗ ∃ tr : Loc, ⌜ti.v = #tr⌝ ∗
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

def Flush_implSpecP (impl : val) (Q : HttpPreds GF) (H : HttpNet GF) : Prop :=
  ∀ (wr : GoInterface) (wi : GoInterfaceOk) (a : GoString) (R : HReq) (γk : GName)
    (st : Option w64) (w : List w8),
    wr = GoInterface.ok wi → wi.ty = go.GoType.PointerType _root_.Perennial.net.http.response.ty → st.isSome →
    ⊢ {{ respWriterP Q H wr a R γk st w }}
        (App (App (Val impl) (Val wi.v)) (Val #()))
      {{ RET #(); respWriterP Q H wr a R γk st w }}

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

def respReadAny_of_specP (Q : HttpPreds GF) (H : HttpNet GF) : Prop :=
  ∀ (rd : GoInterface) (R : HReq) (γk : GName) (st : w64) (r : List w8),
    respReaderP Q H rd R γk st r ⊢ respReadAnyP Q rd

def ReadAll_any_specP (Q : HttpPreds GF) : Prop :=
  ∀ (rd : GoInterface),
    ⊢ {{ respReadAnyP Q rd }}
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
          (⌜muxRedirBody w⌝ → (H.proto a).resp R γk (W64 307) w)) -∗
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

/-- (rafthttp stage 6d, 2026-10-24: the examples' members serving their raft handler) `http.Serve`
of a registered listener with a handler of its address's protocol (`Serve_spec`): it serves each
request on its own goroutine, lending it one of `httpProcSlots` copies of the handler's resource,
and returns an error if it returns. It replaces D21 M5's `net/http.Serve` axiom (on the opaque
`raftHandlerOf`): what that axiom asserted of rafthttp's handlers is now proved (`Transport.Handler`,
`handlerOk`), and the deployment fact (the address served by its member's handler) is the
registration's (`httpListenerAt`, over `httpProtoAtG`; until 2026-12-04 the axiom `register`) and the directory's
(`netOwner`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `Serve_implOk_lit`. -/
axiom Serve_implOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) :
    Serve_implSpecP _root_.Perennial.net.http.Serve.impl (httpPredsLit : HttpPreds GF) H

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


/-- `http.MaxBytesReader` (`MaxBytesReader_spec`; #85 R4, approved by Upamanyu, #85 7400889674). (etcd-grove#94 N2b,
2026-12-15) Its post pins the returned reader to a `*maxBytesReader` (go1.27.3 `request.go:1213`), and takes
`net.http.Assumptions`, which pin that type's `Read` to `maxBytesReader.Read.impl`: the post's `io.readerOkOut` is a claim
about that body, the same in every instance.
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `MaxBytesReader_implOk_lit`. -/
axiom MaxBytesReader_implOk [_root_.Perennial.net.http.Assumptions] :
    MaxBytesReader_implSpecP _root_.Perennial.net.http.MaxBytesReader.impl (httpPredsLit : HttpPreds GF)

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

/-- A response body's reader gives up its guarantee (`respReadAny_of_spec`; stage 7d).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `respReadAny_of_ok`. -/
axiom respReadAny_of_okP (H : HttpNet GF) : respReadAny_of_specP (httpPredsLit : HttpPreds GF) H

/-- `respReadAny_of_okP` at its old statement, `respReadAny_of_spec` (`rfl` of the predicates). -/
theorem respReadAny_of_ok (H : HttpNet GF) : respReadAny_of_spec H :=
  respReadAny_of_okP H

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
connections (`CloseIdleConnections_spec`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `CloseIdleConnections_implOk_lit`. -/
axiom CloseIdleConnections_implOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) :
    CloseIdleConnections_implSpecP _root_.Perennial.net.http.Transport.CloseIdleConnections.impl (httpPredsLit : HttpPreds GF) H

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
theorem `mux_handlerOk_ok`. -/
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


section derived
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.net.http.Assumptions]

open Iris.ProofMode

/-- `Serve_implOk`'s old statement, `Serve_implSpec` of the body, from the axiom at the literal record (`rfl`). -/
theorem Serve_implOk_lit (H : HttpNet GF) : Serve_implSpec (GF := GF) _root_.Perennial.net.http.Serve.impl H :=
  Serve_implOk H

/-- `MaxBytesReader_implOk`'s old statement, `MaxBytesReader_implSpec` of the body, from the axiom at the literal record (`rfl`). -/
theorem MaxBytesReader_implOk_lit : MaxBytesReader_implSpec (GF := GF) _root_.Perennial.net.http.MaxBytesReader.impl :=
  MaxBytesReader_implOk

/-- `Error_implOk`'s old statement, `Error_implSpec` of the body, from the axiom at the literal record (`rfl`). -/
theorem Error_implOk_lit (H : HttpNet GF) : Error_implSpec (GF := GF) _root_.Perennial.net.http.Error.impl H :=
  Error_implOk H

/-- `WithContext_implOk`'s old statement, `WithContext_implSpec` of the body, from the axiom at the literal record (`rfl`). -/
theorem WithContext_implOk_lit : WithContext_implSpec (GF := GF) _root_.Perennial.net.http.Request.WithContext.impl :=
  WithContext_implOk

/-- `NewRequest_implOk`'s old statement, `NewRequest_implSpec` of the body, from the axiom at the literal record (`rfl`). -/
theorem NewRequest_implOk_lit : NewRequest_implSpec (GF := GF) _root_.Perennial.net.http.NewRequest.impl :=
  NewRequest_implOk

/-- `ClientGet_implOk`'s old statement, `ClientGet_implSpec` of the body, from the axiom at the literal record (`rfl`). -/
theorem ClientGet_implOk_lit (H : HttpNet GF) : ClientGet_implSpec (GF := GF) _root_.Perennial.net.http.Client.Get.impl H :=
  ClientGet_implOk H

/-- `CloseIdleConnections_implOk`'s old statement, `CloseIdleConnections_implSpec` of the body, from the axiom at the literal record (`rfl`). -/
theorem CloseIdleConnections_implOk_lit (H : HttpNet GF) : CloseIdleConnections_implSpec (GF := GF) _root_.Perennial.net.http.Transport.CloseIdleConnections.impl H :=
  CloseIdleConnections_implOk H

/-- `NewServeMux_implOk`'s old statement, `NewServeMux_implSpec` of the body, from the axiom at the literal record (`rfl`). -/
theorem NewServeMux_implOk_lit : NewServeMux_implSpec (GF := GF) _root_.Perennial.net.http.NewServeMux.impl :=
  NewServeMux_implOk

/-- `Handle_implOk`'s old statement, `Handle_implSpec` of the body, from the axiom at the literal record (`rfl`). -/
theorem Handle_implOk_lit : Handle_implSpec (GF := GF) _root_.Perennial.net.http.ServeMux.Handle.impl :=
  Handle_implOk

/-- `HandleFunc_implOk`'s old statement, `HandleFunc_implSpec` of the body, from the axiom at the literal record (`rfl`). -/
theorem HandleFunc_implOk_lit : HandleFunc_implSpec (GF := GF) _root_.Perennial.net.http.ServeMux.HandleFunc.impl :=
  HandleFunc_implOk

/-- `Serve_spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem Serve_ok (H : HttpNet GF) : Serve_spec H := by
  unfold Serve_spec
  simp only [func_unfold]
  exact Serve_implOk_lit H

/-- `MaxBytesReader_spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem MaxBytesReader_ok : MaxBytesReader_spec (GF := GF) := by
  unfold MaxBytesReader_spec
  simp only [func_unfold]
  exact MaxBytesReader_implOk_lit 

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
theorem CloseIdleConnections_ok (H : HttpNet GF) : CloseIdleConnections_spec H := by
  intro ti hty
  iintro Hrt
  ihave ⟨%tr, %Htv, #Ht⟩ := CloseIdleConnections_implOk_lit H ti hty $$ Hrt
  iexists tr
  isplitr
  · ipureintro; exact Htv
  · wp_start
    wp_apply Ht
    iapply HΦ
    itrivial

end derived

end http
end EtcdGrove
end Perennial
