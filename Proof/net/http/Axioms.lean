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
(`netOwner`). -/
axiom Serve_implOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) : Serve_implSpec _root_.Perennial.net.http.Serve.impl H

/-- A request body's `Read` (`bodyRead_spec`): Go's server body reader of a request's
`Content-Length` or chunked body; a body cut short is `io.ErrUnexpectedEOF`, not `EOF`.  (etcd-grove#94 batch S http2, 2026-12-16)
Typed (`bodyRead_typedSpec`): its body a `*body`, `noBody` or `*expectContinueReader` (`srvBodyTyOk`), whose method the `Assumptions` pin (goose `trusted`);
`bodyRead_ok` is a theorem from it (`notes/axiom-review/pinS-http2.md`). -/
axiom bodyRead_typedOk [_root_.Perennial.net.http.Assumptions] : bodyRead_typedSpec (GF := GF)

/-- (D42, rafthttp stage 7e: the snapshot handler's) A streamed request body's `Read`
(`bodyStreamRead_spec`): Go's server reader of a chunked body, whose bytes are a prefix of what the
client's reader yielded, `EOF` only where its stream ended (the file header's physical assumption,
`Boundary.lean`). (#88 F1, 2026-12-06) It also keeps `bodyStream`'s `copyReadsOnly` clause: a body that
has yielded a byte is read by `io.Copy` only through `Read` (true of go1.27.3's server bodies:
`bodyStream`'s docstring; `examples/axiomcx/srvbodytypes`).  (etcd-grove#94 batch S http2, 2026-12-16)
Typed (`bodyStreamRead_typedSpec`): its body a `*body`, `noBody` or `*expectContinueReader` (`srvBodyTyOk`), whose method the `Assumptions` pin (goose `trusted`);
`bodyStreamRead_ok` is a theorem from it (`notes/axiom-review/pinS-http2.md`). -/
axiom bodyStreamRead_typedOk [_root_.Perennial.net.http.Assumptions] : bodyStreamRead_typedSpec (GF := GF)


/-- `(*response).requestTooLarge()` (`requestTooLarge_typedSpec`; etcd-grove#94 pinB4, 2026-12-16, coordinator-E
7778942194): go1.27.3 `net/http/server.go:566-572` sets `Connection: close` in the handler's header map unless the
header was already written, and two `*response` fields `respHdrs` does not see. Goose `trusted` (`response`'s type is not
translated); the `Assumptions` pin `*response`'s method to `response.requestTooLarge.impl`. Its one caller is
`maxBytesReader.Read` (translated, `request.go:1262-1268`), past its limit; Go check of both paths
(`examples/axiomcx/requesttoolarge`). Replaces `MaxBytesReader_implOk` (now a theorem over the translated
`MaxBytesReader` and `maxBytesReader.Read`). -/
axiom requestTooLarge_typedOk [_root_.Perennial.net.http.Assumptions] : requestTooLarge_typedSpec (GF := GF)

/-- A request body's `Close()` (`ReqBodyClose_spec`; #85 R4, approved by Upamanyu, #85 7400889674).  (etcd-grove#94 batch S http2, 2026-12-16)
Typed (`ReqBodyClose_typedSpec`): its body a `*body`, `noBody` or `*expectContinueReader` (`srvBodyTyOk`), whose method the `Assumptions` pin (goose `trusted`, `noBody.Close` translated);
`ReqBodyClose_ok` is a theorem from it (`notes/axiom-review/pinS-http2.md`). -/
axiom ReqBodyClose_typedOk [_root_.Perennial.net.http.Assumptions] : ReqBodyClose_typedSpec (GF := GF)

/-- `ResponseWriter.WriteHeader` of a final status (`respWriteHeader_spec`).  (etcd-grove#94 batch S http2, 2026-12-16)
Typed (`respWriteHeader_typedSpec`): its writer a `*response`, whose method the `Assumptions` pin (goose `trusted`);
`respWriteHeader_ok` is a theorem from it (`notes/axiom-review/pinS-http2.md`). -/
axiom respWriteHeader_typedOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) : respWriteHeader_typedSpec H

/-- `ResponseWriter.Header()` before the commit (`RespHeader_spec`): the writer's header map, lent.  (etcd-grove#94 batch S http2, 2026-12-16)
Typed (`RespHeader_typedSpec`): its writer a `*response`, whose method the `Assumptions` pin (goose `trusted`);
`RespHeader_ok` is a theorem from it (`notes/axiom-review/pinS-http2.md`). -/
axiom RespHeader_typedOk [_root_.Perennial.net.http.Assumptions] : RespHeader_typedSpec (GF := GF)

/-- `io.ReadAll` of a prefix reader (`ReadAll_spec`): it reads until `EOF` or an error. -/
axiom ReadAll_ok [_root_.Perennial.io.Assumptions] : ReadAll_spec (GF := GF)

/-- `Flusher.Flush` of a response writer (`Flush_spec`).  (etcd-grove#94 batch S http2, 2026-12-16)
Typed (`Flush_typedSpec`): its writer a `*response`, whose method the `Assumptions` pin (goose `trusted`);
`Flush_ok` is a theorem from it (`notes/axiom-review/pinS-http2.md`). -/
axiom Flush_typedOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) : Flush_typedSpec H

/-- `http.Error` (`Error_spec`): its headers, `WriteHeader(code)`, `fmt.Fprintln(w, msg)`. -/
axiom Error_implOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) : Error_implSpec _root_.Perennial.net.http.Error.impl H

/-- `Request.WithContext` (`WithContext_spec`): a shallow copy with the context. -/
axiom WithContext_implOk [_root_.Perennial.net.http.Assumptions] : WithContext_implSpec (GF := GF) _root_.Perennial.net.http.Request.WithContext.impl

/-- `io.ReadAll` of a response body (`ReadAll_resp_spec`). -/
axiom ReadAll_resp_ok [_root_.Perennial.io.Assumptions] (H : HttpNet GF) : ReadAll_resp_spec H

/-- A response body's `Read`, to `io.EOF` the whole body (`respRead_spec`; T1 (B) of `notes/ttlhttp-plan.md`).
(etcd-grove#94 batch B r3, 2026-12-16) Typed (`respRead_typedSpec`): its body a `noBody`, `*body`, `*bodyEOFSignal`,
`*gzipReader` or `*cancelTimerBody` (`cliBodyTyOk`), whose method the `Assumptions` pin (goose `trusted`); `respRead_ok`
is a theorem from it (`notes/axiom-review/pinB-r3.md`). -/
axiom respRead_typedOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) : respRead_typedSpec H

/-- A response body's reader gives up its guarantee (`respReadAny_of_spec`; stage 7d). -/
axiom respReadAny_of_ok (H : HttpNet GF) : respReadAny_of_spec H

/-- `io.ReadAll` of a response body read without a guarantee (`ReadAll_any_spec`; stage 7d). -/
axiom ReadAll_any_ok [_root_.Perennial.io.Assumptions] : ReadAll_any_spec (GF := GF)

/-- A response body's `Close` (`RespClose_spec`). (etcd-grove#94 batch B r3, 2026-12-16) Typed (`RespClose_typedSpec`):
its body of `cliBodyTyOk`, whose method the `Assumptions` pin (goose `trusted`, `noBody.Close` translated);
`RespClose_ok` is a theorem from it (`notes/axiom-review/pinB-r3.md`). -/
axiom RespClose_typedOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) : RespClose_typedSpec H

/-- (2026-10-23, stage 5e-3: the stream reader's `dial`) `http.NewRequest` (`NewRequest_spec`). Its host premise
`urlHostOk` is a grammar since hNS H7 N5 (2026-12-08, #84 7507725931 C; evidence `examples/premisefix/httphost`): every
grammar host keeps `Host = host`; it claims nothing about which listener the host reaches. -/
axiom NewRequest_implOk [_root_.Perennial.net.http.Assumptions] : NewRequest_implSpec (GF := GF) _root_.Perennial.net.http.NewRequest.impl

/-- (T1 of #85, 2026-12-04; approved, narrowed, by coordinator-E for Upamanyu, #85 7404301648, 7406929024)
`c.Get(url)` of a client built exactly as etcd's `getClusterFromRemotePeers` builds it (`ClientGet_spec`'s docstring;
evidence `examples/axiomcx/clientget/`, review `notes/axiom-review/http-clientget.md`). Its host premise `urlHostOk`
is a grammar since hNS H7 N5 (2026-12-08, #84 7507725931 C; `examples/premisefix/httphost`). Grammar hosts can alias
one listener (`127.0.0.1:0PORT`, `LocalHost:PORT`); what rules out an alias answering for a protocol is the premise
`httpProtoAt a`, whose only producer `addr_set_proto` spends `addrUnset a`, given only by `addrs_start` under the
canonical `Net.addrOk`. -/
axiom ClientGet_implOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) : ClientGet_implSpec _root_.Perennial.net.http.Client.Get.impl H

/-- (stage 5e-3) `url.URL.String` of a plain URL (`URLString_spec`). -/
axiom URLString_ok [_root_.Perennial.net.url.Assumptions] : URLString_spec (GF := GF)

/-- (rafthttp stage 6e) a request's `URL` field, read-only (`reqURL_spec`). -/
axiom reqURL_ok : reqURL_spec (GF := GF)

/-- (rafthttp stage 6e) `url.URL.String` of any URL (`URLStringAny_spec`; restated 2026-10-27, D22
J-T: a URL of only `http` and a plain host renders as `http://` and the host). -/
axiom URLStringAny_ok [_root_.Perennial.net.url.Assumptions] : URLStringAny_spec (GF := GF)

/-- (2026-10-23, stage 5f: the stream writer's) `ResponseWriter.Write` (`respWrite_spec`): writes a
prefix of its bytes, all unless it fails (`io.Writer`'s contract).  (etcd-grove#94 batch S http2, 2026-12-16)
Typed (`respWrite_typedSpec`): its writer a `*response`, whose method the `Assumptions` pin (goose `trusted`);
`respWrite_ok` is a theorem from it (`notes/axiom-review/pinS-http2.md`). -/
axiom respWrite_typedOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) : respWrite_typedSpec H

/-- (stage 5f: the stream reader's `stop`) a response body's `Close` from any goroutine
(`RespCloseAny_spec`; Go's body supports a `Close` concurrent with a `Read`). (etcd-grove#94 batch B r3, 2026-12-16)
Typed (`RespCloseAny_typedSpec`): its body of `cliBodyTyOk`, whose method the `Assumptions` pin; `RespCloseAny_ok` is a
theorem from it (`notes/axiom-review/pinB-r3.md`). -/
axiom RespCloseAny_typedOk [_root_.Perennial.net.http.Assumptions] : RespCloseAny_typedSpec (GF := GF)

/-- (stage 6c: `rafthttp.Transport.Stop`) closing a `*http.Transport` round tripper's idle
connections (`CloseIdleConnections_spec`). -/
axiom CloseIdleConnections_implOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) : CloseIdleConnections_implSpec _root_.Perennial.net.http.Transport.CloseIdleConnections.impl H

/-- (stage 6c: `rafthttp.Transport.Handler`) `http.NewServeMux()` (`NewServeMux_spec`). -/
axiom NewServeMux_implOk [_root_.Perennial.net.http.Assumptions] : NewServeMux_implSpec (GF := GF) _root_.Perennial.net.http.NewServeMux.impl

/-- (stage 6c) `m.Handle(pat, h)` of a pattern not yet registered (`Handle_spec`). -/
axiom Handle_implOk [_root_.Perennial.net.http.Assumptions] : Handle_implSpec (GF := GF) _root_.Perennial.net.http.ServeMux.Handle.impl

/-- (#85 R4, approved by Upamanyu, #85 7400889674: `etcdhttp.newPeerHandler`) `m.HandleFunc(pat, f)` of a
non-nil function at a literal pattern not yet registered (`HandleFunc_spec`;
`notes/axiom-review/http-handlefunc.md`). -/
axiom HandleFunc_implOk [_root_.Perennial.net.http.Assumptions] : HandleFunc_implSpec (GF := GF) _root_.Perennial.net.http.ServeMux.HandleFunc.impl

/-- (stage 6c) a built mux's dispatch (`mux_handlerOk_spec`). (etcd-grove#94 batch S, 2026-12-16) It takes net/http's
`Assumptions`, which pin the `*ServeMux`'s `ServeHTTP` (goose `trusted`) to the `opaque` `ServeMux.ServeHTTP.impl`:
the claim is about that body, not about whatever an instance binds the method entry to. No witness: a shared model of
`muxOwn`, `handlerFor`, `respWriter`, `reqAt` needed (`notes/axiom-review/pinS-http.md`). -/
axiom mux_handlerOk_ok [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) : mux_handlerOk_spec H

end axioms

section typedDerived
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.net.http.Assumptions]

open Iris.ProofMode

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
theorem mbr_readerOk (l : Loc) (wr : GoInterface) (ri : GoInterfaceOk) (n0 : w64) (S F : List w8 → IProp GF)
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
etcd-grove#94 pinB4, 2026-12-16: until then the axiom `MaxBytesReader_implOk` over a trusted body): `n` clamped at `0`,
a fresh `&maxBytesReader{w, r, n, n}`, whose `Read` keeps `mbrState` (`mbr_readerOk`). -/
theorem MaxBytesReader_implOk :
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
  · have hmb := mbr_readerOk (GF := GF) l wr ri n0 S F E hs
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

/-- `MaxBytesReader_spec` from `MaxBytesReader_implOk` on the body the `Assumptions` pin the entry to. -/
theorem MaxBytesReader_ok : MaxBytesReader_spec (GF := GF) := by
  unfold MaxBytesReader_spec
  simp only [func_unfold]
  exact MaxBytesReader_implOk

end maxBytes

section derived
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.net.http.Assumptions]

open Iris.ProofMode

/-- `Serve_spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem Serve_ok (H : HttpNet GF) : Serve_spec H := by
  unfold Serve_spec
  simp only [func_unfold]
  exact Serve_implOk H

/-- `Error_spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem Error_ok (H : HttpNet GF) : Error_spec H := by
  unfold Error_spec
  simp only [func_unfold]
  exact Error_implOk H

/-- `NewRequest_spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem NewRequest_ok : NewRequest_spec (GF := GF) := by
  unfold NewRequest_spec
  simp only [func_unfold]
  exact NewRequest_implOk 

/-- `NewServeMux_spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem NewServeMux_ok : NewServeMux_spec (GF := GF) := by
  unfold NewServeMux_spec
  simp only [func_unfold]
  exact NewServeMux_implOk 

/-- `WithContext_spec` from the axiom on the body the `Assumptions` pin the method to. -/
theorem WithContext_ok : WithContext_spec (GF := GF) := by
  intro r R K ctx
  wp_start as Hpre
  wp_apply (WithContext_implOk r R K ctx) $$ [$Hpre]
  iexact HΦ

/-- `ClientGet_spec` from the axiom on the body the `Assumptions` pin the method to. -/
theorem ClientGet_ok (H : HttpNet GF) : ClientGet_spec H := by
  intro c rt ti tmo cr a path h1 h2 h3 h4 h5 h6
  wp_start as Hpre
  wp_apply (ClientGet_implOk H c rt ti tmo cr a path h1 h2 h3 h4 h5 h6) $$ [$Hpre]
  iexact HΦ

/-- `Handle_spec` from the axiom on the body the `Assumptions` pin the method to. -/
theorem Handle_ok : Handle_spec (GF := GF) := by
  intro m regs pat h
  wp_start as Hpre
  wp_apply (Handle_implOk m regs pat h) $$ [$Hpre]
  iexact HΦ

/-- `HandleFunc_spec` from the axiom on the body the `Assumptions` pin the method to. -/
theorem HandleFunc_ok : HandleFunc_spec (GF := GF) := by
  intro hdbg m regs pat f
  wp_start as Hpre
  wp_apply (HandleFunc_implOk hdbg m regs pat f) $$ [$Hpre]
  iexact HΦ

/-- `CloseIdleConnections_spec` from the axiom on the body the `Assumptions` pin the method to. -/
theorem CloseIdleConnections_ok (H : HttpNet GF) : CloseIdleConnections_spec H := by
  intro ti hty
  iintro Hrt
  ihave ⟨%tr, %Htv, #Ht⟩ := CloseIdleConnections_implOk H ti hty $$ Hrt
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
