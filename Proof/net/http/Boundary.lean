/-
**The HTTP boundary of rafthttp** (D38 (A), stage 2; `notes/rafthttp-http-boundary.md`, reviewed by
the user 2026-10-22). Lean-first. Definitions and the statements of the boundary's specs
(`…_spec : Prop`); the proofs take them as hypotheses, and those they use are trust-boundary
axioms in `Proof/net/http/Axioms.lean` (stage 4e, 2026-10-23). The registration of an address's
protocol is defined here, over the net extension (`httpProtoAtG`, `http_set_proto`; #84 S3, 2026-12-04).

The model (the note's points 1-6):
* An `HReq` is what a client sends: method, host (the address `http://host` names), path, headers
  (as set, in order) and body bytes.
* An `HttpNet` fixes, for the whole run, each address's protocol (`Proto`): a persistent predicate
  `req` on the requests sent to it and `resp` on a request, the status its handler set and the
  bytes the handler wrote. A program's peer addresses are its own (`netAddrFree`); every request a
  server of the program receives comes from a client of the program that went through
  `RoundTrip` (the closed-world statement, accepted 2026-10-22), so the handler gets `□ req R` of
  the request `R` it receives, and the client gets `□ resp R st w` of the response's status and of
  the bytes it reads (a prefix of `w`).
* Body streams are prefixes; a request body's reader returns `EOF` only at the end. Any operation
  may fail with an error.
* The response's status is the one the handler set (revised 2026-10-22: a `403`/`410` is
  `errMemberRemoved`, which matters in a dynamic cluster), or one of the server's own answers
  (below, http-boundary-fix).
* (2026-10-23, stage 4e) **An address's protocol is registered once.** `HttpNet` names a protocol
  for every address, but a spec stated for any `H` would let a client and a server of one
  address use different ones. So the protocol a client sends with and the one a server serves
  with are tied to the address. (#84 S3, 2026-12-04, `notes/net-http-multimachine-axioms.md`) The tie
  is the net extension's per-address registry, shared by every machine of a run: `httpProtoAtG a P`
  (persistent, global) says `a`'s net protocols are net/http's for `P` (`addrProto a (httpCliP P)
  (httpSrvP P)`, opaque protocols with no law), set once from the unset address (`http_set_proto`,
  over `addr_set_proto`, which spends `addrUnset a`). A client needs `httpProtoAt a P` of a request's
  host (`httpProtoAtG a P` and `proxyOk a`, no proxy in its process); a server's listener
  `httpListenerAt l a P` is the listener open at `a` (`netListenerOpen`, whose `lisAt` ties the Go
  value to the extension's listener at `a`) and `httpProtoAtG a P`. Raw net code at `a` writes
  nothing a client or server of `a` reads (only the empty write meets the opaque protocols). Until
  then a ghost registry of this repository's own: `http.reserve` (from the exclusive
  `httpProtoFree a` program start gave, D39a) gave `httpProtoAt a P` (opaque) and the right to serve
  `httpProtoOwn a P`, and `http.register` turned that and the listener with its claim `addrClaim a`
  into the opaque `httpListenerAt l a P`: a registry no member of a distributed run could get.
* **A new spec that sends a request** (2026-12-25) takes `httpProtoAt` of the address it sends to, and must not follow a redirect
  (`redirLastOk`, or `RoundTrip` called directly) unless it has `httpProtoAt` of every target it follows. A followed `Location` can name
  a gRPC address, and `GET /…` there makes the axiom `grpcCliPI_first` false (`Proof/google_golang_org/grpc/InvGrpcDialOk.lean`); it can also
  carry a query (`reqAt`). Add the sender to the list in `notes/axiom-review/http-reqat-no-query.md`.
* (2026-10-23, D38b, the user's choice) **A request is handled at most once**: `RoundTrip` takes a
  fresh exclusive ghost ticket (`reqTicket γk`) and the handler of the request receives it; the
  protocols are indexed by the ticket's name. Go's client never replays a `POST` without an
  idempotency key (`Request.isReplayable`), and its server runs one handler per request it reads.
  What a one-shot payload needs: the receiver withdraws a deposit with the ticket, so only once.
  (http-boundary-fix, 2026-11-14) Only the handler of a request never replayed (`onceOnly`)
  receives the ticket (`reqTicketOnce`): Go replays a `GET` whose response read fails on a reused
  connection, so one `RoundTrip` may run its handler twice.
* (http-boundary-fix, 2026-11-14) **A response's status is a handler's or the server's own**: Go's
  server answers some requests itself (`srvStatuses`: `400`, `417`, `431`, `501`, `505`), and every
  registered protocol admits those answers (`Proto.srvOk`).
* (renewhttp-fix, 2026-12-03) **Every registered protocol admits etcd's names-only clients' requests**
  (`Proto.namesOnlyOk`): `leasehttp.RenewHTTP` and the other names-only peer clients (rafthttp's prober among them) send to a peer URL
  (`http://` and a host, then the endpoint's fixed path: never a query, `reqAt`), with a protocol fact of the host (`httpProtoAt host P`) but none about which requests `P` admits, so a server's handler is promised `req` of their requests only if
  every protocol admits them (`namesOnlyReq`; `notes/axiom-review/renewhttp-anyurl.md`). (lease 7(b), 2026-12-09)
  A `POST` to `/leases/internal` only with a time-to-live request in its body (`leaseTTLReqOk`, `LeaseIntBody.lean`).
* (2026-10-24, D42, rafthttp stage 7b) **A request's body is fixed or streamed.** A fixed body's
  bytes are the request's (`HReq.body`, from `NewRequest`'s reader at its bytes). A streamed body
  is a reader whose bytes the client does not hold (rafthttp's snapshot: the envelope, then the
  merged snapshot's pipe), which Go sends chunked as `RoundTrip` reads it (`Body`). Each address's
  protocol says which requests are streamed (`Proto.streamed`), and states of a streamed request
  `sreq R γk Pre Φ`: its body's every prefix is in `Pre`, its every complete stream in `Φ`. The
  client sends a streamed request with a reader keeping that contract (`streamHas`); its handler
  reads the body with it (`bodyStream`): what it reads is in `Pre`, and in `Φ` once a read
  returns `EOF`. The physical assumption: a chunked body the server reads is a prefix of what the
  client's reader yielded, and ends with `EOF` only at the end of the reader's stream (a truncated
  one, as the client's reader failing or the connection dropping, ends with
  `io.ErrUnexpectedEOF`).
* A handler's contract is a WP whose postcondition also covers a panic (`Serve` recovers it), and
  each invocation borrows one of `httpProcSlots` resources (the concurrency bound, a physical fact:
  each handler is a goroutine with its own stack).

`http.Request` and `http.Response` are axiomatized types (Goose does not translate their
structs): the predicates speak of their fields' addresses.
-/
module

public import Proof.net.InvNet
public import Proof.net.ListenerServe
public import Proof.context.BgCancel
public import GeneratedProof.net.http
public import Proof.net.http.Base
public import Proof.errors.NewVar
public import Proof.bytes.Reader
public import Proof.errors.ErrStr
public import Perennial.Proof.io.Reader
public import Proof.io.DrainReader
public import GeneratedProof.net.url
public import Proof.net.url.PkgInit
public import Proof.net.url.Defs
public import Perennial.Code.io
public import Perennial.Code.bytes
public import Perennial.Proof.bytes.BufferBasics
public import Perennial.Code.encoding.binary
public import Perennial.Proof.ProofPrelude
public import Perennial.Ghost.DGhostVar
public import Proof.unicode.utf8.Valid
public import Perennial.Proof.errors.Base
public import GooseLang.Ext.Fs.World
public import Proof.net.http.ProxyEnv
public import Proof.net.http.LeaseIntBody

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI

/-- **A request as a client sends it** (see the file header). -/
structure HReq where
  meth : GoString
  host : GoString
  path : GoString
  hdr : List (GoString × GoString)
  body : List w8

section fields
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- The field `f` of the `*http.Request` at `r`. -/
abbrev reqF (f : GoString) (r : Loc) : Loc :=
  structFieldRef _root_.Perennial.net.http.Request f r

/-- The field `f` of the `*url.URL` at `u`. -/
abbrev urlF (f : GoString) (u : Loc) : Loc :=
  structFieldRef _root_.Perennial.net.url.URL f u

/-- The field `f` of the `*http.Response` at `r`. -/
abbrev respF (f : GoString) (r : Loc) : Loc :=
  structFieldRef _root_.Perennial.net.http.Response f r

end fields

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **An address's protocol** (persistent predicates; see the file header). -/
structure Proto (GF : BundledGFunctors) where
  req : HReq → GName → IProp GF
  req_pers : ∀ R γk, Persistent (req R γk)
  resp : HReq → GName → w64 → List w8 → IProp GF
  resp_pers : ∀ R γk st w, Persistent (resp R γk st w)
  /-- (2026-10-23, rafthttp stage 5e) The headers a handler of the request may commit. -/
  rhdr : HReq → List (GoString × GoString) → Prop
  /-- (2026-10-24, D42) **The requests sent with a streamed body** (see the file header). -/
  streamed : HReq → Prop
  /-- (D42) **A streamed request's contract** `sreq R γk Pre Φ`: of a request of ticket `γk`
  whose body's prefixes are in `Pre` and complete streams in `Φ` (see the file header). -/
  sreq : HReq → GName → (List w8 → Prop) → (List w8 → Prop) → IProp GF
  sreq_pers : ∀ R γk Pre Φ, Persistent (sreq R γk Pre Φ)

instance Proto.req_persistent (P : Proto GF) (R : HReq) (γk : GName) : Persistent (P.req R γk) :=
  P.req_pers R γk

instance Proto.resp_persistent (P : Proto GF) (R : HReq) (γk : GName) (st : w64) (w : List w8) :
    Persistent (P.resp R γk st w) :=
  P.resp_pers R γk st w

instance Proto.sreq_persistent (P : Proto GF) (R : HReq) (γk : GName) (Pre Φ : List w8 → Prop) :
    Persistent (P.sreq R γk Pre Φ) :=
  P.sreq_pers R γk Pre Φ

/-- **The statuses Go's server answers with itself, running no handler** (http-boundary-fix,
2026-11-14; go1.27.3 `net/http`): `400` (a request it cannot parse, `badRequestError`, or HTTP sent
to an HTTPS server), `417` (an `Expect` other than `100-continue`, `sendExpectationFailed`), `431`
(headers over `MaxHeaderBytes`, `errTooLarge`; HTTP/2's `handleHeaderListTooLong` too), `501` (a
transfer coding it does not support) and `505` (an unsupported protocol version), all in
`conn.serve` (`server.go:2083-2123`) or `readRequest` (`server.go:1063`). The mux's own answers
(`404`, `307`) are `mux_handlerOk_spec`'s, a `ServeMux`'s, not the server's. -/
def srvStatuses : List w64 := [W64 400, W64 417, W64 431, W64 501, W64 505]

/-- **The answers Go's server stack makes itself, as status and whole body** (T4 of #85, 2026-12-04; go1.27.3
`net/http`, `examples/axiomcx/srvbody/`, `notes/axiom-review/http-srvbody.md`; approved by coordinator-E for
Upamanyu, #85 7404301648, 7406929024). `conn.serve` (`server.go:2083-2123`), after the head
`HTTP/1.1 <st> <text>` with `Content-Type: text/plain; charset=utf-8` and `Connection: close`, writes
`"431 Request Header Fields Too Large"` (headers over `MaxHeaderBytes`, `errTooLarge`),
`"Unsupported transfer encoding"` at `501` (a transfer coding it does not support), `"<code> <text>: <reason>"` of
a `statusError` of `readRequest` (`server.go:1032-1090`: `505` for an unsupported protocol version; `400` for a
missing or malformed `Host`, an invalid header name or value) and `"400 Bad Request"` for every other request it
cannot parse; `sendExpectationFailed` (`server.go:2280-2296`) answers an `Expect` other than `100-continue` with
`417` and an empty body; and `ServeMux.ServeHTTP` answers a request for `*` (`RequestURI = "*"`, as the HTTP/2
preface `PRI * HTTP/2.0` that `namesOnlyReq` admits) with `400` and an empty body before it routes
(`server.go:2910-2915`), which `mux_handlerOk_spec` leaves to this list. Not listed, because `Serve_spec`'s server
never makes them: the TLS listener's `400` (`server.go:1999`; `Serve`'s listener is plain TCP), HTTP/2's own
answers (a zero `http.Server` serves no unencrypted HTTP/2: the preface reaches the handler), and
`globalOptionsHandler`'s `200` to `OPTIONS *` (not a status of `srvStatuses`; no spec builds an `OPTIONS` request).
Every status is one of `srvStatuses` (`srvAnswers_statuses`). -/
def srvAnswers : List (w64 × GoString) :=
  [(W64 400, go!"400 Bad Request"),
   (W64 400, go!"400 Bad Request: missing required Host header"),
   (W64 400, go!"400 Bad Request: malformed Host header"),
   (W64 400, go!"400 Bad Request: invalid header name"),
   (W64 400, go!"400 Bad Request: invalid header value"),
   (W64 400, go!""),
   (W64 417, go!""),
   (W64 431, go!"431 Request Header Fields Too Large"),
   (W64 501, go!"Unsupported transfer encoding"),
   (W64 505, go!"505 HTTP Version Not Supported: unsupported protocol version")]

theorem srvAnswers_statuses : ∀ p ∈ srvAnswers, p.1 ∈ srvStatuses := by decide

/-- **A protocol the server's own answers keep** (http-boundary-fix, 2026-11-14; T4 of #85, 2026-12-04: until then
every body at a status of `srvStatuses`, which admitted a `400` whose body is `[null]`, on which `bootstrap`'s
`NewClusterFromMembers` panics, `nonissues/etcd-bootstrap-members-null-panic.md`): its `resp` admits every answer of
`srvAnswers`, for any request and ticket, and its `rhdr` the empty headers (a server-made answer sets only keys of
`srvKeys`: `Content-Type`, `Connection`). Every address's HTTP protocol has it (`httpProtoAtG`), so `RoundTrip`'s
promise of `resp R γk st w` holds of a response no handler made (`examples/premisefix/httpsrvstatus`,
`examples/axiomcx/srvbody/`). -/
def Proto.srvOk (P : Proto GF) : Prop :=
  (∀ R γk st w, (st, w) ∈ srvAnswers → ⊢ P.resp R γk st w) ∧ ∀ R, P.rhdr R []

/-- (renewhttp-fix, 2026-12-03) **The header keys etcd's names-only peer clients set** (canonical):
`Content-Type` (`leasehttp.RenewHTTP`, `TimeToLiveHTTP`) and `Authorization`. -/
def namesOnlyHdrKeys : List GoString := [go!"Content-Type", go!"Authorization"]

/-- (renewhttp-fix, 2026-12-03) **A request etcd's names-only peer clients may send**.
`leasehttp.RenewHTTP` and `TimeToLiveHTTP` send fixed-body POSTs. The bootstrap client and
version monitors send GETs. Every registered protocol admits these requests through
`Proto.namesOnlyOk`. The deployment excludes promotion on peer addresses (#85 7398355843).
`etcdSvcW` has no `MemberPromote` entry and no contract supplies `promoteHTTPOk`.
A future sender of promotions must take the target's protocol or revisit this exclusion.
(F2 of #84 S3's axiom review, 2026-12-04, approved by
coordinator-E, #84 7397025787) Also a `PRI`: real grpc sends the HTTP/2 client preface (`PRI * HTTP/2.0`) at
`DialContext` to any address it is given, an HTTP one included, which grpc's model (connecting lazily) does not
model; Go's net/http server hands that request to the handler (`examples/axiomcx/grpcpri/`,
`notes/axiom-review/grpc-preface-anyaddr.md`), so every protocol must admit it too. (lease 7(b) Phase A,
2026-12-09, coordinator-E #84 7554378994) A `POST` to `/leases/internal` only with a body that decodes to a
`LeaseInternalRequest` with its `LeaseTimeToLiveRequest` set (`leaseTTLReqOk`, `LeaseIntBody.lean`): what etcd's
one sender of it, `TimeToLiveHTTP` (`leaseTimeToLive`'s follower arm), always sends, and what raft's protocol asks
(`raftProto`'s lease clause), so that no names-only sender can
make the lease handler dereference a nil request (`nonissues/etcd-leasehttp-internal-nil-ttlreq-panic.md`).
(peer-exclusion, 2026-12-12) No path under `/members/promote/`: no names-only sender in the proof sends there
(`ClientGet_spec` excludes it; `addPeerToProber.spec` takes `types.plainPeerURL` so its path is `/raft/probing`;
`RenewHTTP` sends to `/leases`; `TimeToLiveHTTP` sends to `/leases/internal`; `monitorClusterVersions` sends to
`/version`; grpc's `PRI` sends to `*`), so peer protocols (`raftProto`) may exclude `/members/promote/`. -/
def namesOnlyReq (R : HReq) : Prop :=
  (R.meth = go!"POST" ∨ R.meth = go!"GET" ∨ R.meth = go!"PRI") ∧ (∀ kv ∈ R.hdr, kv.1 ∈ namesOnlyHdrKeys) ∧
    (R.meth = go!"POST" ∧ R.path = go!"/leases/internal" → leaseTTLReqOk R.body) ∧
    ¬ go!"/members/promote/" <+: R.path

/-- (renewhttp-fix, 2026-12-03) **A protocol admits the names-only clients' requests** at each allowed path: none
is streamed (each is sent with a fixed body), and the request knowledge of each holds with no premise.
Every address's HTTP protocol has it, beside `srvOk` (`httpProtoAtG`; until #84 S3, 2026-12-04, `reserve` asked it): until then `RenewHTTP.spec` let a program
`POST` to an address whose protocol excluded the request, and `Serve_ok` promised the handler the
protocol's `req` of it (`examples/axiomcx/renewhttpanyurl/`). -/
def Proto.namesOnlyOk (P : Proto GF) : Prop :=
  ∀ R, namesOnlyReq R → ¬ P.streamed R ∧ ∀ γk, ⊢ P.req R γk

/-- **The program's HTTP network**: each address's protocol, fixed for the run. -/
structure HttpNet (GF : BundledGFunctors) where
  proto : GoString → Proto GF

/-- **A request's ticket** (exclusive; D38b): allocated fresh by the client, given up to
`RoundTrip`, received by the handler of the request. -/
def reqTicket (γk : GName) : IProp GF := dghostVar γk (DFrac.own 1) ()

/-- A ticket is exclusive. -/
theorem reqTicket_excl (γk : GName) : reqTicket (GF := GF) γk ∗ reqTicket γk ⊢ False := by
  unfold reqTicket
  iintro ⟨H1, H2⟩
  ihave %Hbad := dghostVar_valid_2 γk () _ () _ $$ H1 H2
  exfalso
  have h := DFrac.valid_own_op Hbad.1
  exact absurd h (by decide)

/-- A fresh ticket. -/
theorem reqTicket_alloc : ⊢ |==> ∃ γk, reqTicket (GF := GF) γk := by
  unfold reqTicket
  iapply dghostVar_alloc

/-! ### Registration (stage 4e; see the file header; #84 S3, 2026-12-04: the net extension's address registry) -/

end defs

section global
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **What net/http's client writes on a connection to an address whose HTTP protocol is `P`** (opaque, trusted
text with no law; #84 S3, 2026-12-04: until then the constant `httpNetCliP`, in `AddrNet.lean`). Intended reading:
HTTP/1.1 requests `R`, each sent by `RoundTrip` with a ticket `γk` and `□ P.req R γk`, a streamed body keeping
`P.sreq`. Opaque so that no program but net/http's client (`RoundTrip`, an axiom of the HTTP boundary) writes on such
a connection anything but the empty write: a raw dialer cannot send a request to an HTTP address. A function of `P`,
so that the address's net protocols, set once (`addr_set_proto`), record its HTTP protocol.

**Soundness obligations** (the axiom review of #84 S3, 2026-12-04: agreement is sound with no injectivity law).
The intended reading of `httpCliP P` and `httpSrvP P` carries `P`'s request and response knowledge, so a client
gets `P`'s guarantees only from an address set with that same `P`. No law may equate `httpCliP P` with
`httpCliP P'` (or `httpSrvP P` with `httpSrvP P'`) for different `P`, `P'`; and no second producer of an address's
pending-set resource (the net extension's `netPend a ∅`, inside `addrUnset a`) may be added, since setting an
address's protocols once is what makes its HTTP protocol unique. -/
opaque httpCliP (P : Proto GF) : Net.Proto GF := fun _ _ => iprop(True)

/-- **What net/http's server writes back on a connection to an address whose HTTP protocol is `P`** (opaque, as
`httpCliP`; until 2026-12-04 the constant `httpNetSrvP`): responses whose status, headers and bytes meet
`P.resp`/`P.rhdr`, or the server's own (`srvStatuses`). A raw acceptor at such an address cannot answer a client, so
the answers a client of the address reads are its HTTP server's (`Serve_ok`). The soundness obligations of
`httpCliP` hold of it too: its intended reading carries `P`'s response knowledge, no law may equate it for
different `P`, and no second producer of an address's pending-set resource may be added. -/
opaque httpSrvP (P : Proto GF) : Net.Proto GF := fun _ _ => iprop(True)

/-- **The address `a`'s HTTP protocol is `P`** (persistent, global: the same predicate on every machine of a run;
#84 S3, 2026-12-04, `notes/net-http-multimachine-axioms.md` §1.1): `P` admits the server's own answers
(`Proto.srvOk`) and the names-only clients' requests (`Proto.namesOnlyOk`), and `a`'s net protocols (the net
extension's `addrProto`, at some registry of the net library) are net/http's for `P`: `httpCliP P` for its dialers,
`httpSrvP P` for its acceptors. Set once per address (`http_set_proto`, over `addr_set_proto`, which spends `a`'s
pending set `addrUnset a`), so no other protocols are ever `a`'s. Until then the opaque `httpProtoAtRaw`, set by the
axiom `reserve` from the exclusive right `httpProtoFree a` that only the single-process start gave. -/
def httpProtoAtG (a : GoString) (P : Proto GF) : IProp GF :=
  iprop(⌜P.srvOk ∧ P.namesOnlyOk⌝ ∗ ∃ (_ : HasExt Net.netExt) (π : Net.NetProtoGS),
    Net.addrProto (Gg := Gg) (π := π) a (httpCliP P) (httpSrvP P))

instance httpProtoAtG_persistent (a : GoString) (P : Proto GF) :
    Persistent (httpProtoAtG (Gg := Gg) a P) := by
  unfold httpProtoAtG; infer_instance

/-- **Setting an address's HTTP protocol** (a theorem over the net extension, `addr_set_proto`; it replaces the axiom
`reserve`, #84 S3, 2026-12-04): an unset address (`addrUnset a`, spent) gets the HTTP protocol `P`, of a protocol
that admits the server's own answers and the names-only clients' requests. -/
theorem http_set_proto [hX : HasExt Net.netExt] [π : Net.NetProtoGS] (E : CoPset) (a : GoString) (P : Proto GF)
    (hP : P.srvOk) (hN : P.namesOnlyOk) :
    ⊢ Net.regCtx (Gg := Gg) -∗ Net.addrUnset (Gg := Gg) a ={E}=∗ httpProtoAtG (Gg := Gg) a P := by
  iintro #Hreg Hu
  imod Net.addr_set_proto (Gg := Gg) E a (httpCliP P) (httpSrvP P) $$ Hreg Hu with #Hp
  imodintro
  iunfold httpProtoAtG
  isplitr
  · ipureintro; exact ⟨hP, hN⟩
  iexists hX, π
  iexact Hp

end global

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`a` is dialed directly** (persistent, process-local; #84 S3, 2026-12-04): a numeric loopback literal
(`netAddrLit`), which Go never proxies, or no proxy variable set in this process (`noProxyEnv`). `HTTP_PROXY` is read
from the process's environment, so it cannot be in the global `httpProtoAtG`: until then implicit, every
`httpProtoAt` coming from program start's loopback addresses. -/
def proxyOk (a : GoString) : IProp GF := iprop(⌜netAddrLit a = true⌝ ∨ noProxyEnv (hG := hG))

instance proxyOk_persistent (a : GoString) : Persistent (proxyOk (hG := hG) a) := by
  unfold proxyOk; infer_instance

/-- Every address of a list of loopback literals is dialed directly. -/
theorem proxyOks_of_lit (As : List GoString) (h : ∀ a ∈ As, netAddrLit a = true) :
    ⊢ [∗list] a ∈ As, proxyOk (hG := hG) a := by
  induction As with
  | nil => iapply BigSepL.bigSepL_nil.2; iempintro
  | cons a As ih =>
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · iunfold proxyOk; ileft; ipureintro; exact h a (List.mem_cons_self ..)
    · iapply ih (fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- **The address `a` is served with the protocol `P`, and dialed directly** (persistent; the client side, what
`RoundTrip` needs of a request's host): `a`'s HTTP protocol is `P` (`httpProtoAtG`, global) and this process sends
to `a` with no proxy (`proxyOk`). (#84 S3, 2026-12-04: until then `□ httpProtoAtRaw a P`, an opaque fact.) -/
def httpProtoAt (a : GoString) (P : Proto GF) : IProp GF :=
  iprop(httpProtoAtG (Gg := hG.goose_globalGS) a P ∗ proxyOk (hG := hG) a)

instance httpProtoAt_persistent (a : GoString) (P : Proto GF) :
    Persistent (httpProtoAt (GF := GF) a P) := by
  unfold httpProtoAt; infer_instance

/-- **The listener `l` is open at `a`, and `a`'s HTTP protocol is `P`** (exclusive; what `Serve` takes). (#84 S3,
2026-12-04, the note's §1.5: a definition, with no claim on `a`'s requests: until then opaque, from the axiom
`register`, of the listener `netListenerAt l a` with its `addrClaim a` and the exclusive `httpProtoOwn a P`.) Every
listener at `a`, of any program, serves `a`'s one protocol, set once; `netListenerOpen`'s `lisAt` ties the Go value to
the extension's listener at `a` (the `httpregfwd` fix). -/
def httpListenerAt (l : GoInterface) (a : GoString) (P : Proto GF) : IProp GF :=
  iprop(netListenerOpen (hG := hG) l a ∗ httpProtoAtG (Gg := hG.goose_globalGS) a P)

/-- **A listener at `a`, served with `a`'s protocol** (a theorem: `httpListenerAt` unfolded; it replaces the axiom
`register`, #84 S3, 2026-12-04): the claim on `a`'s requests is dropped. -/
theorem httpListenerAt_of_listener (l : GoInterface) (a : GoString) (P : Proto GF) :
    ⊢ netListenerAt (hG := hG) l a -∗ httpProtoAtG (Gg := hG.goose_globalGS) a P ==∗ httpListenerAt l a P := by
  iintro Hl #Hp
  iunfold netListenerAt at Hl
  icases Hl with ⟨-, Hl⟩
  imodintro
  iunfold httpListenerAt
  iframe Hl Hp

/-- **The right to serve the listener `l` at `a`, whose HTTP protocol is `P`** (exclusive; what `Serve` takes since #102
item 6, 2026-12-24): `httpListenerAt` with the listener's state shared (`netListenerServe`), so that another thread may
close it, and only close it. -/
def httpListenerServe (l : GoInterface) (a : GoString) (P : Proto GF) : IProp GF :=
  iprop(netListenerServe (hG := hG) l a ∗ httpProtoAtG (Gg := hG.goose_globalGS) a P)

/-- The concurrency bound (D21 M2's `netProcSlots`, the user's (A)): at most `2 ^ 29` handlers at
once. -/
def httpProcSlots : Nat := 2 ^ 29

/-- **The URL string naming `host` and `path`**: what `url.URL{Scheme: "http", Host: host, Path: path}.String()` returns
(`URLString_spec`, a theorem of the translated body). For a host of the grammar `urlHostOk` and a path starting with `/` it is
`http://`, the host and the escaped path (`urlOf_plain`, `InterpURL.lean`); tests against net/url and etcd's calls:
`examples/premisefix/httphost`. -/
def urlOf (host path : GoString) : GoString := _root_.Perennial.net.url.urlStrOf host path

/-- A byte of a host `url.Parse` keeps (`urlHostOk`): a letter, a digit, `.` or `-`. -/
def urlHostByte (c : w8) : Prop :=
  (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122) ∨
    c.toNat = 46 ∨ c.toNat = 45

instance (c : w8) : Decidable (urlHostByte c) := by unfold urlHostByte; infer_instance

/-- **A host `url.Parse` keeps** (pure, decidable; 2026-10-23, stage 4e, opaque until hNS H7 N5, 2026-12-08, the
ledger's entry "hNS H7 N5", coordinator-E #84 7506347044 C and 7507725931 C): `host:port`, a non-empty host of
`urlHostByte`s, one `:`, a non-empty port of digits (the one grammar: `types.plainHostPort` is this). For such a
host and a path `p` starting with `/`, `NewRequest` of `urlOf host p` and of `"http://" ++ host ++ p` returns no
error, with `Host = host` and `Path = p` (`examples/premisefix/httphost`, measured, Go 1.27.3), which
`NewRequest_spec` and `ClientGet_spec` take. Not claimed: IPv6 literals, a host with no port, an empty host or port,
any other byte (`"a b"`, `"a:b:c"`, `"a/b"`, `"u@a:1"` fail or parse to another host). The grammar says nothing
about which listener a host reaches: two of its hosts can reach one (`127.0.0.1:0PORT` and `LocalHost:PORT` both
reach `127.0.0.1:PORT`, measured, #84 7507725931 C); what keeps an alias from answering for another address's
protocol is `httpProtoAt`, not this grammar (`ClientGet_spec`). -/
def urlHostOk (host : GoString) : Prop :=
  let i := host.idxOf (58 : w8)
  0 < i ∧ i + 1 < host.length ∧ (∀ c ∈ host.take i, urlHostByte c) ∧
    (∀ c ∈ host.drop (i + 1), 48 ≤ c.toNat ∧ c.toNat ≤ 57)

instance (host : GoString) : Decidable (urlHostOk host) := by unfold urlHostOk; infer_instance

/-- `io.EOF`'s value (`io`'s package variable). -/
def ioEOF (e : GoInterface) : IProp GF := globalAddr _root_.Perennial.io.EOF ↦□ e

instance ioEOF_persistent (e : GoInterface) : Persistent (ioEOF (GF := GF) e) := by
  unfold ioEOF; infer_instance

/-! ### The client's side -/

/-! ### Headers -/

/-- A header key's byte (`textproto.validHeaderFieldByte`): a token byte, RFC 7230's `tchar`. -/
def hdrTokenByte (c : w8) : Bool :=
  decide ((48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨
    (97 ≤ c.toNat ∧ c.toNat ≤ 122) ∨
    c.toNat ∈ [33, 35, 36, 37, 38, 39, 42, 43, 45, 46, 94, 95, 96, 124, 126])

/-- `canonicalMIMEHeaderKey`'s loop: the first letter and each letter after `-` upper case, the
other letters lower case. -/
def canonLoop : Bool → List w8 → List w8
  | _, [] => []
  | upper, c :: cs =>
    let c' := if upper = true ∧ 97 ≤ c.toNat ∧ c.toNat ≤ 122 then c - W8 32
      else if upper = false ∧ 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c + W8 32 else c
    c' :: canonLoop (c' == W8 45) cs

/-- **A header key canonicalized**: `textproto.CanonicalMIMEHeaderKey`, which `Header.Set` and
`Header.Get` apply to their key; a key with a byte that is not a token byte is left as it is.
(2026-10-23, rafthttp stage 5e: a definition, until then opaque, so that distinct keys are known
distinct.) -/
def canonKey (k : GoString) : GoString := if k.all hdrTokenByte then canonLoop true k else k

example : canonKey go!"X-Etcd-Cluster-ID" = go!"X-Etcd-Cluster-Id" := by decide
example : canonKey go!"x-server-version" = go!"X-Server-Version" := by decide

/-- `Header.Set(k, v)`'s effect on the list of (canonical key, value) pairs: `k`'s values
replaced by `v`. -/
def hdrSet (hs : List (GoString × GoString)) (k v : GoString) : List (GoString × GoString) :=
  hs.filter (fun kv => kv.1 ≠ canonKey k) ++ [(canonKey k, v)]

/-- **Headers whose keys are all canonical** (#85, 2026-12-04, `notes/axiom-review/http-hdr-canonical.md`):
what `Header.Set` and `Header.Add` store. A header map is a plain Go map, so a program may also store a
key as it likes (`h["content-encoding"] = ...`); Go's server and client write such a key as stored and
canonicalize it on reading, while their own lookups (and `hdrGet`, `respNoKeys`, `reqTpKeys`) are by
the canonical key: a raw `"content-encoding"` or `"transfer-encoding"` changes the body the peer reads,
and a raw `"x-foo"` is seen at `X-Foo` where `hdrGet` sees nothing (`examples/premisefix/httphdrcanon`). -/
def hdrsCanon (hs : List (GoString × GoString)) : Prop := ∀ p ∈ hs, canonKey p.1 = p.1

theorem hdrsCanon_nil : hdrsCanon [] := by
  intro p hp; cases hp

/-- `Set` of a key whose canonical form is canonical (`decide` for a literal key) keeps `hdrsCanon`. -/
theorem hdrsCanon_hdrSet (hs : List (GoString × GoString)) (k v : GoString) (h : hdrsCanon hs)
    (hk : canonKey (canonKey k) = canonKey k) : hdrsCanon (hdrSet hs k v) := by
  intro p hp
  unfold hdrSet at hp
  rcases List.mem_append.1 hp with hp | hp
  · exact h p (List.mem_filter.1 hp).1
  · rw [List.mem_singleton.1 hp]
    exact hk

/-- `Header.Get(k)`: the first value of `k` (canonical), or `""`. -/
def hdrGet (hs : List (GoString × GoString)) (k : GoString) : GoString :=
  ((hs.find? (fun kv => kv.1 = canonKey k)).map Prod.snd).getD ""

theorem hdrGet_nil (k : GoString) : hdrGet [] k = "" := rfl

/-- `Get` of a key after `Set` of another (canonically distinct) key. -/
theorem hdrGet_hdrSet_ne (hs : List (GoString × GoString)) (k k' v : GoString)
    (h : canonKey k ≠ canonKey k') : hdrGet (hdrSet hs k v) k' = hdrGet hs k' := by
  unfold hdrGet hdrSet
  rw [List.find?_append]
  have h1 : (List.find? (fun kv => decide (kv.1 = canonKey k')) [(canonKey k, v)]) = none := by
    simp [h]
  have h2 : List.find? (fun kv => decide (kv.1 = canonKey k'))
      (List.filter (fun kv => decide (kv.1 ≠ canonKey k)) hs) =
      List.find? (fun kv => decide (kv.1 = canonKey k')) hs := by
    induction hs with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : x.1 = canonKey k
      · have : ¬ x.1 = canonKey k' := by rw [hx]; exact h
        rw [List.filter_cons_of_neg (by simp [hx]), List.find?_cons_of_neg (by simp [this]), ih]
      · rw [List.filter_cons_of_pos (by simp [hx])]
        by_cases hx' : x.1 = canonKey k'
        · rw [List.find?_cons_of_pos (by simp [hx']), List.find?_cons_of_pos (by simp [hx'])]
        · rw [List.find?_cons_of_neg (by simp [hx']), List.find?_cons_of_neg (by simp [hx']), ih]
  rw [h2, h1]
  cases List.find? (fun kv => decide (kv.1 = canonKey k')) hs <;> rfl

/-- `Get` of a key after its `Set`. -/
theorem hdrGet_hdrSet_eq (hs : List (GoString × GoString)) (k v : GoString) :
    hdrGet (hdrSet hs k v) k = v := by
  unfold hdrGet hdrSet
  rw [List.find?_append]
  have : List.find? (fun kv => decide (kv.1 = canonKey k))
      (List.filter (fun kv => decide (kv.1 ≠ canonKey k)) hs) = none := by
    rw [List.find?_eq_none]; intro x hx; simp [List.mem_filter] at hx; simp [hx.2]
  rw [this]; simp

/-! ### Replayable requests (http-boundary-fix, 2026-11-14) -/

/-- **Headers without an idempotency key**: no `Idempotency-Key` nor `X-Idempotency-Key` present,
whatever its value (`Request.isReplayable` tests presence, `Header.has`, of these canonical keys). -/
def noIdemKey (hs : List (GoString × GoString)) : Prop :=
  ∀ p ∈ hs, p.1 ≠ canonKey go!"Idempotency-Key" ∧ p.1 ≠ canonKey go!"X-Idempotency-Key"

theorem noIdemKey_nil : noIdemKey [] := by
  intro p hp; cases hp

/-- `Set` of a key that is not an idempotency key keeps `noIdemKey`. -/
theorem noIdemKey_hdrSet (hs : List (GoString × GoString)) (k v : GoString) (h : noIdemKey hs)
    (h1 : canonKey k ≠ canonKey go!"Idempotency-Key")
    (h2 : canonKey k ≠ canonKey go!"X-Idempotency-Key") : noIdemKey (hdrSet hs k v) := by
  intro p hp
  unfold hdrSet at hp
  rcases List.mem_append.1 hp with hp | hp
  · exact h p (List.mem_filter.1 hp).1
  · rw [List.mem_singleton.1 hp]; exact ⟨h1, h2⟩

/-- **A request Go's client never replays** (`Request.isReplayable` false, go1.27.3
`net/http/request.go:1561`): a method other than `GET` (also the empty method's default), `HEAD`,
`OPTIONS`, `TRACE`, and no idempotency key (`noIdemKey`). Go's `Transport` retries a request on a
reused connection only if it is replayable or nothing of it was written
(`persistConn.shouldRetryRequest`, `transport.go:844`; HTTP/2's `shouldRetryRequest` only after a
refused stream, a `GOAWAY` past it or an unusable connection, which the server did not process);
the replay of a replayable one runs the server's handler a second time
(`examples/premisefix/httpreplay`). Of the request's method and headers only: a body without
`GetBody` makes Go's test false, which only makes more requests replayable here. -/
def onceOnly (R : HReq) : Prop :=
  R.meth ≠ [] ∧ R.meth ∉ [go!"GET", go!"HEAD", go!"OPTIONS", go!"TRACE"] ∧ noIdemKey R.hdr

/-- A `POST` without an idempotency key is never replayed. -/
theorem onceOnly_post (R : HReq) (hm : R.meth = go!"POST") (hk : noIdemKey R.hdr) :
    onceOnly R := by
  refine ⟨?_, ?_, hk⟩ <;> rw [hm] <;> decide

/-- **What a handler run receives of a request's ticket** (http-boundary-fix, 2026-11-14): the
ticket if the request is never replayed (`onceOnly`), nothing otherwise. Until then every handler
run received `reqTicket γk`, which the replay of a `GET` (one `RoundTrip`, two handler runs, the
same ticket name) made two copies of an exclusive resource. -/
def reqTicketOnce (R : HReq) (γk : GName) : IProp GF := iprop(⌜onceOnly R⌝ -∗ reqTicket γk)

/-- A handler of a request never replayed has its ticket. -/
theorem reqTicketOnce_use (R : HReq) (γk : GName) (h : onceOnly R) :
    reqTicketOnce (GF := GF) R γk ⊢ reqTicket γk := by
  unfold reqTicketOnce
  iintro Ht
  iapply Ht
  ipureintro; exact h

/-- The values of the key `k` in `hs`, in order: what the header map holds at `k`. -/
def hdrVals (hs : List (GoString × GoString)) (k : GoString) : List GoString :=
  (hs.filter (fun kv => kv.1 = k)).map Prod.snd

/-- **A header map at `hm` holding `hs`, with the fraction `dq` of the map** (prove-http3,
2026-11-21: a definition, until then the opaque `hdrOwn` and `hdrAtRaw`): an `http.Header`
(`map[string][]string`) at a map `M` whose value at each key `k` is a read-only slice of
`hdrVals hs k`, and which has no entry at a key with no value in `hs`. -/
def hdrMap (hm : Loc) (dq : DFrac) (hs : List (GoString × GoString)) : IProp GF :=
  iprop(∃ M : GMap GoString GoSlice, hm ↦${dq} M ∗
    □ (∀ (k : GoString) (sl : GoSlice), ⌜M !! k = some sl⌝ -∗ sl ↦*□ hdrVals hs k) ∗
    ⌜∀ k, M !! k = none → hdrVals hs k = []⌝)

/-- **A header map `hm` holding `hs`** (exclusive; a request's headers being built, or a response
writer's): the whole map (`hdrMap`). -/
def hdrOwn (hm : Loc) (hs : List (GoString × GoString)) : IProp GF :=
  hdrMap hm (DFrac.own 1) hs

/-- The header map `hm` of a received request, holding `hs`: the map, read-only (`hdrMap`). -/
def hdrAtRaw (hm : Loc) (hs : List (GoString × GoString)) : IProp GF :=
  hdrMap hm DFrac.discard hs

instance hdrAtRaw_persistent (hm : Loc) (hs : List (GoString × GoString)) :
    Persistent (hdrAtRaw (GF := GF) hm hs) := by
  unfold hdrAtRaw hdrMap; infer_instance

/-- **A received request's header map `hm`, holding `hs`** (persistent): `Get` reads it. -/
def hdrAt (hm : Loc) (hs : List (GoString × GoString)) : IProp GF := iprop(□ hdrAtRaw hm hs)

instance hdrAt_persistent (hm : Loc) (hs : List (GoString × GoString)) :
    Persistent (hdrAt (GF := GF) hm hs) := by
  unfold hdrAt; infer_instance


/-- **The response headers Go's server sets itself** (canonical keys): `Date`, the body's
`Content-Type`, `Content-Length`, `Transfer-Encoding`, `Connection`, and `http.Error`'s
`X-Content-Type-Options`. (2026-10-23, rafthttp stage 5e.) -/
def srvKeys : List GoString :=
  [go!"Date", go!"Content-Type", go!"Content-Length", go!"Transfer-Encoding", go!"Connection",
    go!"X-Content-Type-Options"]

/-- **What the client sees of a response's committed headers `hs`**: `hc` agrees with them but
for the keys Go's server sets itself (`srvKeys`). -/
def srvView (hs hc : List (GoString × GoString)) : Prop :=
  ∀ k, canonKey k ∉ srvKeys → hdrGet hc k = hdrGet hs k

/-! ### Header fields Go carries unchanged (http-boundary-fix, independent review, 2026-11-14) -/

/-- A header value's byte Go's server and client carry unchanged: printable ASCII, `0x20`-`0x7e`
(no CR or LF, which Go's server turns into spaces, `headerNewlineToSpace`; no other control byte,
which Go's client rejects, `textproto.validHeaderValueByte`; no tab). -/
def hdrValByte (c : w8) : Bool := decide (32 ≤ c.toNat ∧ c.toNat ≤ 126)

/-- **A header value Go carries unchanged**: of `hdrValByte`s, neither starting nor ending with a
space (Go's reader trims both ends, `textproto`'s `trim`, `reader.go:108`, and `TrimLeft`). -/
def hdrValOk (v : GoString) : Prop :=
  (∀ c ∈ v, hdrValByte c = true) ∧ v.head? ≠ some (W8 32) ∧ v.getLast? ≠ some (W8 32)

instance hdrValOk_dec (v : GoString) : Decidable (hdrValOk v) := by
  unfold hdrValOk; infer_instance

/-- **The response header keys a handler may not set** (canonical): `Content-Encoding` (below),
`Trailer` (Go's client moves it to the response's trailers, `fixTrailer`), the connection
headers Go's HTTP/2 server drops (`Keep-Alive`, `Proxy-Connection`, `Upgrade`), and (second
review, 2026-11-14) `Pragma`: of `Pragma: no-cache`, Go's client adds `Cache-Control: no-cache`
on reading the response (`fixPragmaCacheControl`, `response.go:201,218`;
`examples/premisefix/httppragma`); and (http-respread-eof, 2026-12-05) the framing keys `Content-Length`
and `Transfer-Encoding`: a declared `Content-Length` makes a later `Write` fail at `n = 0` after committing
`200` (`ErrContentLength`), and `Transfer-Encoding: identity` makes the body close-delimited, so a panic
after a partial flush ends it with `io.EOF` at a state no `Write` asked `resp` of (`respRead_spec`'s EOF
clause; `examples/axiomcx/respreadeof`, `notes/axiom-review/http-respread-eof.md`). -/
def respNoKeys : List GoString :=
  [go!"Content-Encoding", go!"Trailer", go!"Keep-Alive", go!"Proxy-Connection", go!"Upgrade",
    go!"Pragma", go!"Content-Length", go!"Transfer-Encoding"]

/-- **Response headers a handler may commit** (http-boundary-fix, independent review, 2026-11-14):
each key non-empty, of token bytes (Go's server drops a header of another key,
`examples/premisefix/httphdr`), its value `hdrValOk`, and no `Content-Encoding` (Go's client
transparently decompresses a `gzip` body it asked for, `transport.go`'s `DisableCompression`
false, so the reads would not be a prefix of what the handler wrote, `examples/premisefix/httpgzip`)
nor the other keys of `respNoKeys`. Then the client sees the handler's value at every key but Go's
own (`srvView`). (#85, 2026-12-04) And each key canonical (`hdrsCanon`): until then the keys were
tested as stored, so a raw `"content-encoding"` passed and the client read the decompressed body, a raw
`"transfer-encoding"` the dechunked one, and a raw `"x-foo"` falsified `srvView`
(`notes/axiom-review/http-readall-prefix.md`, `http-hdr-canonical.md`). -/
def respHdrsOk (hs : List (GoString × GoString)) : Prop :=
  ∀ p ∈ hs, p.1 ≠ [] ∧ p.1.all hdrTokenByte = true ∧ hdrValOk p.2 ∧ p.1 ∉ respNoKeys ∧
    canonKey p.1 = p.1

theorem respHdrsOk_nil : respHdrsOk [] := by
  intro p hp; cases hp

/-- `Set` of a key whose canonical form is of token bytes, not in `respNoKeys` and canonical to a
`hdrValOk` value keeps `respHdrsOk` (`decide` proves `hk` for a literal key). -/
theorem respHdrsOk_hdrSet (hs : List (GoString × GoString)) (k v : GoString) (h : respHdrsOk hs)
    (hk : canonKey k ∉ respNoKeys ∧ (canonKey k).all hdrTokenByte = true ∧ canonKey k ≠ [] ∧
      canonKey (canonKey k) = canonKey k)
    (hv : hdrValOk v) : respHdrsOk (hdrSet hs k v) := by
  intro p hp
  unfold hdrSet at hp
  rcases List.mem_append.1 hp with hp | hp
  · exact h p (List.mem_filter.1 hp).1
  · rw [List.mem_singleton.1 hp]
    exact ⟨hk.2.2.1, hk.2.1, hv, hk.1, hk.2.2.2⟩

/-- A value of hexadecimal digits Go carries unchanged. -/
theorem hdrValOk_of_bytes (v : GoString)
    (h : ∀ c ∈ v, (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122) ∨
      (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ c.toNat ∈ [45, 46, 44, 47, 58, 95]) : hdrValOk v := by
  refine ⟨fun c hc => ?_, ?_, ?_⟩
  · have := h c hc; unfold hdrValByte; simp only [decide_eq_true_eq]; rcases this with h | h | h | h
    · omega
    · omega
    · omega
    · simp at h; omega
  · intro hh
    have hm := List.mem_of_mem_head? hh
    have := h _ hm; simp at this
  · intro hl
    have hm := List.mem_of_getLast? hl
    have := h _ hm; simp at this

/-- **The request headers Go's client sets or replaces itself** (canonical keys): `Host`,
`User-Agent` (a default if unset), `Accept-Encoding` (`gzip` if unset), `Content-Length`,
`Transfer-Encoding`, `Trailer` (written from the request's fields, not its header map,
`reqWriteExcludeHeader`), `Connection`, and the connection headers HTTP/2 drops or rewrites
(`Keep-Alive`, `Proxy-Connection`, `Upgrade`, `Te`); (second review, 2026-11-14) and
`Cache-Control`, which Go's server adds to a request with `Pragma: no-cache`
(`fixPragmaCacheControl`, `request.go:1177`; `examples/premisefix/httppragma`). Their values on the server are not the client's map's
(`examples/premisefix/httpreqhdr`). -/
def reqTpKeys : List GoString :=
  [go!"Host", go!"User-Agent", go!"Accept-Encoding", go!"Content-Length", go!"Transfer-Encoding",
    go!"Trailer", go!"Connection", go!"Keep-Alive", go!"Proxy-Connection", go!"Upgrade", go!"Te",
    go!"Cache-Control"]

/-- A space or a tab. -/
def owsByte (c : w8) : Bool := decide (c = W8 32 ∨ c = W8 9)

/-- A header value with its leading and trailing spaces and tabs removed (`textproto`'s reading). -/
def owsTrim (v : GoString) : GoString :=
  ((v.dropWhile owsByte).reverse.dropWhile owsByte).reverse

/-- **What the server's handler sees of the headers `hc` a client sent**: at every key but
`reqTpKeys`, the client's value trimmed (Go's client refuses to send a key of other than token
bytes or a value with CR, LF or another control byte but tab: `RoundTrip` fails). -/
def reqHdrView (hc hs : List (GoString × GoString)) : Prop :=
  ∀ k, canonKey k ∉ reqTpKeys → hdrGet hs k = owsTrim (hdrGet hc k)

/-- `Get` of a key no pair of the headers has (every key among `ks`, `k`'s canonical key not): `""`. -/
theorem hdrGet_of_keys (hs : List (GoString × GoString)) (k : GoString) (ks : List GoString)
    (hks : ∀ kv ∈ hs, kv.1 ∈ ks) (hk : canonKey k ∉ ks) : hdrGet hs k = "" := by
  unfold hdrGet
  rw [List.find?_eq_none.2]
  · rfl
  · intro kv hkv h
    simp only [decide_eq_true_eq] at h
    exact hk (h ▸ hks kv hkv)

/-- Trimming a value that neither starts nor ends with a space or a tab leaves it. -/
theorem owsTrim_ends (v : GoString) (hh : ∀ c, v.head? = some c → owsByte c = false)
    (hl : ∀ c, v.getLast? = some c → owsByte c = false) : owsTrim v = v := by
  unfold owsTrim
  have h1 : v.dropWhile owsByte = v := by
    cases v with
    | nil => rfl
    | cons c cs => simp only [List.dropWhile, hh c rfl]
  rw [h1]
  cases hr : v.reverse with
  | nil => simpa using hr
  | cons c cs =>
    have hw := hl c (by rw [List.getLast?_eq_head?_reverse, hr]; rfl)
    simp only [List.dropWhile, hw]
    rw [← hr, List.reverse_reverse]

/-- Trimming a value Go carries unchanged leaves it. -/
theorem owsTrim_ok (v : GoString) (h : hdrValOk v) : owsTrim v = v := by
  obtain ⟨hb, hh, hl⟩ := h
  have hnot : ∀ c ∈ v, c ≠ W8 32 → owsByte c = false := by
    intro c hc h32
    unfold owsByte
    apply decide_eq_false
    rintro (e | e)
    · exact h32 e
    · have := hb c hc; subst e; revert this; decide
  unfold owsTrim
  have h1 : v.dropWhile owsByte = v := by
    cases v with
    | nil => rfl
    | cons c cs =>
      have hw := hnot c (by simp) (fun e => hh (by simp [e]))
      simp only [List.dropWhile, hw]
  rw [h1]
  cases hr : v.reverse with
  | nil => simpa using hr
  | cons c cs =>
    have hcv : c ∈ v := by rw [← List.mem_reverse, hr]; simp
    have hw := hnot c hcv (fun e => hl (by rw [List.getLast?_eq_head?_reverse, hr]; simp [e]))
    simp only [List.dropWhile, hw]
    rw [← hr, List.reverse_reverse]

/-- (etcd-grove#94 batch S http2, 2026-12-16) **The Go type of a server's response writer**: a `*http.response`. Go's
server (`http.Serve(l, h)`, `(&Server{Handler: h}).Serve(l)`, go1.27.3 `net/http/server.go:3036-3039`) over a
`*net.TCPListener` (`httpListenerAt`) serves HTTP/1 only: its connections have no `ConnectionState`, so no TLS nor HTTP/2
(`conn.serve`, `server.go:1981-2042`), and a nil `Protocols` has no unencrypted HTTP/2 (`:2063`, `protocols`
`:3658-3690`); its writer is `w = &response{...}` (`readRequest`, `:1105`), handed to the handler as is (`:2157`,
`serverHandler.ServeHTTP` `:3427-3436`, `ServeMux.ServeHTTP` `:2909-2923`). -/
def srvWriterTy (wr : GoInterface) : Prop :=
  ∃ wi : GoInterfaceOk, wr = GoInterface.ok wi ∧
    wi.ty = go.GoType.PointerType _root_.Perennial.net.http.response.ty

/-- (etcd-grove#94 batch S http2, 2026-12-16) **The Go types of a server's request body**: a `*http.body` or `noBody`
(`readTransfer`, go1.27.3 `net/http/transfer.go:571-589`; `readRequest` panics on any other, `server.go:1093-1101`), or,
for an `Expect: 100-continue` request, an `*expectContinueReader` wrapping the body (`server.go:2125-2131`); over HTTP/1
only (`srvWriterTy`). -/
def srvBodyTyOk (t : go.GoType) : Prop :=
  t = go.GoType.PointerType _root_.Perennial.net.http.body.ty ∨ t = _root_.Perennial.net.http.noBody.ty ∨
    t = go.GoType.PointerType _root_.Perennial.net.http.expectContinueReader.ty

/-- A server's request body is of a type of `srvBodyTyOk`. -/
def srvBodyTy (rd : GoInterface) : Prop :=
  ∃ ri : GoInterfaceOk, rd = GoInterface.ok ri ∧ srvBodyTyOk ri.ty

theorem srvWriterTy_ok {wr : GoInterface} {wi : GoInterfaceOk} (h : srvWriterTy wr) (hw : wr = GoInterface.ok wi) :
    wi.ty = go.GoType.PointerType _root_.Perennial.net.http.response.ty := by
  obtain ⟨wi', h1, h2⟩ := h
  rw [hw] at h1
  cases h1
  exact h2

theorem srvBodyTy_ok {rd : GoInterface} {ri : GoInterfaceOk} (h : srvBodyTy rd) (hr : rd = GoInterface.ok ri) :
    srvBodyTyOk ri.ty := by
  obtain ⟨ri', h1, h2⟩ := h
  rw [hr] at h1
  cases h1
  exact h2

/-- `respHdrs`'s fact, raw (opaque). -/
opaque respHdrsOpq [HeapGS HasLC.hasLC GF] [go.Semantics] (wr : GoInterface) (hs : List (GoString × GoString)) : IProp GF

/-- **A response writer's header map, holding `hs`, not yet committed** (exclusive;
2026-10-23, rafthttp stage 5e): what `w.Header()` lends, and what the first `WriteHeader` or
`Write` commits. (etcd-grove#94 batch S http2, 2026-12-16) Of a server's writer, a `*response` (`srvWriterTy`): until
then opaque, now the opaque fact and the type. -/
def respHdrs (wr : GoInterface) (hs : List (GoString × GoString)) : IProp GF :=
  iprop(respHdrsOpq wr hs ∗ ⌜srvWriterTy wr⌝)

theorem respHdrs_ty (wr : GoInterface) (hs : List (GoString × GoString)) :
    respHdrs (GF := GF) wr hs ⊢ ⌜srvWriterTy wr⌝ := by
  unfold respHdrs
  iintro ⟨-, %h⟩
  ipureintro; exact h

/-! ### The client's side (continued) -/

/-- **What a client request's own fields say it sends** (opaque; used under `□`): a request whose `Method` field is `m`,
whose `Host` field is `h`, whose `URL` field points to a URL holding `u`, and whose `Body`, `GetBody` and `ContentLength`
fields are `b`, `g` and `n` sends the method `m`, for `path` at `host`, with the body bytes `body` (`[]` for a streamed body,
`Body.bytes`). `NewRequest` gives it of the fields it sets, all of them together: everything the request sends but its
headers. So no request a program builds itself has it for a method `NewRequest` was not given (Go sends the method `""` as
`GET`, go1.27.3 `net/http/request.go:683`), nor for parts of two requests. It is an `IProp`, not a pure fact, because `b` and `g` are
pointers: which bytes they lead to depends on the heap, so the same values can come with other bytes in another execution. -/
opaque reqSaysRaw [GooseSemantics] [HeapGS HasLC.hasLC GF] [go.Semantics] (m h : GoString)
    (u : _root_.Perennial.net.url.URL) (b : GoInterface) (g : GoFunc) (n : w64) (host path : GoString) (body : List w8) : IProp GF

/-- **A client request's shape**: `Method` is `meth`, the protocol is HTTP/1.1, and every field is zero but those and the
ones named here as `v`'s own, which `NewRequest` sets (go1.27.3 `net/http/request.go:917-960`) and, for `ctx` and `Cancel`,
`WithContext` and etcd's `HashByRev` too. -/
def reqShape (v : _root_.Perennial.net.http.Request) (meth : GoString) : Prop :=
  v = { (zeroValDef : _root_.Perennial.net.http.Request) with
    Method' := meth, Proto' := go!"HTTP/1.1", ProtoMajor' := W64 1, ProtoMinor' := W64 1,
    URL' := v.URL', Header' := v.Header', Body' := v.Body', Host' := v.Host', ctx' := v.ctx',
    GetBody' := v.GetBody', ContentLength' := v.ContentLength', Cancel' := v.Cancel' }

/-- The descriptor shared with the context's Done method. Only that
method's channel or the copied Cancel field can close the request. -/
def cancelFromDone (ctx : GoInterfaceOk) (ch : GoChan) : IProp GF :=
  iprop(∃ (cd : context.ContextDesc (IProp GF)) (γch : ChanNames),
    (□ (∀ Φ : val → IProp GF, True -∗
      ▷ (∀ (d : GoChan) (γd : ChanNames), context.isContextDone cd d γd -∗ Φ #d) -∗
      WP (App (Val #(methods ctx.ty go!"Done" ctx.v)) (Val #())) {{ Φ }})) ∗
    context.isContextDone cd ch γch)

/-- `reqRestRaw` over the predicate `says` in place of `reqSaysRaw`. -/
def reqRestOf (says : GoString → GoString → _root_.Perennial.net.url.URL → GoInterface → GoFunc → w64 → GoString →
    GoString → List w8 → IProp GF) (r : Loc) (meth host path : GoString) (body : List w8) : IProp GF :=
  iprop(∃ (v : _root_.Perennial.net.http.Request) (u : _root_.Perennial.net.url.URL),
    r ↦□ v ∗ v.URL' ↦□ u ∗ ⌜reqShape v meth⌝ ∗
    □ says v.Method' v.Host' u v.Body' v.GetBody' v.ContentLength' host path body ∗
    (⌜v.Cancel' = zeroValDef⌝ ∨ ∃ c : GoInterfaceOk, cancelFromDone c v.Cancel'))

/-- **The request struct at `r`**, read-only for good, and its URL: a client request of method `meth` for `path` at `host`
with the body bytes `body`. Its `Cancel` is `nil` or a context's `Done` channel.

Nothing writes the struct after `NewRequest` or `WithContext` returns it. `Client.Do` writes only copies: `send` after
`forkReq` (go1.27.3 `net/http/client.go:238-263`), and `setRequestCancel` either returns at once (no deadline, `:359-361`) or
gets the fork (`:261-264`). `Transport.RoundTrip` copies it before it replaces the body (`transport.go:813-815`,
`:836-838`). -/
def reqRestRaw (r : Loc) (meth host path : GoString) (body : List w8) : IProp GF :=
  reqRestOf reqSaysRaw r meth host path body

/-- **A URL `url.URL.String` is specified for** (`Spec/net/url/URL__String.lean`): a scheme, no opaque part, no user, a host
not omitted, no fragment. `url.Parse` of `http://`, a host and a path gives such a URL. -/
def urlRenders (u : _root_.Perennial.net.url.URL) : Prop :=
  u.Scheme' ≠ [] ∧ u.Opaque' = [] ∧ u.User' = null ∧ u.OmitHost' = false ∧ u.Fragment' = []

/-- **The rest of a request being built** at `r` (exclusive): its method, URL, body and
context, those of `R` but for the headers, which `reqOwn` keeps in its `Header` map (2026-10-23,
stage 5e-3: stated over those fields only, so that setting a header leaves it as it is). Its `URL` field holds a URL that
`url.URL.String` renders (`urlRenders`), both read-only for good: `NewRequest` sets it to the parsed URL, and nothing writes
the field or the URL after. -/
def reqRest (r : Loc) (R : HReq) : IProp GF :=
  iprop(reqRestRaw r R.meth R.host R.path R.body ∗
    ∃ (up : Loc) (u : _root_.Perennial.net.url.URL), reqF go!"URL" r ↦□ up ∗ up ↦□ u ∗ ⌜urlRenders u⌝)

/-- **A request being built** at `r` (exclusive): `NewRequest`'s result; its `Header` field holds
the map `hm`, whose `Set`s before `RoundTrip` build `R.hdr`. (#85, 2026-12-04) Its keys canonical
(`hdrsCanon`, which `Set` keeps): a raw key stored in the map (`h["x-foo"] = ...`) reaches the handler
canonicalized, where `reqHdrView` did not see it, and a raw `"transfer-encoding": "chunked"` makes Go's
server dechunk the body (`notes/axiom-review/http-hdr-canonical.md`, `examples/premisefix/httphdrcanon`). -/
def reqOwn (r : Loc) (R : HReq) : IProp GF :=
  iprop(∃ hm : Loc, reqF go!"Header" r ↦□ hm ∗ hdrOwn hm R.hdr ∗ reqRest r R ∗ ⌜hdrsCanon R.hdr⌝)

/-- **The request at `r` has the context `ctx`** (persistent; k8s 7f-4, Addendum T-i,
`notes/roundtripper-ctx-refuted.md`): what `r.WithContext(ctx)` returns (`WithContext_spec`). A
request's context is its unexported `ctx` field, set on a new request by `WithContext`,
`NewRequestWithContext` and `Clone` (net/http's own internal writes, in `Client.send`'s
`setRequestCancel` and the server's `readRequest`, touch only requests it allocates); nothing changes
it afterwards on a request the program holds (the struct is read-only, `reqRestRaw`): the field, read-only. -/
def reqCtx (r : Loc) (ctx : GoInterfaceOk) : IProp GF := iprop(reqF go!"ctx" r ↦□ GoInterface.ok ctx)

instance reqCtx_persistent (r : Loc) (ctx : GoInterfaceOk) : Persistent (reqCtx (GF := GF) r ctx) := by
  unfold reqCtx; infer_instance

/-- **The request at `r` has a context a round tripper can take** (persistent; k8s 7f-4, Addendum
T-i): a `*cancelCtx` child of `Background()` (`context.bgCancelChild`), what rafthttp's three senders
pass (`pipeline.post`, `snapshotSender.post`, `streamReader.dial`: `context.WithCancel(
context.Background())`). A `*http.Transport` reads the request's context
(`notes/roundtripper-ctx-refuted.md`): `Value` at `httptrace`'s key (go1.27.3
`net/http/transport.go:614`; a `*ClientTrace` there runs the program's hooks) and at `nettrace`'s two
(the dial), `Value(&cancelCtxKey)`, `Done`, `Err` and `Deadline`, and on `Done` it returns
`context.Cause` of it (`:698`); such a context answers `nil` at every key but `&cancelCtxKey`, has no
deadline, and its cause is `context.Canceled`. A weaker `isContext ∗ netCtxOk` would admit
`WithDeadlineCause(Background(), d, cause)`, whose program cause `RoundTrip` returns
(`TestRoundTripDeadlineCause`, `examples/premisefix/rtctx`). -/
def reqCtxBg (r : Loc) : IProp GF :=
  iprop(∃ ctx : GoInterfaceOk, reqCtx r ctx ∗ context.bgCancelChild ctx)

instance reqCtxBg_persistent (r : Loc) : Persistent (reqCtxBg (GF := GF) r) := by
  unfold reqCtxBg; infer_instance

-- `errTreeOk`, `errStrOk`, `errorString_errStrOk`, `errStrOk_nil`: in `Proof/errors/ErrStr.lean` (F2b-2 (a),
-- 2026-12-05: moved, unchanged, so the error sources below `net/http` can state them).

/-- **The `*bytes.Buffer` at `l` holds the unread bytes `bs`, for reading** (exclusive): its slice
`buf` holds `all`, its read offset `off` is within it, and `bs = all[off:]`. It does not own `buf`'s
spare capacity, which only a write grows into: `NewRequest` only reads a body. (Perennial's
`bytes.ownBuffer` until mit-pdos/perennial#670, which added the spare capacity for `Write`.) -/
def bufferHas (l : Loc) (bs : List w8) : IProp GF :=
  iprop(∃ (b : _root_.Perennial.bytes.Buffer) (all : List w8), l ↦ b ∗ b.buf' ↦* all ∗
    ⌜0 ≤ sint.Z b.off' ∧ sint.nat b.off' ≤ all.length ∧ bs = all.drop (sint.nat b.off')⌝)

/-- **A reader holding exactly `bs`** (exclusive): what `NewRequest` takes as a fixed body, `nil`
for an empty body, a `*bytes.Buffer` holding `bs` (`bufferHas`, what `bytes.NewBuffer(bs)`
returns), or (T5(b), 2026-12-05, ledger, coordinator-E #89 7441270222) a `*bytes.Reader` reading `bs`
(`bytes.readerAt`, what `bytes.NewReader(bs)` returns): Go's `NewRequest` gives both the same fixed-body
treatment (go1.27.3 `net/http/request.go`: `ContentLength` the unread length, `GetBody` a snapshot reader;
`notes/axiom-review/bytes-newreader.md`). (stdlib2, 2026-11-21: defined; until then opaque, with the
axioms `bytes.NewBuffer.wp_proof` and `readerHas_nil` producing it, now theorems.) -/
def readerHas (rd : GoInterface) (bs : List w8) : IProp GF :=
  iprop(⌜rd = GoInterface.nil ∧ bs = []⌝ ∨
    (∃ l : Loc, ⌜rd = interface.mkOk (go.GoType.PointerType _root_.Perennial.bytes.Buffer.ty) #l⌝ ∗
      bufferHas l bs) ∨
    ∃ l : Loc, ⌜rd = interface.mkOk (go.GoType.PointerType _root_.Perennial.bytes.Reader.ty) #l⌝ ∗
      bytes.readerAt l bs)

/-- **A stream's prefixes** (D42): `Pre` holds of `[]` and of every prefix of what it holds of. -/
def prefixClosed (Pre : List w8 → Prop) : Prop := Pre [] ∧ ∀ a b, Pre (a ++ b) → Pre a

/-- **A reader of a stream in `Pre` and `Φ`** (persistent, D42): its `Read` from a state `Src r`
(`r` read so far; `io.EOF`'s value `e`) reads `ys` with `r ++ ys` in `Pre`, and returns `EOF` only
at a complete stream, in `Φ`. The contract of a streamed body's reader on either side of the
connection (`streamHas`, `bodyStream_streamReaderOk`), and of a reader wrapping one. (Sweep repairs
1, S3, 2026-11-08) The bytes of `p` past `n` are unspecified: Go's `io.Reader` lets a `Read` use all
of `p` as scratch space during the call (`io/io.go:59`), and the snapshot body's exact-size reader
reads into `p` and then returns `0, ErrExpectEOF`, which `MultiReader` passes on; until then the
tail was claimed unchanged (`notes/axiom-review/snap-stream.md`, Scratch). (F2b-2's chain,
2026-12-05) Its error is `nil`, `io.EOF` (`e`) or an `E`-error (`E` defaults to `True`; a streamed
request body's is `errStrOk`, `streamHas`). -/
def streamReaderOk (rd : GoInterface) (Src : List w8 → IProp GF) (Pre Φ : List w8 → Prop)
    (e : GoInterface) (E : GoInterface → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(∃ ri : GoInterfaceOk, ⌜rd = GoInterface.ok ri⌝ ∗
    □ (∀ (r : List w8) (p : GoSlice) (xs : List w8),
      {{ Src r ∗ p ↦* xs ∗ ioEOF e }}
        (App (Val #(methods ri.ty go!"Read" ri.v)) (Val #p))
      {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
          ∃ ys zs : List w8, ⌜ys.length = sint.nat n ∧ zs.length = xs.length - ys.length ∧
            Pre (r ++ ys) ∧ (err = e → Φ (r ++ ys))⌝ ∗
          p ↦* (ys ++ zs) ∗ Src (r ++ ys) ∗ (⌜err = GoInterface.nil ∨ err = e⌝ ∨ E err) }}))

instance streamReaderOk_persistent (rd : GoInterface) (Src : List w8 → IProp GF)
    (Pre Φ : List w8 → Prop) (e : GoInterface) (E : GoInterface → IProp GF) :
    Persistent (streamReaderOk rd Src Pre Φ e E) := by
  unfold streamReaderOk; infer_instance

/-- **The right to read the stream of `rd`, in `Pre` and `Φ`** (exclusive, D42): a reader keeping
the contract, at its start. (ttlhttp F2, 2026-12-05) Its reads only: a streamed body is `streamHas`,
which adds its `Close`. (F2b-2's chain, 2026-12-05) Its errors other than `io.EOF` are `E`-errors. -/
def streamReads (rd : GoInterface) (Pre Φ : List w8 → Prop)
    (E : GoInterface → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(∃ (Src : List w8 → IProp GF) (e : GoInterface), ioEOF e ∗ streamReaderOk rd Src Pre Φ e E ∗
    Src [] ∗ ⌜prefixClosed Pre⌝)

/-- **A stream reader's `Close`, if it has one, returns** (persistent; ttlhttp F2, 2026-12-05,
coordinator-E #89 7439683810, `notes/axiom-review/leasehttp-clientdo.md`, F2): when `rd`'s dynamic
type is in `io.ReadCloser`'s type set, its `Close` returns, from any goroutine, any number of times,
with no resource (concurrently with a `Read` included). Go's `NewRequest` keeps such a body as it is
(else it wraps it in `io.NopCloser`), and the transport closes it after writing it, on its own
`writeLoop` goroutine (go1.27.3 `transfer.go:392-394`), or on an error path (`req.closeBody()`), maybe
after `RoundTrip` returned; `Client.Do` itself on a `301`-`303` hop. Its error is an `errStrOk` one (F2b-1, 2026-12-05): on HTTP/1.1 a `Close` error fails the exchange, wrapped (`*fmt.wrapError`), and `roundTripperOk` claims `errStrOk` of `RoundTrip`'s error (`notes/axiom-review/http-stream-close.md`, F2b). -/
def streamCloseOk (rd : GoInterface) : IProp GF :=
  iprop(□ ∀ ri : GoInterfaceOk,
    ⌜rd = GoInterface.ok ri ∧ go.typeSetContains ri.ty _root_.Perennial.io.ReadCloser.ty = true⌝ -∗
    {{ (True : IProp GF) }} (App (Val #(methods ri.ty go!"Close" ri.v)) (Val #()))
      {{ (err : GoInterface), RET #err; errStrOk err }})

instance streamCloseOk_persistent (rd : GoInterface) : Persistent (streamCloseOk (GF := GF) rd) := by
  unfold streamCloseOk; infer_instance

/-- **The right to read the stream of `rd`, in `Pre` and `Φ`, and to close it** (exclusive, D42):
`streamReads`, and (ttlhttp F2, 2026-12-05) its `Close` returns (`streamCloseOk`), and (FW, review
`notes/axiom-review/http-stream-close.md`) its dynamic type has no `WriteTo` method: the transport copies
the body with `io.CopyBuffer` (go1.27.3 `transfer.go`, `writeBody`, after unwrapping `NopCloser`), which
calls the source's `WriteTo` in place of `Read` when it has one, and `streamReads` says nothing of a
`WriteTo` (one that panics, or writes bytes outside `Pre`, met `streamHas` until then). What
`NewRequest` takes as a streamed body. (F2b-2's chain, 2026-12-05, `notes/audit.md` F2b) Its `Read`
errors other than `io.EOF` are `errStrOk`: Go's `RoundTrip` returns such an error itself (HTTP/1.1
and HTTP/2), and `roundTripperOk` claims `errStrOk` of its error
(`notes/axiom-review/http-stream-close.md`, `stream-read-errstr.md`). -/
def streamHas (rd : GoInterface) (Pre Φ : List w8 → Prop) : IProp GF :=
  iprop(streamReads rd Pre Φ errStrOk ∗ streamCloseOk rd ∗
    ⌜∀ ri : GoInterfaceOk, rd = GoInterface.ok ri → methodSet ri.ty !! go!"WriteTo" = none⌝)

/-- **A request body as its client gives it** (D42): fixed bytes, or a stream in `Pre` and `Φ`. -/
inductive Body where
  | fixed (bs : List w8)
  | stream (Pre Φ : List w8 → Prop)

/-- A body's bytes in its request (`HReq.body`): a streamed body's are not the request's. -/
@[reducible] def Body.bytes : Body → List w8
  | .fixed bs => bs
  | .stream _ _ => []

/-- **A reader of the body `K`** (exclusive, D42): `readerHas` of a fixed body's bytes, `streamHas`
of a stream. -/
def bodyHas (rd : GoInterface) : Body → IProp GF
  | .fixed bs => readerHas rd bs
  | .stream Pre Φ => streamHas rd Pre Φ

theorem bodyHas_fixed (rd : GoInterface) (bs : List w8) :
    bodyHas (GF := GF) rd (.fixed bs) = readerHas rd bs := rfl

/-- **The right to send, once, the body `K` held by the fields `Body`, `GetBody`, `ContentLength`** (opaque, exclusive).
`NewRequest` gives it for the reader it consumes; a send spends it. It tells a streamed body from an empty fixed one, which
have the same `Body.bytes`. A shallow copy of the request has the same three fields, so it can be sent in the original's
place, and only one of the two can. -/
opaque reqSendRaw [GooseSemantics] [HeapGS HasLC.hasLC GF] [go.Semantics] (b : GoInterface) (g : GoFunc) (n : w64)
    (K : Body) : IProp GF

/-- `reqStream` over the predicate `send` in place of `reqSendRaw`. -/
def reqStreamOf (send : GoInterface → GoFunc → w64 → Body → IProp GF) (r : Loc) (K : Body) : IProp GF :=
  iprop(∃ (b : GoInterface) (g : GoFunc) (n : w64), reqF go!"Body" r ↦□ b ∗ reqF go!"GetBody" r ↦□ g ∗
    reqF go!"ContentLength" r ↦□ n ∗ send b g n K)

/-- **The right to send the request at `r`, once, with the body `K`** (exclusive): the right of its three body fields.
`NewRequest` gives it, `WithContext` moves it to the copy, and neither send operation gives it back. -/
def reqStream (r : Loc) (K : Body) : IProp GF := reqStreamOf reqSendRaw r K

/-- (etcd-grove#94 batch B r3, 2026-12-16) **The Go types of a client response's body**: `noBody`, `*body`,
`*bodyEOFSignal`, `*gzipReader` or `*cancelTimerBody`. Every response body of this boundary comes from `RoundTrip` of
a `roundTripperOk` round tripper, whose one producer is etcd's `transport.NewTimeoutTransport` (an `*http.Transport` of
etcd `client/pkg/transport/transport.go:27-79`: `TLSClientConfig` and `DialContext` set, `Protocols`, `TLSNextProto`
nil), or from `Client.Get`/`Client.Do` over one. Such a transport speaks HTTP/1 only, over TLS too (go1.27.3
`net/http/transport.go:476-500`: `protocols()` without HTTP/2; `onceSetNextProtoDefaults` `:466-468` configures none;
`dialConn` `:1841-2117` sets no `pconn.alt`), and its registered `unix`/`unixs` round tripper returns another such
transport's response as is (etcd `transport.go:81-86`). The HTTP/1 `persistConn.readLoop` hands back `ReadResponse`'s
body, a `noBody` or `*body` (`readTransfer`, `transfer.go:571-589`), when there is none to read (`transport.go:
2547-2575`), else `&bodyEOFSignal{...}` over it (`:2578-2598`) or `&gzipReader{...}` over that (`:2599-2600`);
`readWriteCloserBody` (`:2732-2733`) only on a `101` with `Upgrade` headers, which no response at a registered address
has (a handler's status is at least 200, `respWriteHeader_spec`, `Error_spec`; `Upgrade` is in `respNoKeys`).
`Client.send` wraps the body in `&cancelTimerBody{...}` when the client has a `Timeout` (`client.go:301-307`; its
`io.NopCloser` at `:299` only replaces a nil body), and `Client.do` returns that response as is. -/
def cliBodyTyOk (t : go.GoType) : Prop :=
  t = _root_.Perennial.net.http.noBody.ty ∨ t = go.GoType.PointerType _root_.Perennial.net.http.body.ty ∨
    t = go.GoType.PointerType _root_.Perennial.net.http.bodyEOFSignal.ty ∨
    t = go.GoType.PointerType _root_.Perennial.net.http.gzipReader.ty ∨
    t = go.GoType.PointerType _root_.Perennial.net.http.cancelTimerBody.ty

/-- A client response's body is of a type of `cliBodyTyOk`. -/
def cliBodyTy (rd : GoInterface) : Prop :=
  ∃ ri : GoInterfaceOk, rd = GoInterface.ok ri ∧ cliBodyTyOk ri.ty

theorem cliBodyTy_ok {rd : GoInterface} {ri : GoInterfaceOk} (h : cliBodyTy rd) (hr : rd = GoInterface.ok ri) :
    cliBodyTyOk ri.ty := by
  obtain ⟨ri', h1, h2⟩ := h
  rw [hr] at h1
  cases h1
  exact h2

/-- `respReader`'s fact, raw (opaque). -/
opaque respReaderOpq [HeapGS HasLC.hasLC GF] [go.Semantics] (H : HttpNet GF) (rd : GoInterface) (R : HReq) (γk : GName) (st : w64)
  (r : List w8) : IProp GF

/-- `respReadAny`'s fact, raw (opaque). -/
opaque respReadAnyRaw [HeapGS HasLC.hasLC GF] [go.Semantics] (rd : GoInterface) : IProp GF

/-- Only the client response types without WriteTo are read by the discard pool.
Each implementation is supplied explicitly so the axiom mentions no unpinned method. -/
def respDrainImpl (b e g c : val) (rd : GoInterface) : IProp GF :=
  iprop(□ ∀ ri : GoInterfaceOk, ⌜rd = GoInterface.ok ri⌝ -∗
    ⌜ri.ty = _root_.Perennial.net.http.noBody.ty →
        ri.v = #_root_.Perennial.net.http.noBody.mk⌝ ∗
    (⌜ri.ty = go.GoType.PointerType _root_.Perennial.net.http.body.ty⌝ -∗
      _root_.Perennial.io.drainRead (App (Val b) (Val ri.v))) ∗
    (⌜ri.ty = go.GoType.PointerType _root_.Perennial.net.http.bodyEOFSignal.ty⌝ -∗
      _root_.Perennial.io.drainRead (App (Val e) (Val ri.v))) ∗
    (⌜ri.ty = go.GoType.PointerType _root_.Perennial.net.http.gzipReader.ty⌝ -∗
      _root_.Perennial.io.drainRead (App (Val g) (Val ri.v))) ∗
    (⌜ri.ty = go.GoType.PointerType _root_.Perennial.net.http.cancelTimerBody.ty⌝ -∗
      _root_.Perennial.io.drainRead (App (Val c) (Val ri.v))))

/-- An exclusive reader can irreversibly give up its prefix guarantee. The
shared view is behind a consuming update because a persistent conjunct
could otherwise be framed out while retaining the exclusive reader.
The response producers supply the choice, which the tracked read operations
return at the new offset. -/
def respReaderChoice
    (exclusive : HttpNet GF → GoInterface → HReq → GName → w64 → List w8 → IProp GF)
    (anyRead : GoInterface → IProp GF) (b e g c : val)
    (H : HttpNet GF) (rd : GoInterface) (R : HReq) (γk : GName) (st : w64) (r : List w8) : IProp GF :=
  iprop(exclusive H rd R γk st r ∧
    (|==> ((□ anyRead rd) ∗ respDrainImpl b e g c rd)))

/-- **A response's body reader** for the request `R` to `a`, of status `st`, having read `r`
(exclusive): its reads stay a prefix of what the handler wrote. (etcd-grove#94 batch B r3, 2026-12-16) Of a client
response's body type (`cliBodyTy`): until then opaque, now the opaque fact and the type. -/
def respReader (H : HttpNet GF) (rd : GoInterface) (R : HReq) (γk : GName) (st : w64)
    (r : List w8) : IProp GF :=
  iprop(respReaderChoice respReaderOpq respReadAnyRaw
    _root_.Perennial.net.http.body.Read.impl _root_.Perennial.net.http.bodyEOFSignal.Read.impl
    _root_.Perennial.net.http.gzipReader.Read.impl _root_.Perennial.net.http.cancelTimerBody.Read.impl
    H rd R γk st r ∗ ⌜cliBodyTy rd⌝)

theorem respReader_ty (H : HttpNet GF) (rd : GoInterface) (R : HReq) (γk : GName) (st : w64) (r : List w8) :
    respReader H rd R γk st r ⊢ ⌜cliBodyTy rd⌝ := by
  unfold respReader
  iintro ⟨-, %h⟩
  ipureintro; exact h

/-- **A received response** at `resp` for `R`, of status `st` (persistent field facts: its
`StatusCode` is `st`, its `Header` some header map, its `Body` the reader `rd`, not `nil`). -/
def respAt (resp : Loc) (st : w64) (rd : GoInterface) (Hd : List (GoString × GoString) → Prop) :
    IProp GF :=
  iprop(respF go!"StatusCode" resp ↦□ st ∗
    (∃ (hm : Loc) (hs : List (GoString × GoString)), respF go!"Header" resp ↦□ hm ∗
      hdrAt (GF := GF) hm hs ∗ ⌜Hd hs⌝) ∗
    respF go!"Body" resp ↦□ rd ∗ ⌜rd ≠ GoInterface.nil⌝)

instance respAt_persistent (resp : Loc) (st : w64) (rd : GoInterface)
    (Hd : List (GoString × GoString) → Prop) : Persistent (respAt (GF := GF) resp st rd Hd) := by
  unfold respAt; infer_instance

/-- `respCloserRaw`'s fact, raw (opaque). -/
opaque respCloserRaw [HeapGS HasLC.hasLC GF] [go.Semantics] (rd : GoInterface) : IProp GF

/-- **The right to close a response's body** `rd` (persistent; 2026-10-23, stage 5c): what
`RoundTrip` gives with the body. Go's response body supports a `Close` from another goroutine,
concurrent with a `Read` (it ends the connection's read: the reader then fails), and more than one
`Close`; the stream reader's `stop` closes the body its `decodeLoop` reads. (etcd-grove#94 batch B r3, 2026-12-16)
Of a client response's body type (`cliBodyTy`), as `respReader`. -/
def respCloser (rd : GoInterface) : IProp GF := iprop(□ respCloserRaw rd ∗ ⌜cliBodyTy rd⌝)

instance respCloser_persistent (rd : GoInterface) : Persistent (respCloser (GF := GF) rd) := by
  unfold respCloser; infer_instance

theorem respCloser_ty (rd : GoInterface) : respCloser (GF := GF) rd ⊢ ⌜cliBodyTy rd⌝ := by
  unfold respCloser
  iintro ⟨-, %h⟩
  ipureintro; exact h

/-- **How a request of body `K` may be sent** (D42): a fixed body for a request its host's
protocol does not stream; a streamed body for one it does, with the protocol's contract of it. -/
@[reducible] def reqSendOk (H : HttpNet GF) (R : HReq) (γk : GName) : Body → IProp GF
  | .fixed _ => iprop(⌜¬ (H.proto R.host).streamed R⌝)
  | .stream Pre Φ => iprop(⌜(H.proto R.host).streamed R ∧ R.body = []⌝ ∗
      □ (H.proto R.host).sreq R γk Pre Φ)

/-- `netErr`'s fact, raw (opaque). -/
opaque netErrRaw [HeapGS HasLC.hasLC GF] [go.Semantics] (e : GoInterface) : IProp GF

/-- **An error net/http made** (persistent; 2026-10-24, rafthttp stage 7d): `RoundTrip`'s, a
response body read's (`ReadAll_any_spec`). Such an error wraps nothing of the program's but its
request body's reader's errors; what rafthttp concludes of it is `rafthttp.netErrNotRemoved_spec`
(it is not rafthttp's `errMemberRemoved`). (k8s 7f-4, Addendum T-i) It may also be the cause of the
request's context, which a round tripper returns once the context is done (go1.27.3
`net/http/transport.go:698`) and a body read after that: for the contexts `RoundTrip` takes
(`reqCtxBg`), `context.Canceled` (`TestRoundTripBgCancel`, `examples/premisefix/rtctx`). So `netErr`
includes `context.Canceled` itself: no law may separate `netErr` from `Canceled` (that a `netErr`
is not `Canceled`, or that `errors.Is(e, Canceled)` is false of it). -/
def netErr (e : GoInterface) : IProp GF := iprop(□ netErrRaw e)

instance netErr_persistent (e : GoInterface) : Persistent (netErr (GF := GF) e) := by
  unfold netErr; infer_instance

/-- `transportOk`'s fact, raw (opaque). -/
opaque transportOkRaw [HeapGS HasLC.hasLC GF] [go.Semantics] (tr : Loc) : IProp GF

/-- **An `*http.Transport` etcd built at `tr`** (persistent; etcd-grove#94 pinH, 2026-12-16, coordinator-E 7782600396):
`tr` is the `&http.Transport{...}` that `transport.NewTimeoutTransport` returned (`client/pkg/transport/transport.go`
`NewTransport`, `timeout_transport.go:27`), a live transport whose methods may be called from any goroutine (go1.27.3
`net/http/transport.go`: a `Transport` is safe for concurrent use). Produced only by `NewTimeoutTransport`'s spec,
through `roundTripperOk`; what `CloseIdleConnections` needs of its receiver. Until then `CloseIdleConnections` read
its receiver off `roundTripperOk` alone, which holds vacuously of any value at a network none of whose requests is
sendable: that axiom proved `False` (`notes/axiom-review/`, pinH H1v). -/
def transportOk (tr : Loc) : IProp GF := iprop(□ transportOkRaw tr)

instance transportOk_persistent (tr : Loc) : Persistent (transportOk (GF := GF) tr) := by
  unfold transportOk; infer_instance

/-- **A round tripper of the network `H`** (persistent; what rafthttp's names-only
`NewRoundTripper`/`newStreamRoundTripper` return): `RoundTrip` of a request built for `R`, with
its ticket `γk`, the protocol registered for its host (`httpProtoAt`) and
`□ (H.proto R.host).req R γk`, (D42) its body of a kind the protocol allows (`reqSendOk`, with a
streamed body's stream, `reqStream`, which `RoundTrip` consumes), either fails (with an error of
net/http's, `netErr`: stage 7d) or returns a response whose status
`st` is a handler run's or the server's own (with `□ ∃ w, resp R γk st w`: the server's own answers,
`srvStatuses`, are in the protocol, `Proto.srvOk`, which `reserve` asks of every registered one;
http-boundary-fix 2026-11-14) and whose body reader starts at `[]`, with
the right to close the body (`respCloser`, 2026-10-23, stage 5e-3); the request is the caller's
again (`RoundTrip` must not modify it). (k8s 7f-4, Addendum T-i, the fix of a refutation:
`notes/roundtripper-ctx-refuted.md`) The request's context is a `*cancelCtx` child of `Background()`
(`reqCtxBg`): without it, a context whose `Value` panics at `httptrace`'s key, or holds a
`*ClientTrace`, made `RoundTrip` panic, and a done context's own error came back. (etcd-grove#94 pinH, 2026-12-16, coordinator-E 7782600396) A round tripper of
dynamic type `*http.Transport` holds a pointer `tr` with `transportOk tr`: its only producer is `NewTimeoutTransport`,
whose `&http.Transport{...}` it is; `CloseIdleConnections` takes it. It claims more of NTT's post, true of Go
(coordinator-E #94 7786436695): on success `NewTimeoutTransport` returns `NewTransport`'s non-nil `*http.Transport`
(client/pkg/v3 `transport/timeout_transport.go:28-51`, `transport/transport.go:41`), and `CloseIdleConnections` on it
returns (go1.27.3 `net/http/transport.go:949-990`); the witness's nil `*Transport` serves only consistency. -/
def roundTripperOk (H : HttpNet GF) (rt : GoInterface) : IProp GF :=
  iprop(∃ ti : GoInterfaceOk, ⌜rt = GoInterface.ok ti⌝ ∗
    □ (⌜ti.ty = go.GoType.PointerType _root_.Perennial.net.http.Transport.ty⌝ -∗
      ∃ tr : Loc, ⌜ti.v = #tr⌝ ∗ transportOk tr) ∗
    □ (∀ (r : Loc) (R : HReq) (γk : GName) (K : Body),
      {{ reqOwn r R ∗ reqStream r K ∗ reqCtxBg r ∗ reqSendOk H R γk K ∗ reqTicket γk ∗
          httpProtoAt R.host (H.proto R.host) ∗ □ (H.proto R.host).req R γk }}
        (App (Val #(methods ti.ty go!"RoundTrip" ti.v)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); reqOwn r R ∗
          (⌜err ≠ GoInterface.nil⌝ ∗ errStrOk err ∗ netErr err ∨
           ⌜err = GoInterface.nil⌝ ∗ ∃ (st : w64) (rd : GoInterface),
            respAt resp st rd (fun hc => ∃ hs, (H.proto R.host).rhdr R hs ∧ srvView hs hc) ∗
            (□ ∃ w, (H.proto R.host).resp R γk st w) ∗
            respReader H rd R γk st [] ∗ respCloser rd) }}))

instance roundTripperOk_persistent (H : HttpNet GF) (rt : GoInterface) :
    Persistent (roundTripperOk H rt) := by
  unfold roundTripperOk; infer_instance

/-! ### The client's side: `Client.Get` (T1 of #85) -/

/-- **A client exactly as `getClusterFromRemotePeers` builds it** (persistent; T1 of #85, 2026-12-04, narrowed by
coordinator-E for Upamanyu, #85 7404301648, 7406929024): `&http.Client{Transport: rt, Timeout: tmo,
CheckRedirect: cr}`, every other field (`Jar`) its zero value, as a read-only points-to of the whole struct
(`http.Client`'s type is translated since T1: `Code/net/http.toml` imports `time` and `net/url`). Go's `Client`
methods only read its fields (a `Client` is safe for concurrent use). -/
def clientAt (c : Loc) (rt : GoInterface) (tmo : w64) (cr : GoFunc) : IProp GF :=
  iprop(c ↦□ (_root_.Perennial.net.http.Client.mk rt cr (zero_val _root_.Perennial.net.http.CookieJar) tmo))

instance clientAt_persistent (c : Loc) (rt : GoInterface) (tmo : w64) (cr : GoFunc) :
    Persistent (clientAt (GF := GF) c rt tmo cr) := by
  unfold clientAt; infer_instance

/-- **A `CheckRedirect` that answers every redirect with its own response** (persistent; T1 of #85): called with
any request and list, it returns the value of `http.ErrUseLastResponse` itself and does nothing else (etcd's
`func(req *http.Request, via []*http.Request) error { return http.ErrUseLastResponse }`), which `Client.do`
compares with `==` (go1.27.3 `client.go:716`; a wrapped one makes `Get` return the response and an error,
`examples/axiomcx/clientget/`'s `TestCheckRedirectValue`). -/
def redirLastOk (cr : GoFunc) : IProp GF :=
  iprop(□ ∀ (r : Loc) (via : GoSlice) (Φ : val → IProp GF),
    (∀ e : GoInterface, globalAddr _root_.Perennial.net.http.ErrUseLastResponse ↦□ e -∗ Φ #e) -∗
      WP (App (App (Val #cr) (Val #r)) (Val #via)) {{ Φ }})

instance redirLastOk_persistent (cr : GoFunc) : Persistent (redirLastOk (GF := GF) cr) := by
  unfold redirLastOk; infer_instance

/-- **A URL path the client sends as it is** (T1 of #85): no `?`, `#` or `%` (a query, a fragment, an escape). Of a
path starting with `/`, Go's server gives the handler this path (`r.URL.Path`), or `url.Parse` refuses the URL (a
control byte: then `Get` fails): `examples/axiomcx/clientget/`'s `TestPathFidelity`, every byte. -/
def urlPathPlain (path : GoString) : Prop := ∀ c ∈ path, c ≠ W8 63 ∧ c ≠ W8 35 ∧ c ≠ W8 37

/-- The request `Get` of `"http://" ++ a ++ path` sends: a `GET` with no header (Go's client's own keys aside,
`reqHdrView`) and no body. A names-only request (`namesOnlyReq`): every registered protocol admits it. -/
def getReq (a path : GoString) : HReq := ⟨go!"GET", a, path, [], []⟩

/-- **`c.Get(url)`** (T1 of #85, 2026-12-04; `examples/axiomcx/clientget/`, `notes/axiom-review/http-clientget.md`;
approved, narrowed, by coordinator-E for Upamanyu, #85 7404301648, 7406929024) of a client built exactly as
`getClusterFromRemotePeers` builds it (`clientAt`: every field pinned, `Jar` zero; its `CheckRedirect` etcd's,
`redirLastOk`), its round tripper `rt` the one etcd passes (`rafthttp.NewRoundTripper`'s, whose spec gives exactly
these two facts: `roundTripperOk` of the network `H`, of dynamic type `*http.Transport`), at
`url = "http://" ++ a ++ path`, `a` a host `url.Parse` keeps (`urlHostOk`, the grammar: the request's `Host` is `a`)
whose protocol is registered and dialed directly (`httpProtoAt`), `path` starting with `/` and `urlPathPlain`. The
grammar does not make `a` name one listener: two grammar hosts can reach the same one (`127.0.0.1:0PORT` and
`LocalHost:PORT` both reach `127.0.0.1:PORT`, measured, #84 7507725931 C). What keeps an alias from answering with
another address's protocol is `httpProtoAt a`: its only producer, `addr_set_proto`, spends `addrUnset a`, which comes
only from `addrs_start`, under the canonical `Net.addrOk` (`a.b.c.d:p`, one spelling per listener); an alias has no
`addrUnset`, so no `httpProtoAt`, and the triple cannot be applied at it. Go (go1.27.3 `client.go:176-310, 486-767`)
builds the request (`NewRequest("GET", url, nil)`), sends it once with `send` (under a deadline context and with a
`cancelTimerBody` wrapping the body when `tmo > 0`), and returns a `3xx` as it is (`CheckRedirect` answers
`ErrUseLastResponse`; a `3xx` with no `Location` is returned before it is called; an unparsable `Location` is an
error). So either an error of net/http's (`errStrOk`: a `*url.Error` of a dial, `RoundTrip`, timeout or
`Location` error), or a response of status `st` whose headers and body are the address's protocol's, as
`roundTripperOk`'s `RoundTrip` gives them: its body reader at `[]` (the timeout wrapper's reads are the
transport's, a prefix of the handler's bytes, until it fails) with the right to close it. The ticket `γk` is
existential: the request is names-only (no ticket asked of the caller), and Go may replay a `GET`. -/
def ClientGet_spec (H : HttpNet GF) : Prop :=
  ∀ (c : Loc) (rt : GoInterface) (ti : GoInterfaceOk) (tmo : w64) (cr : GoFunc) (a path : GoString),
    rt = GoInterface.ok ti → ti.ty = go.GoType.PointerType _root_.Perennial.net.http.Transport.ty →
    urlHostOk a → path.head? = some (W8 47) → urlPathPlain path →
    ¬ go!"/members/promote/" <+: path →
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗ clientAt c rt tmo cr ∗ redirLastOk cr ∗
          roundTripperOk H rt ∗ httpProtoAt a (H.proto a) }}
        (App (Val (c @!! go.GoType.PointerType _root_.Perennial.net.http.Client.ty @!! go!"Get"))
          (Val #(go!"http://" ++ a ++ path)))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          ⌜err ≠ GoInterface.nil⌝ ∗ errStrOk err ∨
          ⌜err = GoInterface.nil⌝ ∗ ∃ (γk : GName) (st : w64) (rd : GoInterface),
            respAt resp st rd (fun hc => ∃ hs, (H.proto a).rhdr (getReq a path) hs ∧ srvView hs hc) ∗
            (□ ∃ w, (H.proto a).resp (getReq a path) γk st w) ∗
            respReader H rd (getReq a path) γk st [] ∗ respCloser rd }}

/-! ### The server's side -/

/-- `srvHanded`'s fact, raw (opaque). -/
opaque srvHandedRaw [HeapGS HasLC.hasLC GF] [go.Semantics] (r : Loc) : IProp GF

/-- **The request at `r` is one net/http's server handed a handler** (persistent; trusted, opaque, no law;
#90 D.1, 2026-12-08, `notes/specs-only/ledger.md`): made only by the serve boundary, `reqAt`'s last
conjunct, which only a handler's invocation is given (`handlerOk`, `handlerFor`: `Serve_ok`,
`mux_handlerOk_ok`); no spec gives it of a request the program allocates (`NewRequest`, a struct
literal, `WithContext`, `Clone`). It is what makes the axioms on a server request's own state
(`ReqContext_ok`, `ReqContext_isContext_interim`: its context is the server's, `server.go:1089`) false
of no request the program could build. -/
def srvHanded (r : Loc) : IProp GF := iprop(□ srvHandedRaw r)

instance srvHanded_persistent (r : Loc) : Persistent (srvHanded (GF := GF) r) := by
  unfold srvHanded; infer_instance

/-- **A received request** at `r` (persistent field facts): its `Method`, `URL` (a `*url.URL` whose
`Path` is `R.path` and whose `RawQuery` is empty, #102 item 9: every modelled sender's URL is `urlOf host path`
(whose `String` escapes a `?` of `path`), `http://` and a host followed by a path with no `?`, or gRPC's `PRI *`; and
none follows a redirect (`redirLastOk`, or `RoundTrip` called directly), since a followed `Location` can carry a
query: a new sender spec must keep both, or `HReq` must record the query; not claimed: `ForceQuery`, or
requests from outside the program; every sender listed in `notes/axiom-review/http-reqat-no-query.md`; `examples/axiomcx/httpreqquery`), `Header` (`hdrAt` of headers that are `R.hdr`'s at every key but the ones Go's
client sets itself, values trimmed: `reqHdrView`; http-boundary-fix, independent review,
2026-11-14: until then `R.hdr` itself, false of `Accept-Encoding`, `User-Agent`, `Content-Length`
and of padded values, `examples/premisefix/httpreqhdr`), `RemoteAddr` (some ASCII string: the server
writes the peer's `ip:port`) and `Body` (the reader `rd`, never `nil`: the server sets `NoBody`
for an empty one). (#90 D.1, 2026-12-08) And handed to a handler by the server (`srvHanded r`), so that
no program can build it for a request of its own (until then it was field facts only, which a request the
program allocates could give). -/
def reqAt (r : Loc) (R : HReq) (rd : GoInterface) : IProp GF :=
  iprop(reqF go!"Method" r ↦□ R.meth ∗
    (∃ u : Loc, reqF go!"URL" r ↦□ u ∗
      urlF go!"Path" u ↦□ R.path ∗ urlF go!"RawQuery" u ↦□ go!"") ∗
    (∃ (hm : Loc) (hs : List (GoString × GoString)), reqF go!"Header" r ↦□ hm ∗ hdrAt hm hs ∗
      ⌜reqHdrView R.hdr hs⌝) ∗
    (∃ ra : GoString, reqF go!"RemoteAddr" r ↦□ ra ∗ ⌜asciiStr ra⌝) ∗
    reqF go!"Body" r ↦□ rd ∗ ⌜rd ≠ GoInterface.nil⌝ ∗ srvHanded r)

instance reqAt_persistent (r : Loc) (R : HReq) (rd : GoInterface) :
    Persistent (reqAt (GF := GF) r R rd) := by
  unfold reqAt; infer_instance

/-- `bodyReader`'s fact, raw (opaque). -/
opaque bodyReaderOpq [HeapGS HasLC.hasLC GF] [go.Semantics] (rd : GoInterface) (R : HReq) (r : List w8) : IProp GF

/-- **A request body's reader** for `R`, having read `r` (exclusive): reads stay a prefix of
`R.body`; `EOF` only once all of it is read, unless a `Read` failed first (`bodyFailed`).
(etcd-grove#94 batch S http2, 2026-12-16) Of a server's body type (`srvBodyTy`): until then opaque, now the opaque fact
and the type. -/
def bodyReader (rd : GoInterface) (R : HReq) (r : List w8) : IProp GF :=
  iprop(bodyReaderOpq rd R r ∗ ⌜srvBodyTy rd⌝)

theorem bodyReader_ty (rd : GoInterface) (R : HReq) (r : List w8) :
    bodyReader (GF := GF) rd R r ⊢ ⌜srvBodyTy rd⌝ := by
  unfold bodyReader
  iintro ⟨-, %h⟩
  ipureintro; exact h

/-- `bodyFailed`'s fact, raw (opaque). -/
opaque bodyFailedOpq [HeapGS HasLC.hasLC GF] [go.Semantics] (rd : GoInterface) (R : HReq) (r : List w8) : IProp GF

/-- **A request body's reader after a failed `Read`** for `R`, having read `r` (exclusive; #85
hashkv3, 2026-12-05, coordinator-E #85 7426660907): a `Read` returned an error other than `io.EOF`
(`bodyRead_spec`). Only `Close` takes it (`ReqBodyClose_spec`); nothing is said of a later `Read`:
after `io.ErrUnexpectedEOF` (an HTTP/1 body shorter than its `Content-Length`), Go's body reader
returns `(0, io.EOF)` short of `R.body` (go1.27.3 `net/http/transfer.go:861-885`, `sawEOF`;
`examples/axiomcx/bodyreadfail`), where `bodyReader` promises `EOF` only at its end. (etcd-grove#94 batch S http2,
2026-12-16) Of a server's body type (`srvBodyTy`), as `bodyReader`. -/
def bodyFailed (rd : GoInterface) (R : HReq) (r : List w8) : IProp GF :=
  iprop(bodyFailedOpq rd R r ∗ ⌜srvBodyTy rd⌝)

theorem bodyFailed_ty (rd : GoInterface) (R : HReq) (r : List w8) :
    bodyFailed (GF := GF) rd R r ⊢ ⌜srvBodyTy rd⌝ := by
  unfold bodyFailed
  iintro ⟨-, %h⟩
  ipureintro; exact h

/-- (#88 F1, 2026-12-06) **`io.Copy(dst, rd)` into an `*os.File` reads `rd` only through its `Read`**
(go1.27.3, Linux; a destination with its own `ReadFrom` could do anything, so this is for a file
destination, as `snap.Snapshotter.SaveDBFrom`'s): `copyBuffer` calls the source's `WriteTo` when it has one (`io/io.go:410`);
an `*os.File` destination's `ReadFrom` (`io/io.go:414`) unwraps an `*io.LimitedReader`
(`os/zero_copy_posix.go:26`), tries `copy_file_range` only from an `*os.File` source (or its
`fileWithoutWriteTo` wrapper, `zero_copy_linux.go:99-103`: both have `WriteTo`), and splices from a
source with `SyscallConn` (`os/zero_copy_linux.go:68,124-129`), never calling its `Read`. A reader with neither method that is not an `*io.LimitedReader`
falls through to `genericReadFrom`/the buffer loop, which only `Read`s (review
`notes/axiom-review/savedbfrom-copyreads.md`; Go tests `examples/axiomcx/savedbwriteto`,
`savedbcopyreads`, `srvbodytypes`). -/
def copyReadsOnly (rd : GoInterface) : Prop :=
  ∀ ri : GoInterfaceOk, rd = GoInterface.ok ri →
    methodSet ri.ty !! go!"WriteTo" = none ∧ methodSet ri.ty !! go!"SyscallConn" = none ∧
    ri.ty ≠ go.GoType.PointerType _root_.Perennial.io.LimitedReader.ty

/-- `bodyStreamRaw`'s fact (opaque). -/
opaque bodyStreamOpq [HeapGS HasLC.hasLC GF] [go.Semantics] (rd : GoInterface) (Pre Φ : List w8 → Prop) (r : List w8) : IProp GF

/-- `bodyStream`'s fact, raw: the opaque fact, and (etcd-grove#94 batch S http2, 2026-12-16) the body's type, a
server's (`srvBodyTy`; until then opaque). -/
def bodyStreamRaw (rd : GoInterface) (Pre Φ : List w8 → Prop) (r : List w8) : IProp GF :=
  iprop(bodyStreamOpq rd Pre Φ r ∗ ⌜srvBodyTy rd⌝)

/-- **A streamed request body's reader**, in `Pre` and `Φ`, having read `r` (exclusive, D42): its
reads stay in `Pre`; `EOF` only at a complete stream, in `Φ` (`bodyStreamRead_spec`). (prove-http3,
2026-11-21) What it has read is in `Pre`, and the reader is not `nil` (Go's server gives a handler a
request whose `Body` is never `nil`, go1.27.3 `net/http/request.go:181`: "For server requests, the
Request Body is always non-nil"): until then opaque, now
the raw fact with those two, what `io.ReadFull` of it needs (`ReadFull_stream_ok`, proved).
(#88 F1, 2026-12-06, coordinator-E #88 7454061123; reviews `notes/axiom-review/savedbfrom-tform.md`,
`savedbfrom-copyreads.md`) **Once it has yielded a byte, `io.Copy` reads it only through `Read`**
(`copyReadsOnly`). True of go1.27.3's server: a handler's `Body` is `*http.body` (`transfer.go`,
`readTransfer`), `*expectContinueReader` (`server.go`, `Expect: 100-continue`), HTTP/2's
`*http2.requestBody`, or `http.NoBody` (`http.go:196`, an empty body); the server applies no
`MaxBytesReader` and no other wrapper; none of the first three has `WriteTo` or `SyscallConn` or is an
`*io.LimitedReader`. `NoBody` has a `WriteTo` but its `Read` is `(0, io.EOF)`: it never yields a byte, so
the clause holds of it vacuously; stated with `r ≠ []` so as not to name it. -/
def bodyStream (rd : GoInterface) (Pre Φ : List w8 → Prop) (r : List w8) : IProp GF :=
  iprop(bodyStreamRaw rd Pre Φ r ∗ ⌜Pre r ∧ rd ≠ GoInterface.nil ∧ (r ≠ [] → copyReadsOnly (GF := GF) rd)⌝)

theorem bodyStream_ty (rd : GoInterface) (Pre Φ : List w8 → Prop) (r : List w8) :
    bodyStream (GF := GF) rd Pre Φ r ⊢ ⌜srvBodyTy rd⌝ := by
  unfold bodyStream bodyStreamRaw
  iintro ⟨⟨-, %h⟩, -⟩
  ipureintro; exact h

/-- **A received request's body** (D42): the request's bytes for a request its protocol does not
stream (`bodyReader`); for one it does, a stream in `Pre` and `Φ` of the protocol's contract
(`bodyStream`). -/
def reqBody (H : HttpNet GF) (a : GoString) (R : HReq) (γk : GName) (rd : GoInterface) :
    IProp GF :=
  iprop((⌜¬ (H.proto a).streamed R⌝ ∗ bodyReader rd R []) ∨
    (⌜(H.proto a).streamed R⌝ ∗ ∃ Pre Φ : List w8 → Prop,
      □ (H.proto a).sreq R γk Pre Φ ∗ ⌜prefixClosed Pre⌝ ∗ bodyStream rd Pre Φ []))

/-- A request the protocol does not stream has its bytes as its body. -/
theorem reqBody_fixed (H : HttpNet GF) (a : GoString) (R : HReq) (γk : GName) (rd : GoInterface)
    (h : ¬ (H.proto a).streamed R) : reqBody H a R γk rd ⊢ bodyReader rd R [] := by
  unfold reqBody
  iintro (⟨-, Hb⟩ | ⟨%hs, -⟩)
  · iexact Hb
  · exact absurd hs h

/-- `respWriter`'s fact, raw (opaque). -/
opaque respWriterOpq [HeapGS HasLC.hasLC GF] [go.Semantics] (H : HttpNet GF) (wr : GoInterface) (a : GoString) (R : HReq) (γk : GName)
  (st : Option w64) (w : List w8) : IProp GF

/-- **A response writer** for the request `R` to `a`, with the status set (`none` before
`WriteHeader`) and the bytes written `w` (exclusive; it may be passed to another goroutine, as the
stream handler does). (etcd-grove#94 batch S http2, 2026-12-16) A server's writer, a `*response` (`srvWriterTy`): until
then opaque, now the opaque fact and the type. -/
def respWriter (H : HttpNet GF) (wr : GoInterface) (a : GoString) (R : HReq) (γk : GName)
    (st : Option w64) (w : List w8) : IProp GF :=
  iprop(respWriterOpq H wr a R γk st w ∗ ⌜srvWriterTy wr⌝)

theorem respWriter_ty (H : HttpNet GF) (wr : GoInterface) (a : GoString) (R : HReq) (γk : GName)
    (st : Option w64) (w : List w8) : respWriter H wr a R γk st w ⊢ ⌜srvWriterTy wr⌝ := by
  unfold respWriter
  iintro ⟨-, %h⟩
  ipureintro; exact h

/-- **A handler's response writer when it returns** (2026-10-23, rafthttp stage 5e): given back
(Go: "A ResponseWriter may not be used after the Handler.ServeHTTP method has returned"),
committed, or not if the handler panics (`Serve` recovers the panic and drops the connection). -/
def handlerDone (H : HttpNet GF) (wr : GoInterface) (a : GoString) (R : HReq) (γk : GName)
    (v : val) : IProp GF :=
  iprop((∃ st w, respWriter H wr a R γk (some st) w) ∨
    ⌜v.isPanic = true⌝ ∗ respWriter H wr a R γk none [])

/-- **A handler of the address `a`** (persistent), lending each invocation the resource `Rs`:
`ServeHTTP` of any request the network delivers to `a`, with its ticket if the request is never
replayed (`reqTicketOnce`, http-boundary-fix 2026-11-14: a replayed `GET` runs the handler twice), its body (`reqBody`,
D42: fixed or streamed, as the protocol says) and a
fresh response writer (a non-`nil` interface value, an `http.Flusher`: the server's writers are)
with its empty header map, returns `Rs` and the writer (`handlerDone`; or panics, giving them back
too: `Serve` recovers the panic). -/
def handlerOk (H : HttpNet GF) (a : GoString) (Rs : IProp GF) (h : GoInterface) : IProp GF :=
  iprop(∃ hi : GoInterfaceOk, ⌜h = GoInterface.ok hi⌝ ∗
    □ (∀ (wi : GoInterfaceOk) (r : Loc) (R : HReq) (γk : GName) (rd : GoInterface),
      reqAt r R rd -∗ ⌜R.host = a⌝ -∗ □ (H.proto a).req R γk -∗ reqTicketOnce R γk -∗
        reqBody H a R γk rd -∗ respWriter H (GoInterface.ok wi) a R γk none [] -∗
        respHdrs (GoInterface.ok wi) [] -∗
        ⌜go.typeSetContains wi.ty _root_.Perennial.net.http.Flusher.ty = true⌝ -∗ Rs -∗
        WP (App (App (Val #(methods hi.ty go!"ServeHTTP" hi.v)) (Val #(GoInterface.ok wi)))
          (Val #r)) {{ v, Rs ∗ handlerDone H (GoInterface.ok wi) a R γk v }}))

/-- **Before a response's commit, its headers are ready** (2026-10-23, rafthttp stage 5e): the
header map not yet committed, holding headers of the protocol (`rhdr`), (http-boundary-fix,
independent review, 2026-11-14) which Go carries to the client unchanged (`respHdrsOk`) but for the
keys Go's server sets itself (`srvKeys`, of which the client's view, `srvView`, says nothing: Go's
client deletes a `Connection: close`, `notes/axiom-review/http-connclose.md`); nothing once
committed. -/
def hdrsReady (H : HttpNet GF) (wr : GoInterface) (a : GoString) (R : HReq) :
    Option w64 → IProp GF
  | none => iprop(∃ hs, respHdrs wr hs ∗ ⌜(H.proto a).rhdr R hs ∧ respHdrsOk hs⌝)
  | some _ => iprop(True)

/-! ### The specs (statements for review; see the file header) -/

/-- `http.Serve(l, h)` on the listener bound at `a` with `a`'s protocol registered, with a handler
of `a` and `httpProcSlots`
copies of the resource its invocations borrow: returns an error if it returns (it serves each
request on its own goroutine). Each invocation is lent, besides one copy of `Rs`, the thread token
of the goroutine it runs on (`threadTok`), and gives both back (#85 S1, 2026-12-05,
`notes/specs-only/ledger.md`): go1.27.3 `net/http/server.go:3604` starts `go c.serve(connCtx)` for
each accepted connection, which calls the handler (`:2157`) for each request on it, one after the
other; HTTP/2 starts `go sc.runHandler(...)` for each stream (`internal/http2/server.go:2005,2255,
2290,3129`, "Run on its own goroutine"). No wait group of the server counts these goroutines (its
`listenerGroup` counts `Serve` calls, `:3210,3747`), so the forked goroutine's whole token is the
handler's while it runs, as the model's `Fork` gives a forked thread its token (`wp_fork_tok_body`).
Go check: `examples/axiomcx/servethread/`. -/
def Serve_specOf (serve : val) (H : HttpNet GF) : Prop :=
  ∀ (l h : GoInterface) (a : GoString) (Rs : IProp GF),
    ⊢ {{ httpListenerAt (GF := GF) l a (H.proto a) ∗ handlerOk H a iprop(Rs ∗ threadTok) h ∗
          [∗list] _x ∈ List.replicate httpProcSlots (), Rs }}
        (App (App (Val serve) (Val #l)) (Val #h))
      {{ (err : GoInterface), RET #err; True }}

/-- **`Serve_specOf` of a listener that another thread may close** (`httpListenerServe`): the axiom's statement
(`Serve_sharedOk`; #102 item 6, 2026-12-24). More than `Serve_specOf`, it claims that `Serve` neither panics nor gets stuck,
and calls the handler only as there, when another thread closes `l`
(a) before the call, or (b) during it, and claims it of no other use of `l`: no other thread accepts from `l`,
which relies on the seal of `netListenerServe` (`Proof/net/ListenerServe.lean`; `import all` of it bypasses the seal), and
`l` is served once.

True of go1.27.3: `Accept` on a closed listener fails with `net.ErrClosed`, which is not temporary (`net/net.go:552-565`,
`internal/poll/fd.go:27`), so `Serve` returns it (`net/http/server.go:3574-3592`); its deferred `Close` of `l`, by
`onceCloseListener` (`server.go:3550-3551, 4171-4182`), then gets an error, which `Serve` ignores; handlers it started
keep running. Tested with `-race`: a close before `Serve`, while it serves, with a handler in flight, twice, and 300 races
of two closers with `Serve` and its clients (`examples/axiomcx/httpserveclose`). The right to serve is exclusive because more than
2^20 - 1 goroutines waiting in `Accept` of one listener panic (`internal/poll/fd_mutex.go:156-159`). -/
def Serve_sharedSpecOf (serve : val) (H : HttpNet GF) : Prop :=
  ∀ (l h : GoInterface) (a : GoString) (Rs : IProp GF),
    ⊢ {{ httpListenerServe (GF := GF) l a (H.proto a) ∗ handlerOk H a iprop(Rs ∗ threadTok) h ∗
          [∗list] _x ∈ List.replicate httpProcSlots (), Rs }}
        (App (App (Val serve) (Val #l)) (Val #h))
      {{ (err : GoInterface), RET #err; True }}

/-- The statement for a listener of the server's own follows: its state goes into the invariant. -/
theorem Serve_specOf_of_shared (serve : val) (H : HttpNet GF) (h : Serve_sharedSpecOf serve H) :
    Serve_specOf serve H := by
  unfold Serve_sharedSpecOf at h
  unfold Serve_specOf
  intro l hd a Rs
  wp_start_folded as ⟨Hl, Hh, Hs⟩
  iunfold httpListenerAt at Hl
  icases Hl with ⟨Hl, #Hp⟩
  imod netListenerOpen_share ⊤ l a $$ Hl with ⟨Hl, -⟩
  wp_apply (h l hd a Rs) $$ [Hl Hh Hs] as %err -
  · iframe Hh Hs
    iunfold httpListenerServe
    iframe Hl Hp
  iapply HΦ; itrivial

/-- `Serve_specOf` of `http.Serve`'s table entry. (etcd-grove#94 N2, 2026-12-15) The triple is stated once,
in `Serve_specOf`, of any body, so that the axiom on the `opaque` body (`ServerServe_implOk`, `Axioms.lean`)
states the same triple of `Serve.impl` without a second copy of the reader-slot stock. -/
def Serve_spec (H : HttpNet GF) : Prop := Serve_specOf (@! _root_.Perennial.net.http.Serve) H

/-- **An error `errors.AsType[*http.MaxBytesError]` can walk** (persistent; #85 R4, pending
Upamanyu's approval): a tree of errors containing it, each with its typing and its `Unwrap`/`As`
methods' specs for that target (Perennial's `errors.isErrorTree`). What the lease handler asks of
the errors of its request body's limited reader (`leasehttp.leaseHandler.ServeHTTP`). -/
def mbErrTree (err : GoInterface) : IProp GF :=
  iprop(∃ S : GoInterface → Prop, ⌜S err⌝ ∗
    _root_.Perennial.errors.isErrorTree S Loc
      (go.GoType.PointerType _root_.Perennial.net.http.MaxBytesError.ty))

instance mbErrTree_persistent (err : GoInterface) : Persistent (mbErrTree (GF := GF) err) := by
  unfold mbErrTree; infer_instance

/-- **A reader keeping Go's reader contract up to its first error** (#85 hashkv3, 2026-12-05,
coordinator-E #85 7426660907): `io.readerOkOut`'s contract from the states `S r`, but a `Read`
returning an error (`io.EOF` included) leaves the state `F (r ++ ys)`, from which nothing is read.
What `http.MaxBytesReader` asks of the reader it wraps: its `Read` never calls the wrapped one again
after an error (go1.27.3 `net/http/request.go:1234-1274`: `l.err` is set to the wrapped reader's
error, or to a `*MaxBytesError`, and returned at once by every later `Read`). A request body's reader
keeps it, with `F` the body's state after `EOF` or a failure (`bodyReader_readerOkUntil`), and every
reader keeping `io.readerOkOut` keeps it with `F := S` (`readerOkUntil_of_readerOkOut`). -/
def readerOkUntil (Out : io.ReadOut) (ri : GoInterfaceOk) (S F : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) : IProp GF :=
  iprop(□ ∀ (r : List w8) (p : GoSlice) (xs : List w8),
    {{ S r ∗ p ↦* xs }}
      (App (Val #(methods ri.ty go!"Read" ri.v)) (Val #p))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        ∃ ys c : List w8, ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length ∧ Out xs ys c⌝ ∗
          p ↦* c ∗
          ((⌜err = GoInterface.nil⌝ ∗ S (r ++ ys)) ∨ (⌜err ≠ GoInterface.nil⌝ ∗ F (r ++ ys))) ∗
          io.errAt E (r ++ ys) err ∗ ⌜io.ptrTyped err⌝ }})

instance readerOkUntil_persistent (Out : io.ReadOut) (ri : GoInterfaceOk) (S F : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) : Persistent (readerOkUntil (GF := GF) Out ri S F E) := by
  unfold readerOkUntil; infer_instance

/-- A request body's `Read(p)`: some `n` bytes `ys` (into `p`'s first `n`); with no error or `EOF`,
still a prefix of the body, `EOF` only at its end; with another error, the reader is failed
(`bodyFailed`: #85 hashkv3, 2026-12-05, coordinator-E #85 7426660907; until then the reader stayed a
`bodyReader`, whose later `Read`s promise `EOF` only at the end of the body, false of Go after
`io.ErrUnexpectedEOF`: `notes/axiom-review/http-bodyread-failed.md`, `examples/axiomcx/bodyreadfail`).
(prove-http, 2026-11-20: `n` is `ys`'s length as an integer, not
negative, as `prefixReaderOk` now asks; Go's body reader returns `0 ≤ n ≤ len(p)`, `io.Reader`'s
contract.) (#85 R4, approved by Upamanyu, #85 7400889674) `n ≤ len(p)`, and the error's typing (`io.ptrTyped`)
and tree (`mbErrTree`): the errors of Go's server body readers, HTTP/1's and HTTP/2's (`io.EOF`,
`io.ErrUnexpectedEOF`, `ErrBodyReadAfterClose`, other `*errors.errorString`s, `badStringError`s,
`textproto.ProtocolError`, `*fmt.wrapError`, the connection's `*net.OpError` over an
`*os.SyscallError` and a `syscall.Errno` or `os.ErrDeadlineExceeded`, TLS's, HTTP/2's `StreamError`,
whose `As` returns `false` on a `**MaxBytesError` target), each a tree that `mbErrTree` admits
(`notes/axiom-review/http-maxbytes.md`): with it the reader keeps `readerOkUntil`
(`bodyReader_readerOkUntil`), which `MaxBytesReader_spec` takes. -/
def bodyRead_spec : Prop :=
  ∀ (rd : GoInterface) (ri : GoInterfaceOk) (R : HReq) (r : List w8) (p : GoSlice)
    (xs : List w8) (e : GoInterface),
    rd = GoInterface.ok ri →
    ⊢ {{ bodyReader (GF := GF) rd R r ∗ p ↦* xs ∗ ioEOF e }}
        (App (Val #(methods ri.ty go!"Read" ri.v)) (Val #p))
      {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
          ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length⌝ ∗
          p ↦* (ys ++ xs.drop ys.length) ∗
          ((⌜(err = GoInterface.nil ∨ err = e) ∧ r ++ ys <+: R.body ∧
              (err = e → r ++ ys = R.body)⌝ ∗ bodyReader rd R (r ++ ys)) ∨
            (⌜err ≠ GoInterface.nil ∧ err ≠ e⌝ ∗ bodyFailed rd R (r ++ ys))) ∗
          io.errAt (fun _ err' => mbErrTree err') (r ++ ys) err ∗ ⌜io.ptrTyped err⌝ }}

/-- **`http.MaxBytesReader(w, rd, n)`** (#85 R4, approved by Upamanyu, #85 7400889674; go1.27.3
`net/http/request.go:1209`) of a reader `ri` keeping Go's reader contract up to its first error
(`readerOkUntil io.scratchOut`: the bytes of `p` past `n` arbitrary, `io/io.go`, "may use all of p as
scratch space"; #85 hashkv3, 2026-12-05: until then `io.readerOkOut`, every `Read` from the state `S`,
which a request body's reader no longer keeps after a failed `Read`, `bodyFailed`)
from the state `S []`, its errors with `mbErrTree`s, with the response's header map `hs`: a reader
keeping `io.readerOkOut io.scratchOut` from its own state `S' []` (not `io.readerOk`: past its limit `Read` passes
`p[:n+1]` to the wrapped reader and returns `n`, `p[n]` holding the extra byte,
`examples/axiomcx/maxbytes`), delivering at most `sint.nat n` bytes, its errors the wrapped reader's
or a fresh `*MaxBytesError` (a leaf); its state gives back the wrapped reader's (at some point past
what it delivered, `S` or, after an error, `F`) and the header map, unchanged or with `Connection: close` set: past the limit,
`Read` calls the server writer's `requestTooLarge()` (`request.go:1269`, `server.go:566`), which sets
it if nothing was written yet (`examples/premisefix/httpconnclose`), and the connection's
`closeAfterReply`, which the response's status and bytes (`respWriter`) do not see. A reader keeping
`io.readerOk` keeps the pre's contract (`io.readerOkOut_of_readerOk`, `io.readerOkOut_mono`,
`io.keepOut_scratchOut`, `readerOkUntil_of_readerOkOut`). Reviewed: `notes/axiom-review/http-maxbytes.md` (its first form refuted,
revision 2 not), `notes/axiom-review/http-bodyread-failed.md` (the wrapped reader's contract up to its
first error). (etcd-grove#94 N2b, 2026-12-15) The returned reader is a `*maxBytesReader` (`request.go:1213`), so that
its `Read` is the one `net.http.Assumptions` pin (`maxBytesReader.Read.impl`), not any instance's choice.
(etcd-grove#94 pinB4, 2026-12-16) Proved over the translated `MaxBytesReader` and `maxBytesReader.Read`
(`MaxBytesReader.wp_proofImplOk`, until then an axiom), with `io`'s package initialization: its `EOF`'s value, a
`*errors.errorString`, is not the fresh `*MaxBytesError` the reader returns past its limit (which the post's error
predicate needs). -/
def MaxBytesReader_spec : Prop :=
  ∀ (wr : GoInterface) (ri : GoInterfaceOk) (S F : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (n : w64) (hs : List (GoString × GoString)),
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗
          readerOkUntil (GF := GF) io.scratchOut ri S F E ∗ □ (∀ r e, E r e -∗ mbErrTree e) ∗ S [] ∗
          respHdrs wr hs }}
        (App (App (App (Val (@! _root_.Perennial.net.http.MaxBytesReader)) (Val #wr))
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

/-- **A request body's `Close()`** (#85 R4, approved by Upamanyu, #85 7400889674: a handler's
`defer r.Body.Close()`) from its reader's state, at any point of the body, or after a failed `Read`
(`bodyFailed`; #85 hashkv3, 2026-12-05): an error whose `Error()`
returns. HTTP/1's (`transfer.go`'s `(*body).Close`) reads and discards at most 256 KiB of the rest
or marks the connection to close after the response, HTTP/2's (`(*requestBody).Close`) returns `nil`:
neither changes the response (`respWriter`). Reviewed: `notes/axiom-review/http-maxbytes.md`,
"Revision 3" (`examples/axiomcx/maxbytes/close_test.go`); after a failed `Read`,
`notes/axiom-review/http-bodyread-failed.md`. -/
def ReqBodyClose_spec : Prop :=
  ∀ (rd : GoInterface) (ri : GoInterfaceOk) (R : HReq) (r : List w8),
    rd = GoInterface.ok ri →
    ⊢ {{ bodyReader (GF := GF) rd R r ∨ bodyFailed rd R r }}
        (App (Val #(methods ri.ty go!"Close" ri.v)) (Val #()))
      {{ (err : GoInterface), RET #err; errStrOk err }}

/-- (D42) A streamed request body's `Read(p)`: some `n` bytes `ys` (into `p`'s first `n`), with
what has been read in `Pre`; `EOF` only at a complete stream, in `Φ`. The physical assumption of
the file header: a chunked body's bytes the server reads are a prefix of what the client's reader
yielded, and end with `EOF` only where the reader's stream did. (prove-http3, 2026-11-21) `n` is
`ys`'s length as an integer, not negative (`io.Reader`'s contract, `0 ≤ n ≤ len(p)`; until then
`ys.length = sint.nat n`, which `n = -1` met), and the error is one whose `Error()` returns
(`errStrOk`) of Go's typing (`io.ptrTyped`): what `io.ReadFull` of the body needs, and what
`ReadFull_stream_ok`, an axiom until then, claimed of the errors it returns. -/
def bodyStreamRead_spec : Prop :=
  ∀ (rd : GoInterface) (ri : GoInterfaceOk) (Pre Φ : List w8 → Prop) (r : List w8) (p : GoSlice)
    (xs : List w8) (e : GoInterface),
    rd = GoInterface.ok ri →
    ⊢ {{ bodyStream (GF := GF) rd Pre Φ r ∗ p ↦* xs ∗ ioEOF e }}
        (App (Val #(methods ri.ty go!"Read" ri.v)) (Val #p))
      {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
          ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ Pre (r ++ ys) ∧ (err = e → Φ (r ++ ys))⌝ ∗
          p ↦* (ys ++ xs.drop ys.length) ∗ bodyStream rd Pre Φ (r ++ ys) ∗ errStrOk err ∗
          ⌜_root_.Perennial.io.ptrTyped err⌝ }}

/-- (D42) `io.ReadFull(rd, p)` of a streamed request body: `len(p)` bytes, with what has been read
in `Pre`, or fewer and an error whose `Error()` returns (net/http's or `io.ErrUnexpectedEOF`): the
envelope decoder's read (`messageDecoder.decodeLimit`, over `readFullAt`). (prove-http3,
2026-11-21: with `io`'s package initialization, its `EOF` and `ErrUnexpectedEOF`; proved over
Perennial's `io.ReadFull`, `ReadFull_stream_ok`.) -/
def ReadFull_stream_spec : Prop :=
  ∀ (rd : GoInterface) (Pre Φ : List w8 → Prop) (r : List w8) (p : GoSlice) (xs : List w8),
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ bodyStream (GF := GF) rd Pre Φ r ∗ p ↦* xs }}
        (App (App (Val (@! _root_.Perennial.io.ReadFull)) (Val #rd)) (Val #p))
      {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
          ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length ∧
            (err = GoInterface.nil → ys.length = xs.length) ∧ Pre (r ++ ys)⌝ ∗
          p ↦* (ys ++ xs.drop ys.length) ∗ bodyStream rd Pre Φ (r ++ ys) ∗ errStrOk err }}

/-- `readErrOf`'s fact, raw (opaque). -/
opaque readErrOfRaw [HeapGS HasLC.hasLC GF] [go.Semantics] (rd err : GoInterface) : IProp GF

/-- **`err` was returned by a `Read` of the response body `rd`** (persistent; ttlhttp, 2026-12-05,
coordinator-E #89 7439683810): opaque, so that it means nothing by itself. A client's contract says
what such errors are (`leasehttp.doResp`: `transportErr`, the request context's cause or net/http's
own). -/
def readErrOf (rd err : GoInterface) : IProp GF := iprop(□ readErrOfRaw rd err)

instance readErrOf_persistent (rd err : GoInterface) : Persistent (readErrOf (GF := GF) rd err) := by
  unfold readErrOf; infer_instance

/-- `transportErr`'s fact, raw (opaque). -/
opaque transportErrRaw [HeapGS HasLC.hasLC GF] [go.Semantics] (ctx : GoInterfaceOk) (err : GoInterface) : IProp GF

/-- **`err` is an error net/http returned for a request whose context is `ctx`** (persistent; ttlhttp,
2026-12-05, coordinator-E #89 7439683810, 7439866161): `Client.Do`'s, or a `Read`'s of the response's
body (`readErrOf`). Opaque; what it means, which a client's law may use: every value in `err`'s error
tree (its `Unwrap`s) was allocated by the standard library (net/http and its HTTP/2, `net/url`, `net`,
`os`, `syscall`, `internal/poll`, `crypto/tls`, `crypto/x509`, `io`, `fmt`, `errors`, ...: a
`*url.Error`, a `*net.OpError`, an `*os.SyscallError`, a `syscall.Errno`, `io.ErrUnexpectedEOF`,
net/http's and HTTP/2's framing and stream errors, `errRequestCanceled`, a `*tls.CertificateVerificationError`
over an `x509.UnknownAuthorityError`, ...) or by the transport's dial and TLS callbacks (etcd's
`client/pkg/v3/transport`'s, `NewTimeoutTransport`), but for at most two foreign values: `context.Cause(ctx)`
(HTTP/1.1's, of its own `WithCancelCause` child) and `ctx.Err()` read once `ctx.Done()` is closed
(HTTP/2's, go1.27.3 `net/http/internal/http2/transport.go:443, 1227`); and the tree's `Error`, `Is` and
`Unwrap` methods return (review `notes/axiom-review/leasehttp-transporterr.md`, F1, F2: until then the
list named fewer packages and only the cause). No law is stated here:
`leasehttp.transportErr_notLeaseNotFound` is the one target a client needs (a general law waits for
per-allocation provenance of error values in Perennial, `notes/perennial-changes.md`). -/
def transportErr (ctx : GoInterfaceOk) (err : GoInterface) : IProp GF := iprop(□ transportErrRaw ctx err)

instance transportErr_persistent (ctx : GoInterfaceOk) (err : GoInterface) :
    Persistent (transportErr (GF := GF) ctx err) := by
  unfold transportErr; infer_instance

/-- A response body's `Read(p)`: some bytes, still a prefix of some `w` the handler wrote with
`□ resp R st w`. (T1 (B) of `notes/ttlhttp-plan.md`, 2026-12-05; coordinator-E #89 7439197748) With
`io.Reader`'s contract (`0 ≤ n ≤ len(p)`, `sint.Z n = ys.length ≤ xs.length`), an error whose `Error()`
returns (`errStrOk`, net/http's, `io`'s or the transport's) and a pointer if its type is one
(`io.ptrTyped`: Go's typing, what `err == io.EOF` needs to step), and **a read that returns `io.EOF`
has delivered the whole body** (for any method but `HEAD` and `CONNECT`): `□ resp R γk st (r ++ ys)`.
Go's client returns `io.EOF` only at the message body's end (RFC 9112 §6: at the `Content-Length`th byte,
after a chunked body's last chunk, or for HTTP/2 at the stream's end), `ErrUnexpectedEOF` or a stream
error on a truncated one. A body of `Serve_spec`'s server (HTTP/1.1) is chunked or has the server's own
`Content-Length`, as the handler sets neither framing key (`respNoKeys`), so `io.EOF` comes only after
`finishRequest`, at the writer's final state, after the handler returned normally; that state is one
`resp` was asked of (`respWrite_spec`, `respWriteHeader_spec` at `[]`, `Error_spec`), since a failed
`Write` returns `n = 0` and leaves the writer's previous, asked state, or follows a connection failure
that ends the body without `io.EOF`. `HEAD`: Go's server drops the body its `Write`s report written;
`CONNECT` (no spec builds one): a 2xx answer is an unframed tunnel. (http-respread-eof, 2026-12-05) The
review found the clause false while a handler could set `Content-Length` or `Transfer-Encoding` or call
`Error` with 204 or 304, now excluded (`respNoKeys`, `Error_spec`): `notes/axiom-review/http-respread-eof.md`.
Go checks: `examples/axiomcx/readallresp`'s `TestReadAllEOFWhole` (every case of its matrix on HTTP/1,
etcd's timeout transport and HTTP/2, and three commit-then-panic cases) and
`examples/axiomcx/respreadeof`'s `TestEOFAsked`, `TestSrvAnswerEOF` and `TestReadErrTypes`. -/
def respRead_spec (H : HttpNet GF) : Prop :=
  ∀ (rd : GoInterface) (ri : GoInterfaceOk) (R : HReq) (γk : GName) (st : w64) (r : List w8)
    (p : GoSlice) (xs : List w8) (eof : GoInterface),
    rd = GoInterface.ok ri →
    ⊢ {{ respReader H rd R γk st r ∗ p ↦* xs ∗ globalAddr _root_.Perennial.io.EOF ↦□ eof }}
        (App (Val #(methods ri.ty go!"Read" ri.v)) (Val #p))
      {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
          ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length⌝ ∗
          (□ ∃ w, ⌜r ++ ys <+: w⌝ ∗ (H.proto R.host).resp R γk st w) ∗
          p ↦* (ys ++ xs.drop ys.length) ∗ respReader H rd R γk st (r ++ ys) ∗
          errStrOk err ∗ readErrOf rd err ∗ ⌜io.ptrTyped err⌝ ∗
          (⌜err = eof ∧ R.meth ≠ go!"HEAD" ∧ R.meth ≠ go!"CONNECT"⌝ →
            □ (H.proto R.host).resp R γk st (r ++ ys)) }}

/-- `ResponseWriter.Write(b)`: needs the protocol of what has then been written; writes the first
`n` bytes, all of them unless it fails (`io.Writer`'s contract: an error if `n < len(b)`; 2026-10-23,
stage 5b: until then all of `b` was recorded, whatever `n`), with an error whose `Error()` returns
(net/http's, `errStrOk`). -/
def respWrite_spec (H : HttpNet GF) : Prop :=
  ∀ (wr : GoInterface) (wi : GoInterfaceOk) (a : GoString) (R : HReq) (γk : GName)
    (st : Option w64) (w : List w8) (b : GoSlice) (bs : List w8) (dq : DFrac),
    wr = GoInterface.ok wi →
    ⊢ {{ respWriter H wr a R γk st w ∗ b ↦*{dq} bs ∗
          □ (H.proto a).resp R γk (st.getD (W64 200)) (w ++ bs) ∗ hdrsReady H wr a R st }}
        (App (Val #(methods wi.ty go!"Write" wi.v)) (Val #b))
      {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
          ∃ k : Nat, b ↦*{dq} bs ∗ respWriter H wr a R γk (some (st.getD (W64 200))) (w ++ bs.take k) ∗
          ⌜sint.Z n = k ∧ k ≤ bs.length ∧ (err = GoInterface.nil → k = bs.length)⌝ ∗ errStrOk err }}

/-- `ResponseWriter.WriteHeader(st)` before any write: sets the status, which needs the protocol
of the (still empty) response with it. (Stage 4e) A final status, `200` to `999`: Go panics
outside `100`-`999` (`checkWriteHeaderCode`) and does not set an informational `1xx` one. -/
def respWriteHeader_spec (H : HttpNet GF) : Prop :=
  ∀ (wr : GoInterface) (wi : GoInterfaceOk) (a : GoString) (R : HReq) (γk : GName) (st : w64),
    wr = GoInterface.ok wi →
    ⊢ {{ respWriter H wr a R γk none [] ∗ □ (H.proto a).resp R γk st [] ∗
          ⌜200 ≤ sint.Z st ∧ sint.Z st ≤ 999⌝ ∗ hdrsReady H wr a R none }}
        (App (Val #(methods wi.ty go!"WriteHeader" wi.v)) (Val #st))
      {{ RET #(); respWriter H wr a R γk (some st) [] }}

/-- `http.NewRequest(method, url, body)`, with a body reader holding `bs` and a URL naming `host`
and `path` (`urlOf`, the URL `url.URL{Scheme: "http", Host: host, Path: path}.String()` gives, as
rafthttp builds them): a request of method, host, path and body, no headers. (2026-10-23, stage 4d)
No error for `GET` or `POST`: `NewRequest` fails only on an invalid method or a URL that does not
parse, and the string of a grammar host and a path parses back to that host and path (`urlHostOk`, stage 4e; a
grammar since hNS H7 N5, `examples/premisefix/httphost`). The host is the request's `Host` only: which listener it
reaches is the client's (`ClientGet_spec`, `httpProtoAt`), not this triple's. (2026-10-24,
D42) Of a fixed or a streamed body `K` (`bodyHas`): a streamed body's stream moves into the
request (`reqStream`); Go keeps a reader that is not a `*bytes.Buffer`, `*bytes.Reader` or
`*strings.Reader` as the body, of unknown length, which its client sends chunked. (premise-fixes-4,
2026-11-10, the round-2 premise attack's `http-reqAt-path-not-slash`) Of a path starting with `/`:
Go sends `""` as `/` and `"a"` as `/a`, where `reqAt` gives the server the client's path
(`examples/premisefix/httppath`). (lease 7(b) Phase B, 2026-12-19, coordinator-E #92 7856373158) The URL may also be the literal
`"http://" ++ host ++ "/leases"`, as `EtcdServer.LeaseRenew` builds it by concatenation (`url + leasehttp.LeasePrefix`,
the one caller needing it: `leasehttp.RenewHTTP`); the narrowest form, E's choice (a general plain path was false:
`url.Parse` refuses a control byte, codex-1 #92 7856345528). `url.Parse` of it keeps `Host = host` and `Path = "/leases"`
(`examples/premisefix/httphost`'s `keeps`, every grammar host, `GET` and `POST`; `TestLiteralPathBytes` for printable
bytes, `TestLiteralPathControlFails` for the control bytes and 127, which make it fail). (#99 gate, 2026-12-19,
#99 7874298880) Also the literal `"http://" ++ host ++ "/members/hashkv"`, as `corrupt.go`'s `HashByRev` builds it
(`url + PeerHashKVPath`), the only other caller; the same evidence (`/members/hashkv` is in `httphost`'s `paths`).
(2026-12-28) Also the literal `"http://" ++ host ++ "/leases/internal"`, as `EtcdServer.leaseTimeToLive` builds it
(`url + leasehttp.LeaseInternalPrefix`, the caller of `leasehttp.TimeToLiveHTTP`); the same evidence
(`/leases/internal` is in `httphost`'s `paths`, whose literal is checked for `GET` and `POST`). -/
def NewRequest_spec : Prop :=
  ∀ (meth u : GoString) (body : GoInterface) (K : Body) (host path : GoString),
    (u = urlOf host path ∨ (u = go!"http://" ++ host ++ path ∧ (path = go!"/leases" ∨ path = go!"/leases/internal" ∨ path = go!"/members/hashkv"))) →
    urlHostOk host → path.head? = some (W8 47) →
    (meth = go!"POST" ∨ meth = go!"GET") →
    ⊢ {{ bodyHas (GF := GF) body K }}
        (App (App (App (Val (@! _root_.Perennial.net.http.NewRequest)) (Val #meth)) (Val #u))
          (Val #body))
      {{ (r : Loc), RET (PairV #r #GoInterface.nil);
          reqOwn r ⟨meth, host, path, [], K.bytes⟩ ∗ reqStream r K }}

/-- `hm.Set(k, v)` (`http.Header`'s, a method of the map type) on a header map being built.
(prove-http3, 2026-11-21: with net/http's package initialization, which net/textproto's interned
keys need, `textproto.commonHeaderOnce`; proved, `Proof/net/http/Proved.lean`, as the four header
specs below.) -/
def HeaderSet_spec : Prop :=
  ∀ (hm : Loc) (hs : List (GoString × GoString)) (k v : GoString),
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗ hdrOwn hm hs }}
        (App (App (Val (hm @!! _root_.Perennial.net.http.Header.ty @!! go!"Set")) (Val #k))
          (Val #v))
      {{ RET #(); hdrOwn hm (hdrSet hs k v) }}

/-- `hm.Get(k)` on a received request's header map. -/
def HeaderGet_spec : Prop :=
  ∀ (hm : Loc) (hs : List (GoString × GoString)) (k : GoString),
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗ hdrAt hm hs }}
        (App (Val (hm @!! _root_.Perennial.net.http.Header.ty @!! go!"Get")) (Val #k))
      {{ RET #(hdrGet hs k); True }}

/-- `w.Header()` of a response writer before its commit: its header map, lent to be `Set` (2026-10-23,
rafthttp stage 5e: the headers it holds, which the commit needs of the protocol; until then a
map the handler set freely, unconstrained for the client). -/
def RespHeader_spec : Prop :=
  ∀ (wr : GoInterface) (wi : GoInterfaceOk) (hs : List (GoString × GoString)),
    wr = GoInterface.ok wi →
    ⊢ {{ respHdrs (GF := GF) wr hs }}
        (App (Val #(methods wi.ty go!"Header" wi.v)) (Val #()))
      {{ (hm : Loc), RET #hm; hdrOwn hm hs ∗ (∀ hs', hdrOwn hm hs' -∗ respHdrs wr hs') }}

/-- **A reader of the bytes `B`** (persistent, D38b): its `Read` from a state `Src r` (`r` read so
far; `io.EOF`'s value `e`) reads `ys`; with no error or `EOF` (`e`), still a prefix of `B`, `EOF` only
once `r ++ ys = B`, and the state `Src (r ++ ys)`; with another error, the failed state `Fail (r ++ ys)`,
from which nothing is read (#85 hashkv3, 2026-12-05, coordinator-E #85 7426660907: until then the
state stayed `Src`, as a request body's did, `bodyFailed`) -- the
`io.Reader` contract of a request body (`bodyRead_spec`) and of any reader wrapping one.
(prove-http, 2026-11-20) The count `n` is the length of `ys`, so not negative: until then
`ys.length = sint.nat n`, which a `Read` returning `-1, nil` met (`sint.nat` of a negative is `0`),
and `io.ReadAll` of such a reader panics (`b[:len(b)+n]`, slice bounds out of range [:-1]):
`ReadAll_spec` was false (`notes/axiom-review/http-readall-negread.md`,
`examples/premisefix/negread`). -/
def prefixReaderOk (rd : GoInterface) (Src Fail : List w8 → IProp GF) (B : List w8)
    (e : GoInterface) : IProp GF :=
  iprop(∃ ri : GoInterfaceOk, ⌜rd = GoInterface.ok ri⌝ ∗
    □ (∀ (r : List w8) (p : GoSlice) (xs : List w8),
      {{ Src r ∗ p ↦* xs ∗ ioEOF e }}
        (App (Val #(methods ri.ty go!"Read" ri.v)) (Val #p))
      {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
          ∃ ys : List w8, ⌜sint.Z n = ys.length⌝ ∗ p ↦* (ys ++ xs.drop ys.length) ∗
          ((⌜(err = GoInterface.nil ∨ err = e) ∧ r ++ ys <+: B ∧ (err = e → r ++ ys = B)⌝ ∗
              Src (r ++ ys)) ∨
            (⌜err ≠ GoInterface.nil ∧ err ≠ e⌝ ∗ Fail (r ++ ys))) }}))

instance prefixReaderOk_persistent (rd : GoInterface) (Src Fail : List w8 → IProp GF) (B : List w8)
    (e : GoInterface) : Persistent (prefixReaderOk rd Src Fail B e) := by
  unfold prefixReaderOk; infer_instance

/-- `io.ReadAll(rd)` of a reader of `B` (D38b: over any reader keeping the prefix contract, a
request body's or a wrapper's): the whole of `B` and the reader's state at `B`, or an error and the
reader's failed state at what its last `Read` left (#85 hashkv3, 2026-12-04, coordinator-E #85
7426055636: until then the state was consumed, so a handler could not close the body it read,
`hashKVHandler`'s `defer r.Body.Close()`; `notes/axiom-review/http-readall-src.md`; 2026-12-05,
coordinator-E #85 7426660907: on an error the failed state `Fail`, not `Src`,
`notes/axiom-review/http-bodyread-failed.md`). (2026-12-23, #91) `io` is initialized: the body compares the error with
`io.EOF`. Not asked: a bound on `B`, which no caller has (`notes/axiom-review/translated-bodies.md`, F8). -/
def ReadAll_spec : Prop :=
  ∀ (rd : GoInterface) (Src Fail : List w8 → IProp GF) (B : List w8) (e : GoInterface),
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ prefixReaderOk rd Src Fail B e ∗ Src [] ∗ ioEOF e }}
        (App (Val (@! _root_.Perennial.io.ReadAll)) (Val #rd))
      {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
          (⌜err ≠ GoInterface.nil⌝ ∗ ∃ ys, Fail ys) ∨ (⌜err = GoInterface.nil⌝ ∗ sl ↦* B ∗ Src B) }}

/-- `io.ReadFull(rd, p)` of a response body: `len(p)` bytes, still a prefix of what the handler
wrote, or fewer and an error (2026-10-23, stage 5c: the bound stated, and the error's `Error()`
returns, net/http's or `io.ErrUnexpectedEOF`). (#94 pinB r1, 2026-12-16: proved over Perennial's `io.ReadFull` and
`respRead_spec`, `ReadFull_resp_ok`; until then an axiom. With `io`'s package initialization (its `EOF` and
`ErrUnexpectedEOF`), a non-`nil` body (`respAt`'s; `ReadFull` of a `nil` reader panics at its first `Read`) and what
has been read already a prefix of an answer (`RoundTrip`'s `□ ∃ w, resp R γk st w` at `[]`, the post's after): a
`ReadFull` of an empty `p` reads nothing, so only the premise gives the post's prefix fact there.) -/
def ReadFull_resp_spec (H : HttpNet GF) : Prop :=
  ∀ (rd : GoInterface) (R : HReq) (γk : GName) (st : w64) (r : List w8) (p : GoSlice)
    (xs : List w8),
    rd ≠ GoInterface.nil →
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ respReader H rd R γk st r ∗
          (□ ∃ w, ⌜r <+: w⌝ ∗ (H.proto R.host).resp R γk st w) ∗ p ↦* xs }}
        (App (App (Val (@! _root_.Perennial.io.ReadFull)) (Val #rd)) (Val #p))
      {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
          ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length ∧
            (err = GoInterface.nil → ys.length = xs.length)⌝ ∗
          (□ ∃ w, ⌜r ++ ys <+: w⌝ ∗ (H.proto R.host).resp R γk st w) ∗
          p ↦* (ys ++ xs.drop ys.length) ∗ respReader H rd R γk st (r ++ ys) ∗ errStrOk err }}

/-- `w.(http.Flusher).Flush()` on a response writer: returns (it matters for latency, not for
safety). (http-boundary-fix, independent review, 2026-11-14) After the commit only (`st` set): on
an uncommitted writer Go's `Flush` commits status `200` and the headers, after which a
`WriteHeader` is ignored, which the writer's `none` would not say. -/
def Flush_spec (H : HttpNet GF) : Prop :=
  ∀ (wr : GoInterface) (wi : GoInterfaceOk) (a : GoString) (R : HReq) (γk : GName)
    (st : Option w64) (w : List w8),
    wr = GoInterface.ok wi → st.isSome →
    ⊢ {{ respWriter H wr a R γk st w }}
        (App (Val #(methods wi.ty go!"Flush" wi.v)) (Val #()))
      {{ RET #(); respWriter H wr a R γk st w }}

/-- `http.Error(w, msg, code)` before any write: the status `code`, the body `msg` and a newline.
(Stage 4e) A final status, as `WriteHeader`'s (`respWriteHeader_spec`), which it calls.
(http-respread-eof, 2026-12-05) Not 204 or 304: Go's `Error` writes the message with `fmt.Fprintln`,
whose `Write` returns `0, ErrBodyNotAllowed` there, and the client reads an empty body and `io.EOF`
at a state `resp` was not asked of (`examples/axiomcx/respreadeof`). -/
def Error_spec (H : HttpNet GF) : Prop :=
  ∀ (wr : GoInterface) (a : GoString) (R : HReq) (γk : GName) (msg : GoString) (code : w64),
    ⊢ {{ respWriter H wr a R γk none [] ∗ □ (H.proto a).resp R γk code (msg ++ [W8 10]) ∗
          ⌜200 ≤ sint.Z code ∧ sint.Z code ≤ 999 ∧ sint.Z code ≠ 204 ∧ sint.Z code ≠ 304⌝ ∗
          hdrsReady H wr a R none }}
        (App (App (App (Val (@! _root_.Perennial.net.http.Error)) (Val #wr)) (Val #msg))
          (Val #code))
      {{ RET #(); respWriter H wr a R γk (some code) (msg ++ [W8 10]) }}

/-! ### The pipeline's client side (rafthttp stage 4d) -/

/-- `bytes.NewBuffer(b)` (`bytes`, names-only): a reader holding `b`'s bytes, which it takes. -/
def NewBuffer_spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8),
    ⊢ {{ (b ↦* bs : IProp GF) }}
        (App (Val (@! _root_.Perennial.bytes.NewBuffer)) (Val #b))
      {{ (rd : Loc), RET #rd;
          readerHas (interface.mkOk (go.GoType.PointerType _root_.Perennial.bytes.Buffer.ty) #rd) bs }}

/-- `r.WithContext(ctx)` of a request being built: a shallow copy, the same request (for a
non-`nil` context); (D42) its body too (a streamed body's stream, `reqStream`). (k8s 7f-4,
Addendum T-i) The copy's context is `ctx` (`reqCtx`), which `RoundTrip` needs a fact of
(`roundTripperOk`, `reqCtxBg`); `WithContext` itself only stores it. -/
def WithContext_spec : Prop :=
  ∀ (r : Loc) (R : HReq) (K : Body) (ctx : GoInterfaceOk),
    ⊢ {{ reqOwn (GF := GF) r R ∗ reqStream r K }}
        (App (Val (r @!! go.GoType.PointerType _root_.Perennial.net.http.Request.ty @!! go!"WithContext"))
          (Val #(GoInterface.ok ctx)))
      {{ (r' : Loc), RET #r'; reqOwn r' R ∗ reqStream r' K ∗ reqCtx r' ctx }}

/-- `io.ReadAll(rd)` of a response body: the bytes `bs` read, with or without an error, and (#85 D1,
2026-12-04) the fact that they are a prefix of some `w` the handler wrote with `□ resp R γk st w`,
which `respRead_spec` and `ReadFull_resp_spec` state of each read (`io.ReadAll` appends what each
`Read` returns; until then the post said nothing of `bs`: `notes/specs-only/ledger.md`,
`notes/axiom-review/http-readall-prefix.md`, `examples/axiomcx/readallresp`). -/
def ReadAll_resp_spec (H : HttpNet GF) : Prop :=
  ∀ (rd : GoInterface) (R : HReq) (γk : GName) (st : w64),
    ⊢ {{ respReader H rd R γk st [] }}
        (App (Val (@! _root_.Perennial.io.ReadAll)) (Val #rd))
      {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
          ∃ bs : List w8, sl ↦* bs ∗ respReader H rd R γk st bs ∗ errStrOk err ∗
            □ ∃ w, ⌜bs <+: w⌝ ∗ (H.proto R.host).resp R γk st w }}

/-- **A response body read without a guarantee** (persistent; 2026-10-24, rafthttp stage 7d): its
reads, from any goroutine, return any bytes. Two goroutines reading one body (the snapshot sender's
`io.ReadAll` and its timer's `GracefulClose`, which drains the body after a timeout) may each take
bytes the other would have read, so neither read is a prefix of what the handler wrote; Go's
response body serializes its reads, so they are safe. What a reader of the body becomes by giving
up its guarantee (`respReadAny_of_spec`). -/
def respReadAny (rd : GoInterface) : IProp GF := iprop(□ respReadAnyRaw rd)

instance respReadAny_persistent (rd : GoInterface) : Persistent (respReadAny (GF := GF) rd) := by
  unfold respReadAny; infer_instance

/-- On all client bodies except noBody, io.Copy drains through the
discard pool. noBody implements WriteTo and returns without reading. -/
def respDrain (rd : GoInterface) : IProp GF :=
  iprop(□ ∀ ri : GoInterfaceOk,
    ⌜rd = GoInterface.ok ri⌝ -∗
    ⌜ri.ty = _root_.Perennial.net.http.noBody.ty →
        ri.v = #_root_.Perennial.net.http.noBody.mk⌝ ∗
    (⌜ri.ty ≠ _root_.Perennial.net.http.noBody.ty⌝ -∗ _root_.Perennial.io.drainReader ri))

instance respDrain_persistent (rd : GoInterface) :
    Persistent (respDrain (GF := GF) rd) := by
  unfold respDrain; infer_instance

/-- **A response body's reader gives up its guarantee** (stage 7d): its reads from then on are
untracked, and can also be drained through io.Discard. -/
def respReadAny_of_spec (H : HttpNet GF) : Prop :=
  ∀ (rd : GoInterface) (R : HReq) (γk : GName) (st : w64) (r : List w8),
    respReader H rd R γk st r ⊢ |==> (respReadAny rd ∗ respDrain rd)

/-- `io.ReadAll(rd)` of a response body read without a guarantee (stage 7d): some bytes and an
error whose `Error()` returns. (2026-12-23, #91) `io` is initialized, as in `ReadAll_spec`. -/
def ReadAll_any_spec : Prop :=
  ∀ (rd : GoInterface),
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ respReadAny (GF := GF) rd }}
        (App (Val (@! _root_.Perennial.io.ReadAll)) (Val #rd))
      {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
          ∃ bs : List w8, sl ↦* bs ∗ errStrOk err ∗ netErr err }}

/-- A response body's `Close()` with its closer right, from any goroutine, any number of times:
some error, whose `Error()` returns. -/
def RespCloseAny_spec : Prop :=
  ∀ (rd : GoInterface) (ri : GoInterfaceOk),
    rd = GoInterface.ok ri →
    ⊢ {{ respCloser (GF := GF) rd }}
        (App (Val #(methods ri.ty go!"Close" ri.v)) (Val #()))
      {{ (err : GoInterface), RET #err; errStrOk err }}

/-- (`rafthttp.Transport.Stop`'s; stage 6c) `tr.CloseIdleConnections()` of a transport etcd built (`transportOk tr`,
which a `roundTripperOk` round tripper of dynamic type `*http.Transport` gives): it returns. Go's
`CloseIdleConnections` (go1.27.3 `net/http/transport.go:949-969`) is safe concurrently with requests.
(etcd-grove#94 pinH, 2026-12-16, coordinator-E 7782600396) Until then of any `ti` of type `*http.Transport` with
`roundTripperOk H (ok ti)`, concluding `∃ tr, ti.v = #tr`: false (it proves `False`: `roundTripperOk` holds vacuously
at a network none of whose requests is sendable, of any value, `PanicV #()` included; and of `#null`, whose
`CloseIdleConnections` panics, `transport.go:950`). -/
def CloseIdleConnections_spec : Prop :=
  ∀ tr : Loc,
    ⊢ transportOk (GF := GF) tr -∗
      {{ True }}
        (App (Val (tr @!! go.GoType.PointerType _root_.Perennial.net.http.Transport.ty @!!
          go!"CloseIdleConnections")) (Val #()))
      {{ RET #(); True }}

/-- A response body's `Close()`: some error. -/
def RespClose_spec (H : HttpNet GF) : Prop :=
  ∀ (rd : GoInterface) (ri : GoInterfaceOk) (R : HReq) (γk : GName) (st : w64) (r : List w8),
    rd = GoInterface.ok ri →
    ⊢ {{ respReader H rd R γk st r }}
        (App (Val #(methods ri.ty go!"Close" ri.v)) (Val #()))
      {{ (err : GoInterface), RET #err; True }}

/-! ### Routing (`http.ServeMux`) -/

/-- A pattern matches a path (Go's `ServeMux` for plain path patterns, as rafthttp registers):
a pattern ending in `/` matches its subtree, any other only itself. -/
def patMatches (pat path : GoString) : Bool :=
  if pat.getLast? = some (W8 47) then pat.isPrefixOf path else pat == path

/-- The pattern a path is routed to: the longest registered pattern that matches it. -/
def route (pats : List GoString) (path : GoString) : Option GoString :=
  (pats.filter (fun p => patMatches p path)).foldl
    (fun best p => match best with
      | none => some p
      | some b => if b.length < p.length then some p else some b) none

/-- The segments of a path in `ServeMux`'s clean form: none `.` or `..`, none empty but the last
(premise-fixes-4). -/
def cleanSegs : List GoString → Bool
  | [] => true
  | [s] => s != [W8 46] && s != [W8 46, W8 46]
  | s :: rest => s != [] && s != [W8 46] && s != [W8 46, W8 46] && cleanSegs rest

/-- **A path `ServeMux` does not redirect to a cleaned one** (Go's `cleanPath p = p`, `server.go`;
premise-fixes-4): starting with `/`, with no empty, `.` or `..` segment but an empty last one (a
trailing `/`). -/
def cleanPath (p : GoString) : Bool :=
  p.head? == some (W8 47) && cleanSegs ((p.drop 1).splitOn (W8 47))

/-- **`ServeMux`'s trailing-slash redirect** (`matchOrRedirect`; premise-fixes-4): `p` lacks a
trailing `/`, is no pattern, and `p ++ "/"` is one. -/
def slashRedir (pats : List GoString) (p : GoString) : Bool :=
  p.getLast? != some (W8 47) && !pats.contains p && pats.contains (p ++ [W8 47])

/-- **The pattern whose handler `ServeMux` runs for `R`** (premise-fixes-4, the round-2 premise
attack's `http-mux-redirect-307`): none for a request it redirects with `307` (the trailing slash,
`slashRedir`, or a path not clean but for `CONNECT`, whose path Go does not clean), else `route`
(`examples/premisefix/httpmux` checks it of Go). -/
def muxRoute (pats : List GoString) (R : HReq) : Option GoString :=
  if slashRedir pats R.path || (R.meth != go!"CONNECT" && !cleanPath R.path) then none
  else route pats R.path

/-- **Go's `ServeMux` redirects `R`** (`findHandler`; #99 gate, 2026-12-19, #99 7876579717): the trailing-slash
redirect, or an unclean path, not CONNECT. -/
def muxRedirects (pats : List GoString) (R : HReq) : Bool :=
  slashRedir pats R.path || (R.meth != go!"CONNECT" && !cleanPath R.path)

/-- `muxRoute` routes as `route` when it routes. -/
theorem route_of_muxRoute {pats : List GoString} {R : HReq} {pat : GoString}
    (h : muxRoute pats R = some pat) : route pats R.path = some pat := by
  unfold muxRoute at h
  split at h
  · cases h
  · exact h

/-- **The body of the mux's `404`** (#84 O-2, 2026-12-04): `http.NotFound`, which `ServeMux` runs for a path no
pattern matches, is `Error(w, "404 page not found", 404)`, which writes the message with `fmt.Fprintln`
(go1.27.3 `net/http/server.go`; `examples/premisefix/httpmux`). -/
def notFoundBody : GoString := go!"404 page not found\n"

/-- **A body of the mux's `307`** (#84 O-2, 2026-12-04): `http.Redirect` writes a body only for a `GET` (with no
`Content-Type` set, as the mux's), `"<a href=\"" + htmlEscape(url) + "\">" + StatusText(code) + "</a>.\n"` with
`fmt.Fprintln`, and nothing otherwise (go1.27.3 `net/http/server.go`; `examples/premisefix/httpmux`). -/
def muxRedirBody (w : List w8) : Prop := w = [] ∨ go!"<a href=\"" <+: w

/-- **A mux being built** at `m` (exclusive): its registrations so far. -/
opaque muxOwn [HeapGS HasLC.hasLC GF] [go.Semantics] (m : Loc) (regs : List (GoString × GoInterface)) : IProp GF

/-- `http.NewServeMux()`: an empty mux. -/
def NewServeMux_spec : Prop :=
  ⊢ {{ (True : IProp GF) }}
      (App (Val (@! _root_.Perennial.net.http.NewServeMux)) (Val #()))
    {{ (m : Loc), RET #m; muxOwn m [] }}

/-- **A literal path pattern** of `ServeMux` (sweep repairs 1, B3): non-empty, starting with `/`,
without a space or tab (no method), `{` (no wildcard) or `%` (no escape: `parsePattern` unescapes
literal segments, so `/%61` and `/a` conflict) or `//` (no empty segment). Go's `parsePattern` accepts it
as a pattern of literal segments, which the string determines; so two distinct ones never conflict (a literal
pattern is either disjoint from another or more specific), under the 1.22 mux and under
`GODEBUG=httpmuxgo121=1` (exact map keys). (2026-12-20, coordinator-E, #99 7895916823: until then an
empty segment was admitted, which Go's 1.22 mux matches as a wildcard segment, so `route`/`muxRoute` were
wrong of it: with `["//"]` Go routes `GET /a/` to it where `muxRoute` routes nothing, with `["//", "/"]`
`GET /a` gets a `307` where `muxRoute` says `"/"`; `notes/axiom-review/http-handle.md`, "Empty segments".) -/
def litPathPat (pat : GoString) : Prop :=
  pat.head? = some (W8 47) ∧ (∀ c ∈ pat, c ≠ W8 32 ∧ c ≠ W8 9 ∧ c ≠ W8 123 ∧ c ≠ W8 37) ∧
    ¬ ([W8 47, W8 47] : List w8) <:+: pat

/-- **A handler `Handle` accepts** (sweep repairs 1, B3): not `nil`, and if a `HandlerFunc`, one of a
non-nil function (`register` refuses a `HandlerFunc`'s `nil` value, `server.go`; `HandleFunc_spec`'s
`f ≠ func.nil`). (#102 item 9, 2026-12-22: until then no `HandlerFunc` at all; etcd's `HandleHealth` registers
its handlers so.) -/
def handlerRegOk (h : GoInterface) : Prop :=
  ∃ hi : GoInterfaceOk, h = GoInterface.ok hi ∧
    (hi.ty = _root_.Perennial.net.http.HandlerFunc.ty → ∃ f : GoFunc, f ≠ func.nil ∧ hi.v = #f)

/-- A pointer handler is one `Handle` accepts. -/
theorem handlerRegOk_ptr (t : go.GoType) (l : Loc) :
    handlerRegOk (interface.mkOk (go.GoType.PointerType t) #l) := by
  refine ⟨_, rfl, ?_⟩
  unfold _root_.Perennial.net.http.HandlerFunc.ty
  intro h; cases h

/-- A `HandlerFunc` of a non-nil function is one `Handle` accepts. -/
theorem handlerRegOk_func (f : GoFunc) (hf : f ≠ func.nil) :
    handlerRegOk (interface.mkOk _root_.Perennial.net.http.HandlerFunc.ty #f) :=
  ⟨_, rfl, fun _ => ⟨f, hf, rfl⟩⟩

/-- `m.Handle(pat, h)`: the registration appended, for a literal path pattern not yet registered
and a handler `Handle` accepts. (Sweep repairs 1, B3, 2026-11-08: until then any pattern and
handler; Go's `register` panics on an empty, unparsable or conflicting pattern and on a nil handler,
`notes/axiom-review/http-handle.md`. The mux holds only patterns this spec admitted, `muxOwn` being
opaque and made only by `NewServeMux_spec`, so a distinct literal one does not conflict.) -/
def Handle_spec : Prop :=
  ∀ (m : Loc) (regs : List (GoString × GoInterface)) (pat : GoString) (h : GoInterface),
    ⊢ {{ muxOwn (GF := GF) m regs ∗ ⌜litPathPat pat ∧ handlerRegOk h ∧ pat ∉ regs.map Prod.fst⌝ }}
        (App (App (Val (m @!! go.GoType.PointerType _root_.Perennial.net.http.ServeMux.ty @!!
          go!"Handle")) (Val #pat)) (Val #h))
      {{ RET #(); muxOwn m (regs ++ [(pat, h)]) }}

/-- **The run's `httpmuxgo121` GODEBUG setting, as net/http's initializer reads it** (#85,
approved by Upamanyu, #85 7401319480): its text, without the `#`-pattern of `internal/bisect` a
setting may carry. Go's runtime hands `internal/godebug` the process's `GODEBUG` environment
variable and the binary's default GODEBUG (set by the go command from `go.mod`'s `go` and `godebug`
lines and the main package's `//go:debug` directives: `httpmuxgo121=0` for a main module at `go 1.22`
or later, `=1` before); the last `httpmuxgo121=` entry of the variable takes precedence over the
default (`godebug.update`). net/http reads it once, in its `init`
(`use121 = godebug.New("httpmuxgo121").Value() == "1"`), and its `ServeMux` then uses Go 1.21's
matcher (`servemux121.go`: 1.21 routing, `301` redirects) when it is `"1"`, Go 1.22's otherwise.

It is not read off the model's `state.env`: the value also depends on the binary's default GODEBUG,
which no environment variable holds, and an `os.Setenv("GODEBUG", ...)` in a package initialized
before net/http could change what the read returns. So the value is opaque: nothing is known or
proved about it, and a theorem about a program holds for every value it could be. A theorem that
needs a particular value takes it as a hypothesis (`mux_handlerOk_spec`, `HandleFunc_spec`: not
`"1"`), as Perennial's `crypto.fips140.godebugFips140` for the `fips140` setting. The `Net/` part's
`Net/TrustedCode/net/http.lean` declares the same setting under the same name (with its premise
`GodebugHttpmuxgo121Not1`); the two trees cannot share it (nothing outside `Net/` imports it). -/
opaque _root_.Perennial.net.http.godebugHttpmuxgo121 : GoString

/-- `m.HandleFunc(pat, f)` (#85 R4, approved by Upamanyu, #85 7400889674): the registration of
`HandlerFunc(f)` appended, for a non-nil function and a literal path pattern not yet registered.
Go 1.27 (`server.go:2947`): `mux.register(pattern, HandlerFunc(handler))`, or under
`GODEBUG=httpmuxgo121=1` `mux121.handleFunc`, which panics on a nil function and otherwise registers
`HandlerFunc(handler)` the same way (`servemux121.go:96`). `register` panics on a nil `HandlerFunc`
(`f ≠ func.nil`: the model's `f == nil` is `f = func.nil`, `go_op_go_equals_func_nil_l`) and on an
empty, unparsable or conflicting pattern, none of which a literal path pattern not yet registered is
(`Handle_spec`'s argument). The entry's `ServeHTTP` is the translated `HandlerFunc.ServeHTTP`
(`f(w, r)`), so `mux_handlerOk_spec`'s premise on it is a WP of running `f`
(`notes/axiom-review/http-handlefunc.md`; `examples/axiomcx/httphandlefunc`, both mux modes).
(#85, approved by Upamanyu, #85 7401319480: for a run whose `httpmuxgo121` GODEBUG setting is not
`"1"`, `godebugHttpmuxgo121`: the 1.21 mux is not what the other specs on `muxOwn` describe.) -/
def HandleFunc_spec : Prop :=
  _root_.Perennial.net.http.godebugHttpmuxgo121 ≠ go!"1" →
  ∀ (m : Loc) (regs : List (GoString × GoInterface)) (pat : GoString) (f : GoFunc),
    ⊢ {{ muxOwn (GF := GF) m regs ∗ ⌜litPathPat pat ∧ f ≠ func.nil ∧ pat ∉ regs.map Prod.fst⌝ }}
        (App (App (Val (m @!! go.GoType.PointerType _root_.Perennial.net.http.ServeMux.ty @!!
          go!"HandleFunc")) (Val #pat)) (Val #f))
      {{ RET #(); muxOwn m (regs ++ [(pat, interface.mkOk _root_.Perennial.net.http.HandlerFunc.ty #f)]) }}

/-- **A handler of `a` for the requests routed to `pat`** (persistent): as `handlerOk`, for the
requests `ServeMux` sends to `pat` (`muxRoute`; until premise-fixes-4, those whose path `route`
sends there, which ran the handler for a path Go redirects). -/
def handlerFor (H : HttpNet GF) (a : GoString) (Rs : IProp GF) (pats : List GoString)
    (pat : GoString) (h : GoInterface) : IProp GF :=
  iprop(∃ hi : GoInterfaceOk, ⌜h = GoInterface.ok hi⌝ ∗
    □ (∀ (wi : GoInterfaceOk) (r : Loc) (R : HReq) (γk : GName) (rd : GoInterface),
      reqAt r R rd -∗ ⌜R.host = a ∧ muxRoute pats R = some pat⌝ -∗ □ (H.proto a).req R γk -∗
        reqTicketOnce R γk -∗ reqBody H a R γk rd -∗ respWriter H (GoInterface.ok wi) a R γk none [] -∗
        respHdrs (GoInterface.ok wi) [] -∗
        ⌜go.typeSetContains wi.ty _root_.Perennial.net.http.Flusher.ty = true⌝ -∗ Rs -∗
        WP (App (App (Val #(methods hi.ty go!"ServeHTTP" hi.v)) (Val #(GoInterface.ok wi)))
          (Val #r)) {{ v, Rs ∗ handlerDone H (GoInterface.ok wi) a R γk v }}))

/-- **A built mux is a handler of `a`** (the mux's dispatch, stated as what its `ServeHTTP` does):
each registered handler handles what is routed to it; a request routed nowhere (or redirected,
for a path not in `ServeMux`'s clean form or the trailing-slash redirect: `muxRoute`) gets the mux's
own `404`/`307` response, which the protocol must allow (2026-10-23, rafthttp stage 6c: of those two
statuses only, was of any). (premise-fixes-4, 2026-11-10, the round-2 premise attack's
`http-mux-redirect-307`: until then `301` and `route`; Go 1.27 redirects with `307`, and runs no
handler for a redirected path, `examples/premisefix/httpmux`.) (#84 O-2, 2026-12-04: the protocol must allow
them at the bodies Go's mux writes, `notFoundBody` and `muxRedirBody`; until then at every body, which a protocol
constraining a path's bodies, raft's `/members` clause, cannot meet.) (#85, approved by Upamanyu,
#85 7401319480: for a run whose `httpmuxgo121` GODEBUG setting is not `"1"`,
`godebugHttpmuxgo121`. Under `GODEBUG=httpmuxgo121=1` Go's mux routes by Go 1.21's rules and
redirects with `301`, a status this spec does not put in the protocol, so the axiom was false of
such a run (`notes/axiom-review/http-handlefunc.md`, "Pre-existing finding"); the gap is closed by
the hypothesis.) (#99 gate, 2026-12-19, #99 7875562633, 7876579717: the `307` only for a request Go redirects,
`muxRedirects`; until then for every request the mux does not route, which asked a protocol to admit an unbounded
`307` body at a path no pattern's prefix, `/members/hashkv` at the raft transport's mux. Go's `ServeMux.findHandler`
answers `307` only to a clean path's trailing-slash redirect or, but for `CONNECT`, an unclean path; evidence
`examples/premisefix/httpmux`'s `TestHashKVNoRedirect`.) -/
def mux_handlerOk_spec (H : HttpNet GF) : Prop :=
  _root_.Perennial.net.http.godebugHttpmuxgo121 ≠ go!"1" →
  ∀ (m : Loc) (regs : List (GoString × GoInterface)) (a : GoString) (Rs : IProp GF),
    ⊢ muxOwn (GF := GF) m regs -∗
      ([∗list] reg ∈ regs, handlerFor H a Rs (regs.map Prod.fst) reg.1 reg.2) -∗
      (□ ∀ (R : HReq) (γk : GName) (w : List w8),
        ⌜muxRoute (regs.map Prod.fst) R = none⌝ → (H.proto a).req R γk -∗
          (⌜w = notFoundBody⌝ → (H.proto a).resp R γk (W64 404) w) ∗
          (⌜muxRedirects (regs.map Prod.fst) R = true ∧ muxRedirBody w⌝ → (H.proto a).resp R γk (W64 307) w)) -∗
      ⌜∀ (R : HReq) (loc : GoString), muxRoute (regs.map Prod.fst) R = none →
        (H.proto a).rhdr R [] ∧ (H.proto a).rhdr R (hdrSet [] go!"Location" loc)⌝ -∗
      handlerOk H a Rs (interface.mkOk (go.GoType.PointerType
        _root_.Perennial.net.http.ServeMux.ty) #m)

/-! ### URLs -/

/-- `p.String()` of a `url.URL` at `p` (`String` has a pointer receiver; 2026-10-23, stage 5e-3,
was stated of the value) with only `Scheme = "http"`, `Host` and `Path` set: `urlOf`. (etcd-grove#94 pinH H1v,
2026-12-16: with net/url's package initialization, whose character table `String`'s `escape` reads, go1.27.3
`net/url/url.go:80-82`; without it no reading of `urlOf` makes the triple hold of the translated body.) -/
def URLString_spec : Prop :=
  ∀ (p : Loc) (dq : DFrac) (u : _root_.Perennial.net.url.URL),
    u.Scheme' = go!"http" → u.Opaque' = "" → u.User' = null → u.Fragment' = "" →
    u.RawQuery' = "" → u.RawPath' = "" → u.RawFragment' = "" → u.ForceQuery' = false →
    u.OmitHost' = false →
    ⊢ {{ (isPkgInit (PROP := IProp GF) pkg_id.net.url ∗ p ↦{dq} u : IProp GF) }}
        (App (Val (p @!! go.GoType.PointerType _root_.Perennial.net.url.URL.ty @!! go!"String"))
          (Val #()))
      {{ RET #(urlOf u.Host' u.Path'); p ↦{dq} u }}

/-- `hm.Get(k)` on a request's header map being built (2026-10-24, rafthttp stage 6e:
`checkPostResponse` logs the request's `X-Etcd-Cluster-ID`). -/
def HeaderGetOwn_spec : Prop :=
  ∀ (hm : Loc) (hs : List (GoString × GoString)) (k : GoString),
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗ hdrOwn hm hs }}
        (App (Val (hm @!! _root_.Perennial.net.http.Header.ty @!! go!"Get")) (Val #k))
      {{ RET #(hdrGet hs k); hdrOwn hm hs }}

/-- **A request's `URL` field** (2026-10-24, rafthttp stage 6e): `NewRequest` sets it to the
parsed URL and nothing writes it or the URL after (`req.URL.String()`, `checkPostResponse`'s
error message): read-only for good, part of the rest of a request (`reqRest`). -/
def reqURL_spec : Prop :=
  ∀ (r : Loc) (R : HReq),
    reqRest (GF := GF) r R ⊢ reqRest r R ∗
      ∃ (up : Loc) (u : _root_.Perennial.net.url.URL), reqF go!"URL" r ↦□ up ∗ up ↦□ u ∗ ⌜urlRenders u⌝

/-- `http.StatusText(code)` (2026-10-24, rafthttp stage 6e: `checkPostResponse`'s error message):
some string (Go's table lookup, `""` for an unknown code). -/
def StatusText_spec : Prop :=
  ∀ (code : w64),
    ⊢ {{ (True : IProp GF) }}
        (App (Val (@! _root_.Perennial.net.http.StatusText)) (Val #code))
      {{ (s : GoString), RET #s; True }}

/-- **A byte `url.URL.String` writes unescaped in a host** (2026-10-27, D22 J-T, W8): a letter, a
digit, `.`, `-` or `:` (Go's `shouldEscape(c, encodeHost)` is false for each: alphanumerics and the
unreserved `-` `.`, and `:` among the host's allowed sub-delimiters). -/
def hostByteNoEscape (c : w8) : Prop :=
  (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122) ∨
    c.toNat = 46 ∨ c.toNat = 45 ∨ c.toNat = 58

/-- **A URL of only the scheme `http` and a host** (2026-10-27, D22 J-T, W8): what a member's
configured peer URL is (`http://host:port`, `types.parsedPeerURL`'s fields), the host non-empty and
of bytes `escape` keeps. -/
def urlRootPlain (u : _root_.Perennial.net.url.URL) : Prop :=
  u.Scheme' = go!"http" ∧ u.Opaque' = "" ∧ u.User' = null ∧ u.Fragment' = "" ∧
    u.RawQuery' = "" ∧ u.RawPath' = "" ∧ u.RawFragment' = "" ∧ u.ForceQuery' = false ∧
    u.OmitHost' = false ∧ u.Path' = "" ∧ u.Host' ≠ [] ∧ ∀ c ∈ u.Host', hostByteNoEscape c

/-- `u.String()` of a URL of only the scheme `http` and a plain host (`urlRootPlain`): `http://` and the host. It reads the
URL, and net/url's character table (hence the package's initialization). Proved from the translated body
(`URLStringPlain.wp_proof`, `Proof/net/http/URLStringPlain.lean`). -/
def URLStringPlain_spec : Prop :=
  ∀ (p : Loc) (dq : DFrac) (u : _root_.Perennial.net.url.URL), urlRootPlain u →
    ⊢ {{ (isPkgInit (PROP := IProp GF) pkg_id.net.url ∗ p ↦{dq} u : IProp GF) }}
        (App (Val (p @!! go.GoType.PointerType _root_.Perennial.net.url.URL.ty @!! go!"String"))
          (Val #()))
      {{ RET #(go!"http://" ++ u.Host'); p ↦{dq} u }}

/-! `encoding/binary`'s `Write` and `Read` of an integer (the codecs' length prefixes) are
`Spec/encoding/binary/{WriteUint64,WriteUint8,ReadUint64}.lean`. -/

/-- A request body's reader keeps the prefix contract (`bodyRead_spec`), failing to `bodyFailed`. -/
theorem bodyReader_prefixOk (hR : bodyRead_spec (GF := GF)) (rd : GoInterface) (R : HReq)
    (e : GoInterface) (hrd : rd ≠ GoInterface.nil) :
    ⊢ prefixReaderOk (GF := GF) rd (bodyReader rd R) (bodyFailed rd R) R.body e := by
  cases rd with
  | nil => exact absurd rfl hrd
  | ok ri =>
    unfold prefixReaderOk
    iexists ri
    isplitr
    · ipureintro; rfl
    iintro !> %r %p %xs %Φ !> ⟨Hs, Hp, #He⟩ HΦ
    iapply (hR _ ri R r p xs e rfl) $$ [$Hs $Hp $He]
    inext
    iintro %n %err ⟨%ys, %Hys, Hp, Hs, -, -⟩
    iapply HΦ
    iexists ys
    iframe Hp
    isplitr
    · ipureintro; exact Hys.1
    iexact Hs

/-- A reader keeping `io.readerOkOut` keeps `readerOkUntil`, with the state after an error the
same `S`. -/
theorem readerOkUntil_of_readerOkOut (Out : io.ReadOut) (ri : GoInterfaceOk) (S : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) :
    io.readerOkOut Out ri S E ⊢ readerOkUntil Out ri S S E := by
  iintro #Hr
  unfold readerOkUntil
  imodintro
  iintro %r %p %xs %Φ
  imodintro
  iintro ⟨HS, Hp⟩ HΦ
  unfold io.readerOkOut
  iapply Hr $$ %r %p %xs [HS Hp]
  · iframe
  inext
  iintro %n %err ⟨%ys, %c, %H, Hp, HS, #He, %Ht⟩
  iapply HΦ
  iexists ys, c
  iframe Hp He
  isplitr
  · ipureintro; exact H
  isplitl [HS]
  · by_cases hn : err = GoInterface.nil
    · ileft; iframe HS; ipureintro; exact hn
    · iright; iframe HS; ipureintro; exact hn
  ipureintro; exact Ht

/-- A contract that allows more of the buffer: a reader meets it (as `io.readerOkOut_mono`). -/
theorem readerOkUntil_mono (Out Out' : io.ReadOut) (ri : GoInterfaceOk) (S F : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF)
    (h : ∀ xs ys c, ys.length ≤ xs.length → Out xs ys c → Out' xs ys c) :
    readerOkUntil Out ri S F E ⊢ readerOkUntil Out' ri S F E := by
  iintro #Hr
  unfold readerOkUntil
  imodintro
  iintro %r %p %xs %Φ
  imodintro
  iintro ⟨HS, Hp⟩ HΦ
  iapply Hr $$ %r %p %xs [HS Hp]
  · iframe
  inext
  iintro %n %err ⟨%ys, %c, %H, Hp, HS, #He, %Ht⟩
  iapply HΦ
  iexists ys, c
  iframe Hp HS He
  ipureintro
  exact ⟨⟨H.1, H.2.1, h _ _ _ H.2.1 H.2.2⟩, Ht⟩

/-- **A request body's reader keeps Go's reader contract up to its first error** (`readerOkUntil`,
the bytes of `p` past `n` unchanged, from the state `bodyReader rd R`; after an error, `EOF` or a
failure, `bodyReader` or `bodyFailed`; its errors with `mbErrTree`s; #85 hashkv3): what
`MaxBytesReader_spec` takes (with `readerOkUntil_mono` and `io.keepOut_scratchOut`). -/
theorem bodyReader_readerOkUntil (hR : bodyRead_spec (GF := GF)) (ri : GoInterfaceOk) (R : HReq)
    (e : GoInterface) :
    ioEOF e ⊢ readerOkUntil (GF := GF) io.keepOut ri (bodyReader (GoInterface.ok ri) R)
      (fun r => iprop(bodyReader (GoInterface.ok ri) R r ∨ bodyFailed (GoInterface.ok ri) R r))
      (fun _ err => mbErrTree err) := by
  iintro #He
  unfold readerOkUntil
  imodintro
  iintro %r %p %xs %Φ
  imodintro
  iintro ⟨Hs, Hp⟩ HΦ
  iapply (hR _ ri R r p xs e rfl) $$ [$Hs $Hp $He]
  inext
  iintro %n %err ⟨%ys, %Hys, Hp, Hs, #Herr, %Hty⟩
  iapply HΦ
  iexists ys, _
  iframe Hp Herr
  isplitr
  · ipureintro; exact ⟨Hys.1, Hys.2, rfl⟩
  isplitl [Hs]
  · by_cases hn : err = GoInterface.nil
    · ileft
      icases Hs with (⟨-, Hs⟩ | ⟨%Hf, -⟩)
      · iframe Hs; ipureintro; exact hn
      · exact absurd hn Hf.1
    · iright
      isplitr
      · ipureintro; exact hn
      icases Hs with (⟨-, Hs⟩ | ⟨-, Hs⟩)
      · ileft; iexact Hs
      · iright; iexact Hs
  ipureintro; exact Hty

/-- (lease 7(b), 2026-12-09) **`bodyReader_readerOkUntil`, its `EOF` at the whole body**: the same contract with
the error predicate also saying that an `EOF` (`e`) comes only once all of `R.body` is read (`bodyRead_spec`'s
`err = e → r ++ ys = R.body`): what `MaxBytesReader_spec`'s `EOF` clause passes on to a handler that reads a body
whole. -/
theorem bodyReader_readerOkUntilEOF (hR : bodyRead_spec (GF := GF)) (ri : GoInterfaceOk) (R : HReq)
    (e : GoInterface) :
    ioEOF e ⊢ readerOkUntil (GF := GF) io.keepOut ri (bodyReader (GoInterface.ok ri) R)
      (fun r => iprop(bodyReader (GoInterface.ok ri) R r ∨ bodyFailed (GoInterface.ok ri) R r))
      (fun r err => iprop(mbErrTree err ∗ ⌜err = e → r = R.body⌝)) := by
  iintro #He
  unfold readerOkUntil
  imodintro
  iintro %r %p %xs %Φ
  imodintro
  iintro ⟨Hs, Hp⟩ HΦ
  iapply (hR _ ri R r p xs e rfl) $$ [$Hs $Hp $He]
  inext
  iintro %n %err ⟨%ys, %Hys, Hp, Hs, #Herr, %Hty⟩
  iapply HΦ
  iexists ys, _
  iframe Hp
  isplitr
  · ipureintro; exact ⟨Hys.1, Hys.2, rfl⟩
  ihave %Hwhole : ⌜err = e → r ++ ys = R.body⌝ $$ [Hs]
  · icases Hs with (⟨%Hb, -⟩ | ⟨%Hf, -⟩)
    · ipureintro; exact Hb.2.2
    · ipureintro; intro h; exact absurd h Hf.2
  isplitl [Hs]
  · by_cases hn : err = GoInterface.nil
    · ileft
      icases Hs with (⟨-, Hs⟩ | ⟨%Hf, -⟩)
      · iframe Hs; ipureintro; exact hn
      · exact absurd hn Hf.1
    · iright
      isplitr
      · ipureintro; exact hn
      icases Hs with (⟨-, Hs⟩ | ⟨-, Hs⟩)
      · ileft; iexact Hs
      · iright; iexact Hs
  isplitr
  · iunfold io.errAt
    iunfold io.errAt at Herr
    icases Herr with (%Hn | #Ht)
    · ileft; ipureintro; exact Hn
    · iright
      imodintro
      isplitr
      · iexact Ht
      · ipureintro; exact Hwhole
  ipureintro; exact Hty

/-- (#88 F1) A streamed request body that has yielded a byte is read by `io.Copy` only through `Read`
(`bodyStream`). -/
theorem bodyStream_copyReadsOnly (rd : GoInterface) (Pre Φ : List w8 → Prop) (r : List w8) (hr : r ≠ []) :
    bodyStream (GF := GF) rd Pre Φ r ⊢ bodyStream rd Pre Φ r ∗ ⌜copyReadsOnly (GF := GF) rd⌝ := by
  unfold bodyStream
  iintro ⟨Hs, %H⟩
  iframe Hs
  ipureintro
  exact ⟨H, H.2.2 hr⟩

/-- A streamed request body's reader keeps the stream contract (`bodyStreamRead_spec`; D42). -/
theorem bodyStream_streamReaderOk (hR : bodyStreamRead_spec (GF := GF)) (rd : GoInterface)
    (Pre Φ : List w8 → Prop) (e : GoInterface) (hrd : rd ≠ GoInterface.nil) :
    ⊢ streamReaderOk (GF := GF) rd (bodyStream rd Pre Φ) Pre Φ e := by
  cases rd with
  | nil => exact absurd rfl hrd
  | ok ri =>
    unfold streamReaderOk
    iexists ri
    isplitr
    · ipureintro; rfl
    iintro !> %r %p %xs %Ψ !> ⟨Hs, Hp, #He⟩ HΨ
    iapply (hR _ ri Pre Φ r p xs e rfl) $$ [$Hs $Hp $He]
    -- (sweep repairs 1, S3) the strong post (the tail unchanged) gives the weaker one
    iintro !> %n %err ⟨%ys, %Hy, Hp, Hs, -, -⟩
    iapply HΨ
    iexists ys, xs.drop ys.length
    iframe
    isplitr
    · ipureintro
      exact ⟨by rw [show sint.nat n = (sint.Z n).toNat from rfl, Hy.1]; simp, List.length_drop .., Hy.2⟩
    iright; itrivial

end defs

/-! (The representations of `http.Request` and `http.Response`, rafthttp stage 6f, were instances here taking
`TypeRepr` from the translation's type assumptions while the types were axiomatized; since 2026-12-16, etcd-grove#94
pinH, both are translated struct types, `Code/net/http.toml`, and their generated `IntoValTyped` instances give it.) -/

end http
end EtcdGrove
end Perennial
