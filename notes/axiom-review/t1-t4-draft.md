# T1 and T4 of #85: the exact trusted texts (DRAFT, not applied)

The two pieces of new net/http trusted text `bootstrap`'s network leg needs (`notes/bootstrap-imb-leg.md` §2 on
`i85-imb/2026-12-04`, approved in principle by coordinator-E for Upamanyu, #85 7404301648), as they would go into
`Proof/net/http/Boundary.lean`, `Proof/net/http/Axioms.lean` and
`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/Stream.lean`. Nothing in the tree uses them: they are
here for review, with their evidence (`examples/axiomcx/clientget/`, `examples/axiomcx/srvbody/`, go1.27.3) and
their `axiom`-skill reviews ([http-clientget](http-clientget.md), [http-srvbody](http-srvbody.md)).

Checked to elaborate (2026-12-04, on the VM, `lake env lean` of a scratch module importing `rafthttp.Stream`,
deleted since): every block below, with `raftProto'_srvOk'` proved (axioms: Lean's three) and T0's variable name
stood in for by a local string.

**Changes from the note's drafts.**

* T4: the note's `srvBody st w := ∃ t, w = decimal st ++ t` is **false of Go** at two of the five statuses: the
  `417` of `sendExpectationFailed` has an empty body (`Content-Length: 0`), and the `501` of an unsupported transfer
  coding has the body `Unsupported transfer encoding` (the status digits are in the status line, not the body:
  `server.go:2107`). It also missed `ServeMux`'s own `400` with an empty body for a request for `*` (the HTTP/2
  preface `PRI *` that `namesOnlyReq` admits), which `mux_handlerOk_spec` does not state and which the present
  `srvOk` covers only because it admits every body at `400`. Replaced by the exact list `srvAnswers` (status, body),
  measured: `examples/axiomcx/srvbody/`.
* T1: `clientAt` and `redirLastOk` made definitions (persistent field points-tos of the axiomatized `http.Client`;
  a WP of the closure returning `ErrUseLastResponse`'s value); `urlPathPlain` defined; the request named
  (`getReq`); the client points-tos not returned (persistent). The post is the draft's.

## T4 (Boundary.lean, replacing `Proto.srvOk`'s first conjunct)

```lean
/-- **The answers Go's server stack makes itself, as status and whole body** (T4 of #85, 2026-12-04; go1.27.3
`net/http`, `examples/axiomcx/srvbody/`, `notes/axiom-review/http-srvbody.md`). `conn.serve` (`server.go:2083-2123`),
after the head `HTTP/1.1 <st> <text>` with `Content-Type: text/plain; charset=utf-8` and `Connection: close`,
writes `"431 Request Header Fields Too Large"` (headers over `MaxHeaderBytes`, `errTooLarge`),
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
every body at a status of `srvStatuses`): its `resp` admits every answer of `srvAnswers`, for any request and
ticket, and its `rhdr` the empty headers (a server-made answer sets only keys of `srvKeys`: `Content-Type`,
`Connection`). Every address's HTTP protocol has it (`httpProtoAtG`), so `RoundTrip`'s promise of
`resp R γk st w` holds of a response no handler made (`examples/premisefix/httpsrvstatus`,
`examples/axiomcx/srvbody/`). -/
def Proto.srvOk (P : Proto GF) : Prop :=
  (∀ R γk st w, (st, w) ∈ srvAnswers → ⊢ P.resp R γk st w) ∧ ∀ R, P.rhdr R []
```

`srvStatuses` stays (its docstring gains "the bodies: `srvAnswers`"); `srvAnswers` goes in the `section defs` before
`Proto.srvOk` (it needs no context: it can sit in `section fields` or a `section pure`).

## T4's consequence in Stream.lean (not trusted: a definition and a proof)

`raftProto`'s `resp`, the members clause without `st ∉ http.srvStatuses` (docstring: "of any status, the server's
own answers included: their bodies are not JSON arrays, `membersBodyOk_srvAnswers`"):

```lean
  resp R γk st w := iprop(⌜(R.path = go!"/raft" ∨ R.path = snapPath → st ≠ W64 403) ∧ st ≠ W64 410 ∧
    (R.meth = go!"GET" ∧ R.path = membersPath → membersBodyOk w)⌝ ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk st w))
```

```lean
/-- Every answer Go's server makes itself has a body `bootstrap` cannot crash on (none starts with `[`). -/
theorem membersBodyOk_srvAnswers : ∀ p ∈ http.srvAnswers, membersBodyOk p.2 := by
  intro p hp
  apply membersBodyOk_of_head
  revert p; decide

theorem raftProto_srvOk (Rh : RaftHttp GF) : (raftProto Rh).srvOk := by
  refine ⟨fun R γk st w hsw => ?_, fun _ => verHdrOk_nil⟩
  have hst := http.srvAnswers_statuses _ hsw
  have h200 : st ≠ W64 200 := by
    intro h; subst h; simp [http.srvStatuses] at hst
  have h403 : st ≠ W64 403 := by
    intro h; subst h; simp [http.srvStatuses] at hst
  have h410 : st ≠ W64 410 := by
    intro h; subst h; simp [http.srvStatuses] at hst
  have hm : membersBodyOk w := membersBodyOk_srvAnswers _ hsw
  show ⊢ iprop(⌜(R.path = go!"/raft" ∨ R.path = snapPath → st ≠ W64 403) ∧ st ≠ W64 410 ∧
    (R.meth = go!"GET" ∧ R.path = membersPath → membersBodyOk w)⌝ ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk st w))
  iintro
  isplitr
  · ipureintro; exact ⟨fun _ => h403, h410, fun _ => hm⟩
  · iintro %_
    unfold streamResp
    iintro %h
    exfalso; exact h200 h
```

`raftProto_resp_members` loses its premise `st ∉ http.srvStatuses`; `PeerHandlerDefs.dgProtoOk_raft`'s `show`
drops the conjunct (its proof is otherwise unchanged).

## T1 (Boundary.lean, "The client's side"; T0 first)

T0 (`notes/bootstrap-imb-leg.md` §2): `ErrUseLastResponse` moves from `Code/net/http.toml`'s second `[[skip]]` to
`translate`, so that `_root_.Perennial.net.http.ErrUseLastResponse` names it (its initializer `errors.New` proved
by `etc/gen-init.py`, as the other packages' error variables).

```lean
/-- The field `f` of the `*http.Client` at `c` (`http.Client` is axiomatized). -/
abbrev cliF (f : GoString) (c : Loc) : Loc :=
  structFieldRef _root_.Perennial.net.http.Client f c
```
(in `section fields`)

```lean
/-- **A client as `getClusterFromRemotePeers` builds it** (persistent; T1 of #85): `&http.Client{Transport: rt,
Timeout: tmo, CheckRedirect: cr}`, no `Jar`. Go's `Client` methods only read its fields (a `Client` is safe for
concurrent use). -/
def clientAt (c : Loc) (rt : GoInterface) (tmo : w64) (cr : GoFunc) : IProp GF :=
  iprop(cliF go!"Transport" c ↦□ rt ∗ cliF go!"CheckRedirect" c ↦□ cr ∗
    cliF go!"Jar" c ↦□ GoInterface.nil ∗ cliF go!"Timeout" c ↦□ tmo)

instance clientAt_persistent (c : Loc) (rt : GoInterface) (tmo : w64) (cr : GoFunc) :
    Persistent (clientAt (GF := GF) c rt tmo cr) := by
  unfold clientAt; infer_instance

/-- **A `CheckRedirect` that answers every redirect with its own response** (persistent; T1 of #85): called with
any request and list, it returns the value of `http.ErrUseLastResponse` itself, which `Client.do` compares with
`==` (go1.27.3 `client.go:716`; a wrapped one makes `Get` return the response and an error,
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

/-- **`c.Get(url)`** (T1 of #85, 2026-12-04; `examples/axiomcx/clientget/`, `notes/axiom-review/http-clientget.md`)
of a client built as `getClusterFromRemotePeers` builds it (`clientAt`, with `redirLastOk`), its round tripper `rt`
of the network `H` and of dynamic type `*http.Transport` (rafthttp's `NewRoundTripper`'s), at
`url = "http://" ++ a ++ path`, `a` a host `url.Parse` keeps (`urlHostOk`) whose protocol is registered and dialed
directly (`httpProtoAt`), `path` starting with `/` and `urlPathPlain`. Go (go1.27.3 `client.go:176-310, 486-767`) builds the
request (`NewRequest("GET", url, nil)`), sends it once with `send` (under a deadline context and with a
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
```

Axioms.lean:

```lean
/-- `ClientGet_spec`'s docstring (T1 of #85; `notes/axiom-review/http-clientget.md`). -/
axiom ClientGet_ok (H : HttpNet GF) : ClientGet_spec H
```

## Open for the lead (not trusted text)

* **How a program gets `clientAt`.** `getClusterFromRemotePeers` allocates the composite literal
  `&http.Client{...}` of the axiomatized struct `http.Client`; its translation is `GoAlloc` of a `CompositeLiteral`
  (as `specreq/reflect`'s `&http.Transport{}`). Whether Perennial's typed points-to of an axiomatized struct splits
  into `structFieldRef` points-tos (giving `clientAt` by `persist`) was not checked; if it does not, a law of the
  literal is a further (small) piece of trusted text.
* **`redirLastOk` of etcd's closure**: proved by loading the variable, under `isPkgInit pkg_id.net.http` (T0).
* `bootRTOk`'s restatement (note §4) and T2/T3 are unchanged by this.
