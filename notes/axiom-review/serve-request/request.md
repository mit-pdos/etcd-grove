# Request: the two `Serve` axioms over any listener that meets a contract, and `ListenConfig.Listen`'s model

Etcd's real start-up. Go go1.27.3, grpc v1.84.0, cmux v0.1.5, Perennial `cef3bd01c`.

* **Asked for:** approval of the new `http` axiom, the third form of grpc's `grpcServeTok`, the `ListenConfig.Listen` model, the configuration and allow-list lines, six pin-baseline lines
  (part 9), and the rows of part 8. Nothing here changes a top-level statement.
* **Reviews:** two independent ones. The first found the first version unsound (two attacks); the second found the repaired contract sound with stated limits, and asked for the two changes
  made since (part 7).
* **The base commit** is `7f609f8d4014846f243eb8566cdbcf94d76e4ad8`, an ancestor of this branch: `p2-su-next` at `9b85bf6fa36` merged with the contract and its proofs
  (`p2-su-serve` at `295d1daf169e732ea9cece505638f6038e454fa0`). It has no axiom of this request.
* The changes to trust are two patches beside this file, not applied on the branch: `serve.patch` (parts 1 to 5) and `listenconfig.patch` (part 6). They touch
  different files; each applies to the base commit alone, and both together (`git apply notes/axiom-review/serve-request/*.patch`).
* The patches are the difference between the base commit and the tree that was built and measured (part 8). That tree also held copies of the `polwalk` tool, which are on `lean`
  and are left out.
* "Old" line numbers are the base commit's, "new" ones the patched tree's.

## What the changes let be proved, and who needs it

Today both axioms are of a `*net.TCPListener` only. `embed` (etcd server, `server/v3/embed`) passes wrapped ones:

| program text | listener passed | needs |
|---|---|---|
| `etcd.go:598-604`, peer port: `go srv.Serve(m.Match(cmux.Any()))` | cmux's, over transport's timeout listener, keep-alive listener, TCP | `ServerServe_implOk`; `ListenConfig.Listen` (`WithTimeout`, `:575-578`) |
| `serve.go:207`, client port: `srv.Serve(httpl)`, `m.Match(cmux.HTTP1())` | cmux's, over `LimitListener`, keep-alive, TCP | `ServerServe_implOk` |
| `serve.go:213`, client port: `gs.Serve(grpcl)`, `m.Match(cmux.HTTP2())` | the same | `grpcServeTokLis` |
| `serve.go:200`, client port, grpc only: `gs.Serve(sctx.l)` | `LimitListener`, keep-alive, TCP | `grpcServeTokLis` |
| `etcd.go:889`, metrics port: `http.Serve(ml, metricsMux)` | keep-alive, TCP | `ServerServe_implOk` through `Serve`'s translated body |

Between them, the first two servers set `ReadTimeout`, `ReadHeaderTimeout`, `ErrorLog` and `HTTP2`; the old axiom's server is
`&Server{Handler: h}`.

Proved, with no axiom of these: the TCP listener, transport's keep-alive, limit and timeout listeners, and cmux's listeners meet the
contract (`lisServe`). Not proved yet: `embed`'s functions, so no top-level result uses the new form.

## 1. `net/http`: the axiom

It moves from `http.Serve` to `(*http.Server).Serve`. `http.Serve` is translated with its body, and its old spec is a theorem
(`Serve_sharedOk`, `Serve_ok`).

**Old** `Proof/net/http/AxiomsCore.lean:602-622`

```lean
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
theorem `Serve_implOk_lit`.
(#102 item 6, 2026-12-24) Of a listener whose state is shared (`httpListenerServe`, exclusive: the right to serve it
once), so that another thread may close it, and only close it: `Serve` then returns `Accept`'s error
(`Serve_sharedSpecOf`: what this claims of Go, and the evidence).
**This axiom's soundness depends on the seal of `Proof/net/ListenerServe.lean`**, which the kernel does not check: it is
enforced by `etc/import-all-check.py` (run by `etc/gates.sh` and CI). A proof that sees inside that module can serve a
listener and accept from it at once, which panics in Go (`notes/axiom-review/http-serve-close.md`).
The postcondition says nothing of the error; in Go it is not nil. Until then of `httpListenerAt`, the
listener's state `Serve`'s own, whose statement follows (`Serve_specOf_of_shared`). -/
axiom Serve_implOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) :
    Serve_implSpecP _root_.Perennial.net.http.Serve.impl (httpPredsLit : HttpPreds GF) H
```

**Old** `Proof/net/http/AxiomsCore.lean:280-280`

```lean
def Serve_implSpecP (impl : val) (Q : HttpPreds GF) (H : HttpNet GF) : Prop := Serve_sharedSpecOfP impl Q H
```

**Old** `Proof/net/http/Preds.lean:248-254`

```lean
/-- `Serve_sharedSpecOf` over `Q`. -/
def Serve_sharedSpecOfP (serve : val) (Q : HttpPreds GF) (H : HttpNet GF) : Prop :=
  ∀ (l h : GoInterface) (a : GoString) (Rs : IProp GF),
    ⊢ {{ httpListenerServeP (GF := GF) Q l a (H.proto a) ∗ handlerOkP Q H a iprop(Rs ∗ threadTok) h ∗
          [∗list] _x ∈ List.replicate httpProcSlots (), Rs }}
        (App (App (Val serve) (Val #l)) (Val #h))
      {{ (err : GoInterface), RET #err; True }}
```

**New** `Proof/net/http/AxiomsCore.lean:600-626`

```lean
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

**Limit: it says nothing about a handler that reaches `(*response).ReadFrom`** (go1.27.3 `server.go:609`: `io.Copy` to the
response writer, `http.ServeContent`). That method ignores a failed write of the header and can then send the body as the
response, on a listener that meets the contract (`connOptOk`, `Proof/net/ListenerOk.lean`; `examples/stdlib/servelis/readfrom_test.go`),
so the client would read a response the handler never made. No proof reaches it today: the method has no translation, model or
spec, and the specs of `io.Copy` exclude such a destination. Any future spec of it, or of `io.Copy` to a response writer, must
revisit the contract; `etc/response-readfrom-check.py` fails if one appears.

Stated over the literal record of the sealed predicates and the opaque body, so that it names each opaque it speaks of (pin
gate G-6). The postcondition says nothing of the error; in Go it is not nil. -/
axiom ServerServe_implOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) :
    ServerServe_implSpecP _root_.Perennial.net.http.Server.Serve.impl (httpPredsLit : HttpPreds GF) H
```

**New** `Proof/net/http/AxiomsCore.lean:278-278`

```lean
def ServerServe_implSpecP (impl : val) (Q : HttpPreds GF) (H : HttpNet GF) : Prop := ServerServe_specOfP impl Q H
```

**New** `Proof/net/http/Preds.lean:278-288`

```lean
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
```

**New** `Proof/net/http/Preds.lean:90-98`

```lean
/-- **The right to serve the listener `l` at `a` by the HTTP protocol `P`, once**, whatever `l`'s type
(`Proof/net/ListenerOk.lean`: `lisServe`), or `l` a `*net.TCPListener` that others may close (#102's `netListenerServe`).
The second form is a case of the first: `netListenerServe_lisServe_net` (`Proof/net/ListenerTcpLinked.lean`) proves it, in a
linking module, so that the proofs that serve a TCP listener need not take that law. -/
def httpLisServeP (Q : HttpPreds GF) (l : GoInterface) (a : GoString) (P : Proto GF) : IProp GF :=
  iprop(⌜P.srvOk ∧ P.namesOnlyOk⌝ ∗ ∃ (_ : HasExt Net.netExt) (π : Net.NetProtoGS),
    Net.addrProto (Gg := hG.goose_globalGS) (π := π) a (Q.httpCliP P) (Q.httpSrvP P) ∗
    (lisServe l (netAccepted a (fun _ => Q.httpCliP P) (fun _ => Q.httpSrvP P)) ∨
      netListenerServe (hG := hG) l a))
```

**New** `Proof/net/http/Preds.lean:100-115`

```lean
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
```

## 2. `grpc`: the precondition

The axiom's statement is the same text; `grpcServeTok`, in its precondition, gets a third case.

**Old** `Proof/google_golang_org/grpc/InvGrpcRun.lean:302-307`

```lean
/-- **The right to serve `gs` on `lis` at `a`, for the table `Svc`** (what `gs.Serve(lis)` takes): at
a valid address (`grpcServeTokAt`, which every server until 2026-12-01 makes: `grpcServeTok_at`), or at
a valid address or a wildcard with every address it takes serving `Svc` (`grpcServeTokOn`; D21,
quepaxa-plain plan §9 axiom 10). -/
def grpcServeTok (gs : Loc) (lis : GoInterface) (a : GoString) (Svc : GrpcSvc GF) : IProp GF :=
  iprop(grpcServeTokAt gs lis a Svc ∨ grpcServeTokOn gs lis a Svc)
```

**New** `Proof/google_golang_org/grpc/InvGrpcRun.lean:319-324`

```lean
/-- **The right to serve `gs` on `lis` at `a`, for the table `Svc`** (what `gs.Serve(lis)` takes): at
a valid address (`grpcServeTokAt`, which every server until 2026-12-01 makes: `grpcServeTok_at`), or at
a valid address or a wildcard with every address it takes serving `Svc` (`grpcServeTokOn`; D21,
quepaxa-plain plan §9 axiom 10); or on a listener of any type that meets the contract `lisServe` (`grpcServeTokLis`). -/
def grpcServeTok (gs : Loc) (lis : GoInterface) (a : GoString) (Svc : GrpcSvc GF) : IProp GF :=
  iprop(grpcServeTokAt gs lis a Svc ∨ grpcServeTokOn gs lis a Svc ∨ grpcServeTokLis gs lis a Svc)
```

**New** `Proof/google_golang_org/grpc/InvGrpcRun.lean:303-317`

```lean
/-- **The right to serve `gs` on any listener `lis` at `a`, for the table `Svc`** (the contract form of `grpcServeTok`; real
start-up, T2b, 2026-12-24): `lis` need not be a `*net.TCPListener`. `lisServe` (`Proof/net/ListenerOk.lean`, whose header
lists what `Serve` calls on it and on its connections, by the source) says that `Accept` gives connections dialed to an address
that `a` takes, by grpc's protocols for `Svc`, over the same ghost names as the address's fact; any thread may close it
(`lisClosable`). The rest is as in the other two forms: at a valid address (`grpcAddrAt`) under either size premise, or at a
valid address or a wildcard (`grpcLisAt`) with the replies bounded. -/
def grpcServeTokLis (gs : Loc) (lis : GoInterface) (a : GoString) (Svc : GrpcSvc GF) : IProp GF :=
  iprop(∃ (c : GrpcSrvCfg GF) (svcs : List GoString),
    grpcSrvNew gs c.ics c.sics svcs c.regs c.sregs ∗ ⌜grpcSrvNodup c⌝ ∗
    (∃ (_ : HasExt netExt) (π : NetProtoGS) (σ : NetSlotGS),
      lisServe lis (netAccepted (π := π) a (fun _ => grpcCliPI Svc) (fun _ => grpcSrvPI Svc)) ∗
      (((⌜grpcRepliesFit⌝ ∨ grpcRepliesBounded Svc) ∗
          grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) a Svc) ∨
        (grpcRepliesBounded Svc ∗ grpcLisAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) a Svc))) ∗
    grpcServes Svc c.ics c.sics c.regs c.sregs)
```

The axiom. **Old** and **new** differ in the docstring's last sentence only.

**New** `Proof/google_golang_org/grpc/Server__Serve.lean:26-72`

```lean
/-- **Trust boundary**. grpc-go v1.84's `Serve(lis)` (the model's
`Serve` → `handleRawConn` → `serveStreams` → `HandleStreams` → `handleStream` → `processRPC`) serves
every connection accepted on `lis`, and every byte it writes on a connection to `a` meets `a`'s
acceptor protocol (`grpcSrvPI Svc`) given that the dialer met `grpcCliPI Svc`. (2026-12-01, the
wildcard form `grpcServeTokOn`, quepaxa-plain plan §9 axiom 10: `lis` listens at `la`, a valid
address or a wildcard such as `"0.0.0.0:p"`, and every valid address `b` it takes, `lisAccepts la b`,
serves `Svc`, `grpcLisAt la Svc`; the claim is then on every connection to such a `b`, which is every
connection `lis` accepts: grpc's `Serve` serves what `lis.Accept()` returns whatever local address it
was dialed to, which it records only in the handler's `peer.LocalAddr` and in channelz's listener
name, never dispatching on it; Go test `examples/stdlib/grpcwild`.) A unary call of a
method with an entry `e` runs Go's handler for it (`grpcServes`) on the request the call's deposit
holds, with the deposit `e.spec md m Φ Ψe` at the run's incoming metadata, and the reply's `Φ m'`
(or `Ψe d` for a handler's description `d`) is what the attempt gets back; a method without an entry
gets `Unimplemented`. A stream of a method with a
stream entry `e` runs Go's stream handler for it (`grpcServes`' stream clause) as `ClientConn.NewStream`'s
axiom pairs it: both ends share the stream's names `γ`; the dispatched metadata is an attempt's; the
client learns the dispatch `(a, md)` with each response (`streamDispIs`), and the handler is given `md`
through its context; the handler is given its specification at its content family, and its
responses' content converts to the entry's `dn₀ md γ`, which the client receives; messages are
delivered in order, intact, once; a server `SendMsg` after the status may return `nil` undelivered
(R3). A unary call of a stream's name and a stream of a unary method's name are excluded by the kind
clauses (C3 and its mirror). One run per deposit or stream: one stream per connection, dispatched
once; transparent retry only of a refused, undispatched first attempt; no retry policy
(`grpcResolverAt`). A head naming no entry is written only by `Invoke`/`NewStream`, which take an
entry. Both protocols are opaque: no program but grpc's transport reads or writes a connection to `a`
meaningfully, which is the model's claim "both ends run the model" (`models/README.md`). Under
`grpcRepliesFit`, or (grpc-trusted-T, T9, 2026-11-24; retired by decision B's W3) with every reply a
handler of `Svc` can send bounded by its registered model (`grpcRepliesBounded Svc`: a reply a handler
sends is one its reply model's `send` holds of, `grpcServes`, `grpcRunOkMd`, the stream run's `SendMsg`;
below `grpcReplyMax` it marshals). On a machine of at most `2 ^ 30` threads (the spec's
`ThreadBoundLe GF (2 ^ 30)`, 2026-12-03, review r14: the model's `serveWG`/`handlersWG` counters stay
below `2 ^ 31`, `handlersWG`'s since F4 (2026-12-04) because the run contracts give a run its token
without the top level, which backs the goroutine's unit, `InvGrpcHandlersWG.lean`;
`notes/specs-only/ledger.md`). (pinE grpcerr, 2026-12-16, #94) The errors grpc itself hands a handler
or a stats handler carry their dynamic types: `dec`'s and the raw stream's `RecvMsg`/`SendMsg` errors
are of `srvStreamErrTy`'s types (`*status.Error`, `*errors.errorString`, the model's
`connectionError`), a stream error's tree is the error alone (`streamErr`), and `stats.End`'s error is
a `*status.Error` (`rpcEvIs`); the model's file:line are in those definitions' docstrings and in
`notes/axiom-review/pinE-grpcerr.md`.
(2026-12-23, #91) It takes the reflection and clock extensions: the translated body's operations on them have
no step without them (`notes/specs-only/ledger.md`). Its spec asks for grpc's package initialization since the same
day. (Real start-up, T2b, 2026-12-24, the contract form `grpcServeTokLis`: `lis` may be a listener of any type that meets
`lisServe`. grpc uses it only as `Proof/net/ListenerOk.lean`'s header lists. An `Accept` error that is temporary is retried,
another returned; a close by another thread makes `Accept` fail, and `Serve` return. Case by case:
`notes/axiom-review/serve-any-listener.md`.) -/
axiom grpc.Server.Serve.wp_proof [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [_root_.Perennial.context.Assumptions] [_root_.Perennial.google_golang_org.grpc.Assumptions] : grpc.Server.Serve.spec (GF := GF) (hG := hG)
```

## 3. The contract, which both axioms now read

New definitions since the base, committed on the branch (untrusted by themselves, trusted once an axiom names them). The file's
header lists what each server calls and where that is in the contract.

**New** `Proof/net/ListenerOk.lean:104-107`

```lean
/-- The method `m() bool` of the interface value `ii`, if its type has one, returns, needing nothing. -/
def boolMethodOk (ii : GoInterfaceOk) (m : GoString) : IProp GF :=
  iprop(⌜methodSet ii.ty !! m = none⌝ ∨
    □ ∀ Φ : val → IProp GF, ▷ (∀ b : Bool, Φ #b) -∗ WP (App (Val #(methods ii.ty m ii.v)) (Val #())) {{ Φ }})
```

**New** `Proof/net/ListenerOk.lean:113-119`

```lean
/-- **`e` is an error of a listener or a connection** (not `nil`): `Error()`, and `Timeout()` and `Temporary()` if its
type has them, return needing nothing; `fmt` formats it by its `Error()` (`fmtErrorOk`); comparing it with a pointer
error (`io.EOF`) does not panic (`io.ptrTyped`); and an `*net.OpError` can be read. -/
def netErrOk (e : GoInterface) : IProp GF :=
  iprop(∃ ii : GoInterfaceOk, ⌜e = GoInterface.ok ii ∧ io.ptrTyped e⌝ ∗ fmtErrorOk (GF := GF) e ∗
    boolMethodOk ii go!"Timeout" ∗ boolMethodOk ii go!"Temporary" ∗
    (⌜ii.ty = go.GoType.PointerType net.OpError.ty⌝ → ∃ (pe : Loc) (v : net.OpError), ⌜ii.v = #pe⌝ ∗ pe ↦□ v))
```

**New** `Proof/net/ListenerOk.lean:124-125`

```lean
/-- `nil`, or an error (`netErrOk`). -/
def netErrOrNil (e : GoInterface) : IProp GF := iprop(⌜e = interface.nil⌝ ∨ netErrOk e)
```

**New** `Proof/net/ListenerOk.lean:130-137`

```lean
/-- **`e` is an error of a connection's `Read`, `Write` or deadline method**, `io.EOF` aside (`connEOF`): an `*net.OpError`
holding one of net's own errors (`net.opErrOk`), as a `*net.TCPConn`'s is. No other type is allowed, since the servers do not
treat all errors alike: grpc takes an `http2.StreamError` that `Read` returns for its framer's, resets that stream and goes on
(the file header). What the error wraps can be walked: net/http gives a handler the error as it is (`(*body).Read`,
`(*response).Write`), and the handler may ask `errors.Is` or `errors.As` of it. -/
def connErrOk (e : GoInterface) : IProp GF :=
  iprop(netErrOk e ∗ ∃ (pe : Loc) (v : net.OpError), ⌜e = interface.mkOk (go.GoType.PointerType net.OpError.ty) #pe⌝ ∗
    pe ↦□ v ∗ net.opErrOk v)
```

**New** `Proof/net/ListenerOk.lean:142-143`

```lean
/-- `nil`, or an error of a connection (`connErrOk`). -/
def connErrOrNil (e : GoInterface) : IProp GF := iprop(⌜e = interface.nil⌝ ∨ connErrOk e)
```

**New** `Proof/net/ListenerOk.lean:148-149`

```lean
/-- `e` is the value of `io.EOF`. -/
def connEOF (e : GoInterface) : IProp GF := iprop(globalAddr io.EOF ↦□ e ∗ netErrOk e)
```

**New** `Proof/net/ListenerOk.lean:154-159`

```lean
/-- **`x` is an address** (a `net.Addr`, not `nil`): `String()` and `Network()` return, needing nothing, and `fmt`
formats it by its `String()` (it is no `error`, `Formatter`, and so on). -/
def netAddrOk (x : GoInterface) : IProp GF :=
  iprop(∃ ii : GoInterfaceOk, ⌜x = GoInterface.ok ii ∧ methodSet ii.ty !! go!"Format" = none ∧
      methodSet ii.ty !! go!"Error" = none ∧ methodSet ii.ty !! go!"String" = some noArgStringSig⌝ ∗
    fmt.stringMethodSpec (GF := GF) ii go!"String" ∗ fmt.stringMethodSpec (GF := GF) ii go!"Network")
```

**New** `Proof/net/ListenerOk.lean:166-172`

```lean
/-- What `Read` returns (`connReadOk`), into the buffer `p` that held `xs`, from the reader's state `Rd e R`. -/
def connReadPost (Rd : Bool → List w8 → IProp GF) (e : Bool) (R : List w8) (p : GoSlice) (xs : List w8) (n : w64)
    (err : GoInterface) : IProp GF :=
  iprop(∃ (ys : List w8) (e' : Bool), ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length⌝ ∗
    p ↦* (ys ++ xs.drop ys.length) ∗ Rd e' (R ++ ys) ∗
    (⌜err = interface.nil ∧ ys ≠ [] ∧ e = false ∧ e' = false⌝ ∨ ⌜ys = [] ∧ e' = e⌝ ∗ connErrOk err ∨
      ⌜ys = [] ∧ e' = true⌝ ∗ connEOF err))
```

**New** `Proof/net/ListenerOk.lean:174-187`

```lean
/-- **`Read` of a connection**, with the reader's state `Rd e R` (`R`: what was read; `e`: it ended, `Read` returned `io.EOF`):
into a non-empty buffer, one of

* at least one byte and a `nil` error, if it had not ended;
* no byte and an error other than `io.EOF`: nothing changes, and a later `Read` may return bytes (a timeout);
* no byte and `io.EOF`: it has ended.

**`io.EOF` is final**: once ended no `Read` returns a byte. net/http takes `io.EOF` for the end of a request's body, and
would read what came after it as the next request (the file header). -/
def connReadOk (ii : GoInterfaceOk) (Rd : Bool → List w8 → IProp GF) : IProp GF :=
  iprop(□ ∀ (e : Bool) (R : List w8) (p : GoSlice) (xs : List w8),
    {{ ⌜0 < xs.length⌝ ∗ Rd e R ∗ p ↦* xs }}
      (App (Val #(methods ii.ty go!"Read" ii.v)) (Val #p))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); connReadPost Rd e R p xs n err }})
```

**New** `Proof/net/ListenerOk.lean:193-202`

```lean
/-- **`Write` of a connection** `cn`'s acceptor's end, by the protocol `Q`: some first bytes `w` of the buffer are written
(all of them if the error is `nil`). Needs that the whole stream meets the protocol, or that the end is closed. -/
def connWriteOk (ii : GoInterfaceOk) (cn : Nat) (Q : Proto GF) : IProp GF :=
  iprop(□ ∀ (W : List w8) (p : GoSlice) (dq : DFrac) (xs : List w8),
    {{ sendTok (Gg := hG.goose_globalGS) cn true Q W ∗ p ↦*{dq} xs ∗
        (□ Q cn (W ++ xs) ∨ endClosedLb (Gg := hG.goose_globalGS) cn true) }}
      (App (Val #(methods ii.ty go!"Write" ii.v)) (Val #p))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        ∃ w : List w8, sendTok (Gg := hG.goose_globalGS) cn true Q (W ++ w) ∗ p ↦*{dq} xs ∗
          ⌜w <+: xs ∧ n = W64 w.length ∧ (err = interface.nil → w = xs)⌝ ∗ connErrOrNil err }})
```

**New** `Proof/net/ListenerOk.lean:208-211`

```lean
/-- The method `m() error` of `ii` returns `nil` or an error, needing nothing; `R` holds then. -/
def errMethodOk (ii : GoInterfaceOk) (m : GoString) (R : IProp GF) : IProp GF :=
  iprop(□ {{ (True : IProp GF) }} (App (Val #(methods ii.ty m ii.v)) (Val #()))
    {{ (err : GoInterface), RET #err; netErrOrNil err ∗ □ R }})
```

**New** `Proof/net/ListenerOk.lean:217-220`

```lean
/-- The method `m(t time.Time) error` of `ii` (a deadline's) returns `nil` or an error, needing nothing. -/
def deadlineMethodOk (ii : GoInterfaceOk) (m : GoString) : IProp GF :=
  iprop(□ ∀ tm : time.Time, {{ (True : IProp GF) }} (App (Val #(methods ii.ty m ii.v)) (Val #tm))
    {{ (err : GoInterface), RET #err; connErrOrNil err }})
```

**New** `Proof/net/ListenerOk.lean:226-229`

```lean
/-- The method `m() net.Addr` of `ii` returns an address, the same at every call. -/
def addrMethodOk (ii : GoInterfaceOk) (m : GoString) : IProp GF :=
  iprop(∃ x : GoInterface, netAddrOk x ∗
    □ {{ (True : IProp GF) }} (App (Val #(methods ii.ty m ii.v)) (Val #())) {{ RET #x; True }})
```

**New** `Proof/net/ListenerOk.lean:235-242`

```lean
/-- The optional methods of a connection that have no model here: `ii`'s type has no method `m`, or `ii`'s is the one of
the `*net.TCPConn` that is `cn`'s acceptor's end, promoted. -/
def connPromoted (ii : GoInterfaceOk) (cn : Nat) (m : GoString) : IProp GF :=
  iprop(⌜methodSet ii.ty !! m = none⌝ ∨
    ∃ (t : Loc) (a : GoString) (la ra : GoInterface), net.connAt (GF := GF) t cn true a la ra ∗
      □ ∀ (v : val) (Φ : val → IProp GF), ⌜v.isPanic = false⌝ -∗
        WP (App (Val #(methods (go.GoType.PointerType net.TCPConn.ty) m #t)) (Val v)) {{ Φ }} -∗
        WP (App (Val #(methods ii.ty m ii.v)) (Val v)) {{ Φ }})
```

**New** `Proof/net/ListenerOk.lean:248-265`

```lean
/-- **What a server finds by type assertion on a connection** (the file header).

**Limit: http's `(*response).ReadFrom`** (go1.27.3 `server.go:609`) ignores the error of the flush that writes the header, then
calls the connection's `ReadFrom`. If the header's `Write` fails and the `ReadFrom` succeeds, the client reads the body's bytes as
the response. A connection that meets this contract can do that, a plain `*net.TCPConn` too: its write deadline has passed when
the header is written, and another goroutine clears it before `ReadFrom` (`deadlineMethodOk`: any thread, any time); or a wrapper's
`Write` sets a past deadline and forwards, and its `ReadFrom` clears it (`examples/stdlib/servelis/readfrom_test.go`). So the
contract is not enough for a handler that reaches `(*response).ReadFrom` (`io.Copy` to its response writer, `http.ServeContent`):
a spec of that method, or of a copy to a response writer, must revisit it.

That `ReadFrom` comes with the `*net.TCPConn`'s `Write` excludes only a `Write` of the type's own that fails by itself. -/
def connOptOk (ii : GoInterfaceOk) (cn : Nat) : IProp GF :=
  iprop((⌜methodSet ii.ty !! go!"CloseWrite" = none⌝ ∨ errMethodOk ii go!"CloseWrite" iprop(True)) ∗
    connPromoted ii cn go!"ReadFrom" ∗ (⌜methodSet ii.ty !! go!"ReadFrom" = none⌝ ∨ connPromoted ii cn go!"Write") ∗
    connPromoted ii cn go!"WriteTo" ∗ connPromoted ii cn go!"SyscallConn" ∗
    ⌜methodSet ii.ty !! go!"ConnectionState" = none ∧ methodSet ii.ty !! go!"HandshakeContext" = none ∧
      methodSet ii.ty !! go!"ReadOnReady" = none ∧ methodSet ii.ty !! go!"PassServerTransport" = none ∧
      ii.ty ≠ go.GoType.PointerType crypto.tls.Conn.ty⌝)
```

**New** `Proof/net/ListenerOk.lean:270-277`

```lean
/-- **`LocalAddr()` and `RemoteAddr()` of the connection `cn`**: the network connection's own addresses (each a
`*net.TCPAddr`), the same at every call. Both servers hand them on: http gives a handler `RemoteAddr().String()`, which its
boundary says is ASCII, and grpc puts both in the handler's `peer.Peer`, which its boundary says are `*net.TCPAddr`s. -/
def connAddrsOk (ii : GoInterfaceOk) (cn : Nat) : IProp GF :=
  iprop(∃ (t : Loc) (a : GoString) (la ra : GoInterface), net.connAt (GF := GF) t cn true a la ra ∗
    netAddrOk la ∗ netAddrOk ra ∗
    □ {{ (True : IProp GF) }} (App (Val #(methods ii.ty go!"LocalAddr" ii.v)) (Val #())) {{ RET #la; True }} ∗
    □ {{ (True : IProp GF) }} (App (Val #(methods ii.ty go!"RemoteAddr" ii.v)) (Val #())) {{ RET #ra; True }})
```

**New** `Proof/net/ListenerOk.lean:282-285`

```lean
/-- What was read of the direction towards the acceptor was sent, by the protocol `P` (up to extension, a step later); the
same once it ended. -/
def connReadLaw (cn : Nat) (P : Proto GF) (Rd : Bool → List w8 → IProp GF) : IProp GF :=
  iprop(□ ∀ e R, Rd e R -∗ Rd e R ∗ ▷ protoPrefix P cn R ∗ sentLb (Gg := hG.goose_globalGS) cn false R)
```

**New** `Proof/net/ListenerOk.lean:291-298`

```lean
/-- **The methods of `ii`, the acceptor's end of the connection `cn`** (persistent; the file header), its reader's state
`Rd`. The dialer sends by `P`, the acceptor by `Q`. -/
def connMethodsOk (ii : GoInterfaceOk) (cn : Nat) (P Q : Proto GF) (Rd : Bool → List w8 → IProp GF) : IProp GF :=
  iprop(connReadOk ii Rd ∗ connReadLaw cn P Rd ∗ connWriteOk ii cn Q ∗
    errMethodOk ii go!"Close" (endClosedLb (Gg := hG.goose_globalGS) cn true) ∗
    deadlineMethodOk ii go!"SetDeadline" ∗ deadlineMethodOk ii go!"SetReadDeadline" ∗
    deadlineMethodOk ii go!"SetWriteDeadline" ∗
    connAddrsOk ii cn ∗ connOptOk ii cn)
```

**New** `Proof/net/ListenerOk.lean:304-308`

```lean
/-- **`c` is the acceptor's end of the connection `cn`, new**: nothing read, not ended (`Rd false []`; a wrapper may have read ahead, its
buffer is then in `Rd`), nothing written, its fresh token. -/
def netConnOk (c : GoInterface) (cn : Nat) (P Q : Proto GF) : IProp GF :=
  iprop(∃ (ii : GoInterfaceOk) (Rd : Bool → List w8 → IProp GF), ⌜c = GoInterface.ok ii⌝ ∗ connMethodsOk ii cn P Q Rd ∗
    Rd false [] ∗ sendTok (Gg := hG.goose_globalGS) cn true Q [] ∗ connFresh (Gg := hG.goose_globalGS) cn true)
```

**New** `Proof/net/ListenerOk.lean:310-314`

```lean
/-- **What a listener at `la` accepts** (`la` an address or a wildcard): a connection dialed to an address `a` that `la`
takes, by `a`'s protocols: the dialer's `P a`, the acceptor's `Q a`. -/
def netAccepted (la : GoString) (P Q : GoString → Proto GF) (c : GoInterface) : IProp GF :=
  iprop(∃ (a : GoString) (cn : Nat), ⌜addrOk a = true ∧ lisAccepts la a⌝ ∗
    netConnAt (extGlobalGS netExt (G := hG.goose_globalGS)) cn a ∗ netConnOk c cn (P a) (Q a))
```

**New** `Proof/net/ListenerOk.lean:325-333`

```lean
/-- The methods of the listener `ii` that any thread may call at any time, and what a server asks of its type (the file
header). -/
def lisSharedOk (ii : GoInterfaceOk) : IProp GF :=
  iprop(errMethodOk ii go!"Close" iprop(True) ∗ addrMethodOk ii go!"Addr" ∗
    (□ ∀ Φ : val → IProp GF, Φ #true -∗
      WP (App (Val (GoInstruction (GoOp GoEquals net.Listener.ty)))
        (Val (PairV #(GoInterface.ok ii) #(GoInterface.ok ii)))) {{ Φ }}) ∗
    ⌜methodSet ii.ty !! go!"ServeConnFunc" = none ∧
      (methodSet ii.ty !! go!"SyscallConn" = none ∨ ii.ty = go.GoType.PointerType net.TCPListener.ty)⌝)
```

**New** `Proof/net/ListenerOk.lean:338-340`

```lean
/-- **`l` is a listener any thread may close**, at any time, any number of times (persistent). -/
def lisClosable (l : GoInterface) : IProp GF :=
  iprop(∃ ii : GoInterfaceOk, ⌜l = GoInterface.ok ii⌝ ∗ lisSharedOk ii)
```

**New** `Proof/net/ListenerOk.lean:345-349`

```lean
/-- `Accept` of the listener `ii`, one call at a time (`A`): a connection `c` with `C c`, or an error. -/
def lisAcceptOk (ii : GoInterfaceOk) (A : IProp GF) (C : GoInterface → IProp GF) : IProp GF :=
  iprop(□ {{ A }} (App (Val #(methods ii.ty go!"Accept" ii.v)) (Val #()))
    {{ (c : GoInterface) (err : GoInterface), RET (PairV #c #err);
        A ∗ ((⌜err = interface.nil⌝ ∗ C c) ∨ netErrOk err) }})
```

**New** `Proof/net/ListenerOk.lean:355-364`

```lean
/-- **The right to serve the listener `l`, once** (exclusive), whoever else may close it: what it accepts meets `C`
(`netAccepted la P Q` for a listener of the network).

Sealed, as `netListenerServe` is (`Proof/net/ListenerServe.lean` says why): a server's spec is claimed of a listener no
other thread accepts from, and whoever sees this body can build it with `A` the trivial `True`, keep the persistent
`lisAcceptOk` and accept beside the server. With the seal it comes only from an open TCP listener, whose exclusive state
is consumed (`netListenerOpenOn_lisServe`; its `A` is an exclusive token), and from the wrappers' constructors, which
consume the wrapped listener's. The files that may see the body: `etc/import-all.txt`. -/
@[no_expose] def lisServe (l : GoInterface) (C : GoInterface → IProp GF) : IProp GF :=
  iprop(∃ (ii : GoInterfaceOk) (A : IProp GF), ⌜l = GoInterface.ok ii⌝ ∗ lisSharedOk ii ∗ lisAcceptOk ii A C ∗ A)
```

## 4. Trusted code and the translation's configuration

**Old** `TrustedCode/net/http.lean:78-80`

```lean
/-- `server.go` `func Serve(l net.Listener, handler Handler) error`: `(&Server{Handler: handler}).Serve(l)`. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim
made about it is the trust-boundary axiom `Serve_implOk`. -/
opaque Serve.impl [GooseExts] [GoGlobalContext] : val
```

**New** `TrustedCode/net/http.lean:78-80`

```lean
/-- `server.go:3529` (go1.27.3) `func (s *Server) Serve(l net.Listener) error`: the accept loop, a goroutine for each connection. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim
made about it is the trust-boundary axiom `ServerServe_implOk`. (Until 2026-12-24 the pinned function was `http.Serve`, which is translated since.) -/
opaque Server.Serve.impl [GooseExts] [GoGlobalContext] : val
```

**Old** `Code/net/http.toml:21`

```
  "MaxBytesError.Error"]
```

**Old** `Code/net/http.toml:30`

```
  "context", "crypto/tls", "io", "mime/multipart"]
```

**Old** `Code/net/http.toml:77`

```
trusted = ["init.0", "init.1", "Error", "NewRequest", "NewServeMux", "Serve",
```

**New** `Code/net/http.toml:21`

```
  "MaxBytesError.Error", "Serve"]
```

**New** `Code/net/http.toml:34`

```
  "context", "crypto/tls", "io", "mime/multipart", "log"]
```

**New** `Code/net/http.toml:81`

```
trusted = ["init.0", "init.1", "Error", "NewRequest", "NewServeMux", "Server.Serve",
```

The rest of the generated change (`Code/net/http/*`, `GeneratedProof/net/http/*`, the `PkgTable`s, `Init`) is what goose and
`etc/gen-init.py` write from these lines: `Server`'s struct type is translated, `log` is a package `net/http` imports.

## 5. Gates: allow-list lines and a new check

`etc/import-all.txt`: one line removed (the new witness does not look inside the seal), and its comment renamed.

**Old** `etc/import-all.txt:147`

```
allow Proof.net.ListenerServe Proof.net.http.WitSrv
```

**New**: none.

**Old** `etc/bounds-allow.txt:373`

```
stock ^Proof/net/http/Preds\.lean$ decl=^Serve_sharedSpecOfP$
```

**New** `etc/bounds-allow.txt:373`

```
stock ^Proof/net/http/Preds\.lean$ decl=^ServerServe_specOfP$
```

**New** `etc/bounds-allow.txt:374`

```
stock ^Proof/net/http/AxiomsCore\.lean$ decl=^ServerServe_ok$  # the same triple of the method's table entry, proved from the axiom
```

`etc/axiom-tok-allow.txt`: **old**, none.

**New** `etc/axiom-tok-allow.txt:36`

```
trunc Perennial.EtcdGrove.http.ServerServe_implOk
```

The walk stops at depth 14 inside the contract. Run at depths 16, 18 and 20 it does not stop and has no finding.

`etc/import-all-check.py`: a comment names `http.ServerServe_implOk` in place of `http.Serve_implOk`; no code changed.

**New** `etc/gates.sh:582`

```
python3 etc/response-readfrom-check.py || fail=1
```

**New** `etc/response-readfrom-check.py:1`, the whole file (proposed; it only makes the gates stricter):

```python
#!/usr/bin/env python3
"""No statement says what `(*http.response).ReadFrom` does, by itself or through a function that calls it.

`http.ServerServe_implOk` is claimed of any listener that meets `lisServe` (`Proof/net/ListenerOk.lean`). For such a listener
`(*response).ReadFrom` can send a body without its header (`connOptOk`'s limit; `examples/stdlib/servelis/readfrom_test.go`).
The axiom is sound because no proof can run that method. This check fails when that may have changed:

1. a table entry of the method: `MethodUnfold` of `response`'s type at `ReadFrom` (a goose configuration that translates or
   trusts it);
2. an `axiom` that names `io.Copy`, `io.CopyN` or `io.CopyBuffer`: their proved specs exclude a destination with a
   `ReadFrom`, or are of a named one (`io.Discard`, a file), and an axiom need not;
3. a table entry of a function of net/http that copies to its response writer (`ServeContent`, `ServeFile`, `ServeFileFS`,
   `FileServer`, `FileServerFS`), or of `httputil.ReverseProxy`.

If it fails: revisit the contract, then change this check. It reads text (tracked `.lean` files, comments blanked, without
`old/`), so it does not see an axiom that reaches one of these only through a definition. `Net/`'s own net/http is not
exempt.

usage: etc/response-readfrom-check.py
"""
import importlib.util, pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location('log_new_check', ROOT / 'etc/log-new-check.py')
lnc = importlib.util.module_from_spec(spec); spec.loader.exec_module(lnc)

ENTRY = [
    (re.compile(r'MethodUnfold[^\n]*\bresponse\.ty\)?\s+go!"ReadFrom"'), 'an entry of (*response).ReadFrom'),
    (re.compile(r'FuncUnfold\s+(?:[\w.]+\.)?(?:ServeContent|ServeFile|ServeFileFS|FileServer|FileServerFS|serveContent)\s'),
     'an entry of a net/http function that copies to its response writer'),
    (re.compile(r'MethodUnfold[^\n]*\bReverseProxy\.ty'), "an entry of a method of httputil's ReverseProxy"),
]
AXIOM = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected )?axiom .*?(?=^\S|\Z)', re.M | re.S)
COPY = re.compile(r'\bio\.Copy(?:N|Buffer)?\b')

def main() -> int:
    files = subprocess.run(['git', 'ls-files', '*.lean'], cwd=ROOT, capture_output=True, text=True, check=True).stdout.split()
    errs = []
    for f in files:
        p = ROOT / f
        if f.startswith('old/') or not p.exists():
            continue
        src = p.read_text(errors='replace')
        if not re.search(r'ReadFrom|Unfold|^\S*\s*axiom |axiom ', src):
            continue
        entry = 'response.ty' in src or 'ReverseProxy' in src or re.search(r'ServeContent|ServeFile|FileServer', src)
        copy = 'axiom ' in src and 'io.Copy' in src
        if not (entry or copy):
            continue
        code = lnc.strip_comments(src)
        for rx, why in ENTRY:
            for m in rx.finditer(code):
                errs.append(f'{f}:{code.count(chr(10), 0, m.start()) + 1}: {why}')
        for m in AXIOM.finditer(code):
            if COPY.search(m[0]):
                errs.append(f'{f}:{code.count(chr(10), 0, m.start()) + 1}: an axiom that names io.Copy')
    for e in errs:
        print(f'response-readfrom-check: {e}')
    print(f'response-readfrom-check: {"FAILED (%d)" % len(errs) if errs else "ok"} ({len(files)} files)')
    return 1 if errs else 0

if __name__ == '__main__':
    sys.exit(main())
```

## 6. `(*net.ListenConfig).Listen`'s model

The peer port's listener is made with `transport.WithTimeout`, whose path calls `(*net.ListenConfig).Listen`
(`newKeepAliveListener(&lnOpts.ListenConfig, addr)`). Old and new text, as the patch's hunks (`-` old, `+` new, line numbers in the
`@@` lines). `KvRaft/Code/net.toml` has the same two changes as `Net/Code/net.toml`.

```diff
diff --git a/models/net/model.go b/models/net/model.go
index bdc8f3a9136..b59e6fb035e 100644
--- a/models/net/model.go
+++ b/models/net/model.go
@@ -216,6 +216,20 @@ func Listen(network, address string) (Listener, error) {
 		Err: codeKindErr(code, extAnyString())}
 }
 
+// MODEL: ListenConfig.Listen (dial.go) of a configuration with no Control function: Listen's model, of
+// which Go's body is this method on the zero ListenConfig. The other fields change nothing the model
+// says: KeepAlive and KeepAliveConfig are options set on the accepted connections (D24), mptcpStatus
+// chooses the socket's protocol, and the listener is a *TCPListener either way. A Control function would run
+// between socket(2) and bind(2): not modelled (stuck). The context is read only to look a host name up
+// (lookupIPAddr returns before it for an IP literal), and the extension's Listen has no step but at an
+// address of a literal or empty host. A nil lc panics; Go returns a bad address's error first.
+func (lc *ListenConfig) Listen(ctx context.Context, network, address string) (Listener, error) {
+	if lc.Control != nil {
+		stuck()
+	}
+	return Listen(network, address)
+}
+
 // MODEL: Dial (dial.go: Dialer.Dial with the zero Dialer: the address resolved, socket(2),
 // connect(2) and the handshake's wait): for "tcp" and "tcp4" (D23), the extension's Dial (D8,
 // D16); the connection's addresses arbitrary (D18); an error is Go's `&OpError{Op: "dial", Net:
@@ -411,13 +425,21 @@ func codeErr(code uint64, name string) error {
 
 // ---- primitive stubs (trusted; Go bodies for gc builds only) ----
 
-// extListen: the extension's Listen of the address (the listener's id, the result's code).
+// extListen: the extension's Listen of the address (the listener's id, the result's code). Go's
+// ListenConfig.Listen, which the model replaces, written out for "tcp" and the zero configuration (without
+// Multipath TCP).
 func extListen(address string) (int, uint64) {
-	l, err := (&ListenConfig{}).Listen(context.Background(), "tcp", address)
+	ctx := context.Background()
+	addrs, err := DefaultResolver.resolveAddrList(ctx, "listen", "tcp", address, nil)
+	if err != nil {
+		return 0, 3
+	}
+	sl := &sysListener{network: "tcp", address: address}
+	l, err := sl.listenTCP(ctx, addrs.first(isIPv4).(*TCPAddr))
 	if err != nil {
 		return 0, 3
 	}
-	return detach(l.(*TCPListener).fd)
+	return detach(l.fd)
 }
 
 // extDial: the extension's Dial of the address (the end's id, the code).
```

```diff
diff --git a/Net/Code/net.toml b/Net/Code/net.toml
index dcc00935704..41ccdb95865 100644
--- a/Net/Code/net.toml
+++ b/Net/Code/net.toml
@@ -34,7 +34,7 @@ translate = ["!*", "Conn", "Listener", "Addr", "Error",
   "TCPListener", "TCPListener.ok", "TCPListener.Accept", "TCPListener.Close", "TCPListener.Addr",
   # go-chord's `TCPTransport.listen` calls `AcceptTCP` (H5, notes/hub-requests.md)
   "TCPListener.AcceptTCP",
-  "netFD", "ListenConfig", "KeepAliveConfig", "mptcpStatusListen",
+  "netFD", "ListenConfig", "ListenConfig.Listen", "KeepAliveConfig", "mptcpStatusListen",
   # (grpc-model M2, 2026-12-02) the type `Dialer` (not its methods: `DialContext` stays names only),
   # which grpc's dial path builds (`(&net.Dialer{}).DialContext`, `models/grpc/model_clientconn.go`
   # `dialAddr`), so that it is translated, not axiomatized (G0's gate, notes/grpc-model-proof-plan.md §8)
@@ -82,7 +82,7 @@ replaces = ["netFD.Read", "netFD.Write", "netFD.Close", "netFD.closeWrite",
   "setReadBuffer", "setWriteBuffer", "setKeepAlive", "setLinger", "setNoDelay",
   "setKeepAliveIdle",
   "TCPListener.accept", "TCPListener.close",
-  "Listen", "Dial", "DialTimeout", "TCPAddr.String",
+  "Listen", "ListenConfig.Listen", "Dial", "DialTimeout", "TCPAddr.String",
   "sysListener.listenUDP", "UDPConn.readFrom", "UDPConn.writeTo", "UDPAddr.String"]
 
 # `net`'s other package variables (the DNS configuration, the error values, the address constants,
```

```diff
diff --git a/KvRaft/Code/net.toml b/KvRaft/Code/net.toml
index 899d9c1bfeb..e2d3f840eed 100644
--- a/KvRaft/Code/net.toml
+++ b/KvRaft/Code/net.toml
@@ -35,7 +35,7 @@ translate = ["!*", "Conn", "Listener", "Addr", "Error",
   "TCPListener", "TCPListener.ok", "TCPListener.Accept", "TCPListener.Close", "TCPListener.Addr",
   # go-chord's `TCPTransport.listen` calls `AcceptTCP` (H5, notes/hub-requests.md)
   "TCPListener.AcceptTCP",
-  "netFD", "ListenConfig", "KeepAliveConfig", "mptcpStatusListen",
+  "netFD", "ListenConfig", "ListenConfig.Listen", "KeepAliveConfig", "mptcpStatusListen",
   # (grpc-model M2, 2026-12-02) the type `Dialer` (not its methods: `DialContext` stays names only),
   # which grpc's dial path builds (`(&net.Dialer{}).DialContext`, `models/grpc/model_clientconn.go`
   # `dialAddr`), so that it is translated, not axiomatized (G0's gate, notes/grpc-model-proof-plan.md §8)
@@ -83,7 +83,7 @@ replaces = ["netFD.Read", "netFD.Write", "netFD.Close", "netFD.closeWrite",
   "setReadBuffer", "setWriteBuffer", "setKeepAlive", "setLinger", "setNoDelay",
   "setKeepAliveIdle",
   "TCPListener.accept", "TCPListener.close",
-  "Listen", "Dial", "DialTimeout", "TCPAddr.String",
+  "Listen", "ListenConfig.Listen", "Dial", "DialTimeout", "TCPAddr.String",
   "sysListener.listenUDP", "UDPConn.readFrom", "UDPConn.writeTo", "UDPAddr.String"]
 
 # `net`'s other package variables (the DNS configuration, the error values, the address constants,
```

Its spec, proved from the model's body (`Net/Proof/net/ListenConfig__Listen.lean`):

```diff
diff --git a/Net/Spec/net/ListenConfig__Listen.lean b/Net/Spec/net/ListenConfig__Listen.lean
new file mode 100644
index 00000000000..d7c427942e9
--- /dev/null
+++ b/Net/Spec/net/ListenConfig__Listen.lean
@@ -0,0 +1,42 @@
+/-
+`(*net.ListenConfig).Listen(ctx, nw, a)` over the net extension: with no `Control` function, as `net.Listen(nw, a)`
+(`Net/Spec/net/Listen.lean`, whose header explains the premises), whatever the context and the other fields.
+-/
+module
+
+public import Net.Proof.net.Base
+
+@[expose] public section
+
+noncomputable section
+
+namespace Perennial
+
+open Iris Iris.BI Net
+
+namespace net
+
+section spec
+variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
+variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
+variable [sem : go.Semantics]
+variable [package_sem' : net.Assumptions]
+
+/-- See the file header. -/
+abbrev ListenConfig.Listen.spec : Prop :=
+  ∀ (lc : Loc) (v : net.ListenConfig) (dq : DFrac) (ctx : GoInterface) (nw : GoString), v.Control' = func.nil → tcpNet nw →
+    ∀ (a : GoString),
+  {{ isPkgInit (PROP := IProp GF) pkg_id.net ∗ lc ↦{dq} v ∗ ⌜listenOk a = true⌝ ∗
+      (|={⊤,∅}=> lisToks (extGlobalGS netExt (G := hG.goose_globalGS)) a ∗
+        (lisToks (extGlobalGS netExt (G := hG.goose_globalGS)) a ={∅,⊤}=∗ True)) }}
+    (App (App (App (Val (lc @!! go.GoType.PointerType ListenConfig.ty @!! go!"Listen")) (Val #ctx)) (Val #nw)) (Val #a))
+  {{ (li : GoInterface) (err : GoInterface), RET (PairV #li #err);
+      lc ↦{dq} v ∗
+      ((⌜err = interface.nil⌝ ∗ ∃ l, isListener li l ∗ netLis (extLocalGS netExt (L := hG.goose_localGS)) l a true ∗
+        netLisOn (extLocalGS netExt (L := hG.goose_localGS)) l a) ∨
+      (∃ x, netAddr x ∗ resErr (some .sys) go!"listen" interface.nil x none (fun _ => True) err)) }}
+
+end spec
+
+end net
+end Perennial
```

Limits of the model:

* `Control` not nil: stuck, so a proof must show it is nil. etcd's `WithSocketOpts` sets it when a socket option is on.
* The fields `KeepAlive`, `KeepAliveConfig` and the Multipath TCP setting have no effect in the model.
* The context is ignored. In Go only the lookup of a host name reads it, and the net extension's `Listen` steps only at an address with
  a literal or empty host. The second reviewer ran `tcp` and `tcp4` with nil and cancelled contexts, odd keep-alives and Multipath
  TCP on and off (`listenconfig/lc_test.go` beside this file): 20 of 20 runs as the model says.
* A nil `lc` panics in the model. Go returns the error of a bad address first.
* `extListen`, the compiled stand-in of the extension's operation, called the method the model now replaces, so its body is written
  out from Go's.

It was built together with `serve-proposal.patch`; its rows are in part 8.

## 7. The attacks

Two independent reviews and the author's reading. Each was run on the real servers, 20 of 20 times.

| # | what the connection does | what the server does | state |
|---|---|---|---|
| 1 | `Read` returns `0, io.EOF` inside a body, then more bytes | http parses the rest of the body as a request nobody sent | excluded: `connReadOk`, `io.EOF` is final |
| 2 | `Read` returns an `http2.StreamError` | grpc resets the stream and goes on; the client retries, and one `Invoke` runs the handler twice | excluded: `connErrOk`, an `*net.OpError` or `io.EOF` |
| 3 | the header's `Write` fails, then `ReadFrom` succeeds | `(*response).ReadFrom` ignores the error, and the client reads the body as the response | **not excluded; a stated limit** |
| 4 | it has a method `PassServerTransport` that panics | grpc calls it (`server.go:1014`) and panics | excluded: `connOptOk`, the method is absent |

Tests: 1 to 3 in `examples/stdlib/servelis/{errors,readfrom}_test.go`; 4 in `passservertransport/` beside this file
(`run.sh`), since its type must be inside grpc's module, of which the script makes a temporary copy.

**On 3.** It needs no odd type: a plain `*net.TCPConn` whose write deadline has passed when the header is written, and which
another goroutine clears before `ReadFrom`, does it. The contract lets any thread set a deadline, as Go does. The clause that `ReadFrom`
comes with the `*net.TCPConn`'s `Write` excludes only a `Write` of the type's own that fails by itself. It is not needed while the
limit stands; it is kept because it makes the axiom claim less.

The axiom is claimed of no handler that reaches `(*response).ReadFrom`, and says so. It is not refuted by one, because no proof runs the
method. What was checked, by searching the text of the translations, specs, proofs and axioms (this repository and Perennial):

* `*http.response` has `ReadFrom` in its method set and no `MethodUnfold` for it, in the main tree and in `Net/`. No axiom or
  spec names it. A call through `io.ReaderFrom`, or from `io.Copy`'s translated body, resolves to that missing entry.
* `io.Copy.spec` excludes a destination that is an `io.ReaderFrom`; `io.CopyN`'s two specs one that has `ReadFrom`. The other specs
  are of `io.Discard` or a file. `io.CopyBuffer` has no spec. No axiom names any of the three.
* `http.ServeContent`, `ServeFile` and `ServeFileFS` have names only. `httputil.ReverseProxy` is not translated.
  `bufio.Writer.ReadFrom` and `bufio.Reader.WriteTo` have no entry.

`etc/response-readfrom-check.py` fails if an entry of the method, of `ServeContent` and the like, or of `ReverseProxy` appears, or an
axiom that names `io.Copy`. It reads text, so it misses an axiom that reaches one of them only through a definition.

## 8. Trust rows

Measured on the base commit with both patches applied; the old values are `p2-su-next`'s at `9b85bf6fa36`, the base commit's first parent: the full build passes (85743 jobs). `etc/gates.sh` fails on `tcb`, its collections and `pin`, and on nothing else. Each
old value below is the one posted for `p2-su-next`. **70 rows change, one axiom and its opaque body are new, and one of each is gone:**

```
new:  axiom http.ServerServe_implOk    opaque Perennial.net.http.Server.Serve.impl
gone: axiom http.Serve_implOk          opaque Perennial.net.http.Serve.impl
```

The cause was found by comparing, for each axiom, the hash of every definition it reaches in the two trees. Only the first row's statement changes in a hand-written definition.

| rows | cause | effect |
|---|---|---|
| 1 | `grpcServeTok` has a third form, `grpcServeTokLis`, and with it the contract | claims more: the precondition admits more listeners |
| 40 | generated: `net/http`'s `Assumptions` and `Server`'s type (`Server.Serve` pinned, `Serve` translated); 16 of them also `net/http`'s initialization, which now names `log`'s | same claim over a class that says more |
| 29, and all the rows above | generated: `net`'s class holds the body of `ListenConfig.Listen` (part 6) | same claim over a class that says more |

So part 6 alone accounts for 29 rows; without it the others still change.

**Signs** (`etc/polwalk.py grpcServeTok lisServe connMethodsOk httpSrvCfgOk`, all 324 axioms): two axioms reach them, `grpc.Server.Serve.wp_proof` and `http.ServerServe_implOk`, at `-` only
(received, never claimed). None is reached inside an invariant.

`grpcServeTok` (name, old, new):
```
grpc.Server.Serve.wp_proof 6778123118267202949 14663009177799911699
```
`net/http`'s generated definitions:
```
EtcdServer.leaseTimeToLive.implOk 193657149625632810 10666863264340233802
EtcdServer.leaseTimeToLive.implOk_peerProto 12843284939884407678 4660584161717896818
EtcdServer.monitorClusterVersions.implOk 6337268026997700240 12401383364969085252
EtcdServer.monitorStorageVersion.implOk 474350377116055540 4254599526721685824
Perennial.net.http.ReadResponse.wp_proof_resp 1745771760898444178 1677097414588235752
Perennial.net.http.Serve.wp_proof 15945586030356890147 12843049857020173301
Perennial.net.http.ServeMux.ServeHTTP.wp_proof 413614338830422995 14503581444787496453
bootstrap.wp_proofOne 6815657082660583030 3111279467747936634
bootstrap.wp_proofRestart 10609099238804917318 10601205991730425938
bootstrap.wp_proofUnserved 13224778851197382811 9967833000252632523
bootstrap.wp_proof_dist 5055480188505615090 15729081680504230038
http.ClientGet_implOk 5814865844614668936 6038412349236576908
http.CloseIdleConnections_implOk 16665761717057829270 14219758043334904328
http.Error_implOk 6538480867197856083 1073103836033348797
http.Flush_implOk 2652189255432775493 2679930474254078567
http.HandleFunc_implOk 8747592970925101503 17315872830597447757
http.Handle_implOk 11107775038705978089 16417417624307806859
http.NewRequest_implOk 6007277827789028351 9894346848017584945
http.NewServeMux_implOk 8545020425269532568 426715119731874526
http.ReqBodyClose_implOk 1319272778470756329 16966226615662971615
http.ReqContext_implOk 14380580897089304657 7060950569264440747
http.RespCloseAny_implOk 8380185000277107222 1862366724446541304
http.RespClose_implOk 11140614294490959366 6753034290877814740
http.RespHeader_implOk 9510834049192111688 893404074781819938
http.WithContext_implOk 16070133181882472722 9437905066011636044
http.bodyRead_implOk 1667472536216908274 8904366206421812680
http.bodyStreamRead_implOk 7958119029836722060 14243828010039498070
http.mux_handlerOk_okP 367418803936108946 6410944826006079548
http.requestTooLarge_implOk 1555857578431230772 14858440251498357322
http.respRead_implOk 13117594921806382141 16472416807690873527
http.respWriteHeader_implOk 10693027761194224699 2375661296030499529
http.respWrite_implOk 1928188100908996117 12803666403290286647
leasehttp.ClientDo.implOk 13607510879857225727 13502050429479066975
otelgrpc.NewServerHandler.implOk 2851230818501681631 7766699860520136093
probing.NewHandler.implOk 18347810541444183883 14929581108466353511
rafthttp.addPeerToProber.implOk 7752045336628765954 4669416557310130298
storage.NewBackendQuota.wp_proof 11561677301911437554 4995526483095302
storagefeature.defaultFeatureSupportChecker.CheckClient.implOk 17001767069825181003 12080766832222740165
transport.NewTimeoutTransport.implOk 11137816158578094010 16936100865394637716
v3rpc.logUnaryRequestStats.implOk 17864356087311125203 16386447956572042555
```
`ListenConfig.Listen` alone:
```
AlarmMember.String.implOk 15783529964891505652 4153566087764487178
Perennial.raxos.msg.pbDecideRequestT_reqReg 8581558407322868207 3452945385136756941
Perennial.raxos.msg.pbDecideResponseT_repReg 273211727280347317 3263506853543830847
Perennial.raxos.msg.pbDecisionsT_reqReg 8287145538462714934 18323835966297996940
Perennial.raxos.msg.pbEmptyT_repReg 13579597550538414580 16198296099455636570
Perennial.raxos.msg.pbProposerMessageT_reqReg 19186446322707045 7175381933004338731
Perennial.raxos.msg.pbRecorderResponseT_repReg 15859401411486753477 15366466054963099059
RangeRequest.String.implOk 5980989481163292013 8613621616920804111
auth.authStore.AuthInfoFromTLS.implOk 15075413939308232766 5345834960214208624
auth.newTokenProviderJWT.implOk 6500512556382501624 17559607814752875582
auth.redactToken.implOk 9062254670330076454 1111438808053208380
bridge.New.wp_proof 6414443737178495962 1863196783440340688
bridge.bridge.Blackhole.wp_proof 6369047951511818993 770540434260641535
bridge.bridge.DropConnections.wp_proof 10451674513830827831 9600228635231211649
bridge.bridge.Unblackhole.wp_proof 1835071583338544369 12072294948093506563
grpc.ClientConn.Invoke.wp_proof 17541209895740511848 2613544441905344730
grpc.ClientConn.NewStream.wp_proof 6539289316462539267 1197146708244412117
grpc.WithKeepaliveParams.wp_proof 1286529530176857351 10263676317776757481
grpc_prometheus.NewServerMetrics.implOk 3888119514242489233 7314644580241853003
grpc_prometheus.ServerMetrics.InitializeMetrics.implOk 7777361375706003256 3287134036245421722
grpc_prometheus.ServerMetrics.StreamServerInterceptor.implOk 3997625729784311470 11130426149662929912
grpc_prometheus.ServerMetrics.UnaryServerInterceptor.implOk 7063795926596824752 9046344212650705058
membership.RaftCluster.String.implOk 16626511724129195254 11999329785342628608
netutil.normalizeHost.implOk 10665481125517251591 14153191260175186377
pbTxnRequestT_reg 13840729192601575774 17459236498281374192
streamKeyFromCtx.implOk 1132776832556162526 11919462996692627956
txn.WarnOfExpensiveRequest.implOk 8761204170492549589 6896186580203070419
txn.WarnOfFailedRequest.implOk 15490797020344157899 168075709228265057
txnRequestStringer.String.implOk 9699837675424183392 15249273666133943786
```
No baseline was updated.

## 9. Pin findings

6 new, all of one cause:

```
unpinned grpc.Server.Serve.wp_proof *net.TCPConn.ReadFrom
unpinned grpc.Server.Serve.wp_proof *net.TCPConn.SyscallConn
unpinned grpc.Server.Serve.wp_proof *net.TCPConn.WriteTo
unpinned http.ServerServe_implOk *net.TCPConn.ReadFrom
unpinned http.ServerServe_implOk *net.TCPConn.SyscallConn
unpinned http.ServerServe_implOk *net.TCPConn.WriteTo
```

The contract lets a connection promote the `*net.TCPConn`'s own `ReadFrom`, `WriteTo` and `SyscallConn` (`connPromoted`), so the
axioms' statements name those three table entries, and no class pins them: the net model does not translate them. The
contract says of them only that the wrapper's method is the TCP connection's. Proposed handling: six lines in `etc/pin-baseline.txt`, with
that reason. The baseline only shrinks by its own rule, so adding lines is a decision for the reviewers. The other way is to give the
three methods a body in `models/net`, which is more trusted code. Not done, either way.

## 10. Not proved, or known by reading only

* That the two servers use a listener and a connection only as the contract's header lists: by reading go1.27.3's and grpc v1.84.0's source. The Go
  tests cover the cases found, not the absence of others.
* The witness of `ServerServe_implOk` returns an error at once. It shows that the statement has a model, and nothing about serving.
  grpc's axiom has none, as before.
* The seals of `lisServe` and `netListenerServe` are checked by `etc/import-all-check.py`, not by Lean.
* `ErrorLog` nil: `Serve` logs through the standard logger, and a program that gave it a panicking writer makes `Serve` panic. The old
  axiom had the same gap.
* `httpSrvCfgOk` asks for a logger whose `isDiscard` is set. No law yet gives that of `log.New(io.Discard, "", 0)`, which `embed` uses.
* The server is `Serve`'s for good: no proof about `srv.Shutdown` or `srv.Close`, which `embed` calls when it stops.
* A TLS connection does not meet the contract: its error types and `ConnectionState` are excluded. `serve.go:283` (TLS) is not covered.
* Nothing is claimed of a handler that reaches `(*response).ReadFrom` (part 7).

