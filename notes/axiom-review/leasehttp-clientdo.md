# Review: `leasehttp.ClientDo.wp_proof`, `Client.Do` of leasehttp's client (T1 (A) of `notes/ttlhttp-plan.md`, 2026-12-05)

**Target.** `axiom leasehttp.ClientDo.wp_proof : leasehttp.ClientDo.spec`
(`Proof/go_etcd_io/etcd/server/v3/lease/leasehttp/ClientDo.lean`; statement and `leasehttp.doReq`, `leasehttp.doResp` in
`Spec/go_etcd_io/etcd/server/v3/lease/leasehttp/ClientDo.lean`), branch `ttlhttp/2026-12-05` at `42d16b68e6`. Read with
the HTTP boundary (`Proof/net/http/Boundary.lean`: `roundTripperOk`, `clientAt`, `redirLastOk`, `ClientGet_spec`,
`namesOnlyReq`, `Proto.namesOnlyOk`, `httpProtoAt(G)`, `respAt`, `respReader`, `errStrOk`, `streamHas`,
`NewRequest_spec`; `Axioms.lean`), the context vocabulary (`v3rpc.ctxDoneErr`, `v3rpc.ctxCauseOk` in
`SrvCtxWeak.lean`, `http.netCtxOk` in `NetCtx.lean`), `leasehttp.notLeaseNotFound` (`RenewErr.lean`), the net
extension's protocols (`GooseLang/Ext/Net/Proto.lean`) and `leasehttp.RenewHTTP.spec`'s docstring (its earlier
refutations), against go1.27.3 `net/http` (`client.go:176-310, 603-767`, `transport.go`, `transfer.go`) and etcd's
`server/lease/leasehttp/http.go` at the etcd pin. By the `axiom` skill, for coordinator-E (#89).

**Claims.** Of `c.Do(r)`, `c` leasehttp's client (`clientAt c rt 0 cr`, `redirLastOk cr`, `rt` a `*http.Transport`),
`r` built by `NewRequest`, `Header.Set`, `WithContext(ctx)` (`doReq`: `reqOwn`, `reqStream r K`, `reqCtx`, and the
context facts `ctxDoneErr`, `netCtxOk`, `ctxCauseOk`):
- (a) no panic; (b) exactly one of an error and a response; (c) an error is `errStrOk` and `notLeaseNotFound`
  (`errors.Is(err, lease.ErrLeaseNotFound)` returns, `false`); (d) a response is the host protocol's answer to `R`
  (status, `□ ∃ w, resp R γk st w`, headers `rhdr`/`srvView`, a body reader at `[]`, the right to close it), a `3xx`
  included, not followed; (e) the request (`reqOwn`, `reqStream`) and, in form 1, the ticket are consumed.
- **Form 1** (at a protocol): `roundTripperOk H rt`, `httpProtoAt R.host (H.proto R.host)`, `□ req R γk`,
  `reqSendOk H R γk K`, `reqTicket γk`, **any body `K`**, fixed or streamed.
- **Form 2** (names-only): `namesOnlyReq R`, a fixed body, no fact of the host; post `∃ H' γk, doResp H' R γk resp err`.

**Evidence.** `examples/axiomcx/leasehttpclientdo/` (`cd examples && GOTOOLCHAIN=go1.27.3 go test -count=1 -v
./axiomcx/leasehttpclientdo/`, 2026-12-05: **PASS**, every test; the three programs panic 10 of 10 runs each,
`-count=10 -run TestMain`). The client is leasehttp's (`NewClient`, `Post`: `NewRequest`, `WithContext`, `Header.Set`,
`Do`), over `&http.Transport{}` or `rafthttp.NewRoundTripper`'s, against real `http.Serve` on loopback.

| test | measured |
|---|---|
| `TestRedirects` | `301`/`302`/`303`/`307`/`308` with `Location: /target`, a `302` without `Location`, a `307` to another host: `resp`, `nil`, the `3xx`, its body readable; `/target` requested 0 times. Unparsable `Location` (`http://[::1`): `*url.Error > *errors.errorString` ("failed to parse Location header"), `resp` nil |
| `TestErrors` | refused (`*url.Error > *net.OpError > *os.SyscallError > syscall.Errno`); cancelled before `Do` and while awaiting headers (`context canceled`); `WithTimeout` expiring (`*url.Error > context.deadlineExceededError`); etcd's `cancellableContext` (copied from `v3rpc/interceptor.go:270`) cancelled with `ErrGRPCNoLeader` before or during the call, and `WithTimeout` children of it (LeaseRenew's/leaseTimeToLive's `cctx`), done or cancelled in flight (`context canceled`: the child's `Err()` is `ErrGRPCNoLeader`, its cause `Canceled`, and `Do` returns the cause); `TimeToLiveHTTP` and `RenewHTTP` themselves at those contexts. Every one: a `*url.Error`, `resp` nil, `Error()` returns, `errors.Is(err, lease.ErrLeaseNotFound)` `false` |
| `TestLateCancel` | a context cancelled (`ErrGRPCNoLeader`) after the headers: `Do` returned the `200`; the body read then fails with `context canceled` |
| `TestValueKeys` | a context whose `Value` panics at every key but `&cancelCtxKey` (a `*int`), `httptrace.clientEventContextKey`, `nettrace.TraceKey`, `nettrace.LookupIPAltResolverKey`: `Do` returns (success, refused, cancelled); keys read are only those. net/http's `tLogKey{}` (`transport.go:3149`) is read only under the constant `debugRoundTrip = false` (`:3056`) |
| `TestMainStreamErr` | **panics** (F1) |
| `TestMainStreamClose` | **panics** (F2), in `net/http.(*transferWriter).writeBody` → `(*readTrackingBody).Close` on the transport's writeLoop goroutine |
| `TestMainRawAddr` | **panics** (F3) |
| `TestFixedBodyNoProgramError` | F1's server and protocol with a fixed body: a `200`, no error |

## Verdict: needs narrowing (two findings against the text as drafted; no change applied)

Form 1 is false for a **streamed** body (F1, F2); form 2 is false at an address whose net protocols are not HTTP's (F3).
Neither reaches leasehttp's own calls: both senders use a fixed body (`bytes.NewReader(lreq)`), and etcd posts only to
members' peer URLs. With the two narrowings below, every other attack failed. Lean derivations are sketched, not built
(the review was asked for without in-tree Lean edits); each uses only specs that exist today, listed below.

### F1: a streamed body's reader error comes back as `Do`'s error (form 1; claim (c) false)

`streamReaderOk` lets a body's `Read` return any error (`err = e → Φ` only constrains `io.EOF`). Go's transport
returns a request body's read error as the round trip's error (`request.go:775` wraps it in `requestBodyReadError`,
which the writeLoop unwraps, `transport.go:2837`), and `Do` wraps it in a `*url.Error`. A reader failing with
`lease.ErrLeaseNotFound` makes `Do` return `Post "...": lease not found`, for which `errors.Is(err,
lease.ErrLeaseNotFound)` is `true`: `notLeaseNotFound` is false of it. (`roundTripperOk` is not affected: its error
arm is the opaque `netErr`, whose docstring already says it may wrap the request body reader's errors.)

**Program** (`MainStreamErr`): `http.Serve` at `HAddr1` with a handler that reads the body; a gRPC `Echo` handler (its
run context is what has `ctxCauseOk`, as in `renewhttpanyurl`) builds leasehttp's client over
`rafthttp.NewRoundTripper`'s round tripper, `NewRequest("POST", url, errReader{})` with `url` from `types.NewURLs` and
`url.URL.String`, sets `Content-Type` and `X-Stream: 1`, `WithContext(ctx)`, `Do`, and panics if
`errors.Is(err, lease.ErrLeaseNotFound)`. Go: panics, 10/10.

**Derivation (sketch).** `H := fun _ => P` with `P.req := True`, `P.resp := True`, `P.rhdr := True`, `P.sreq := True`,
`P.streamed R := hdrGet R.hdr "X-Stream" ≠ ""` (so `P.namesOnlyOk`: names-only requests carry only `Content-Type`/
`Authorization`; `P.srvOk` trivially); `http_set_proto` at `HAddr1` (`addrUnset` from the start resources) gives
`httpProtoAtG`, `netAddrLit` gives `proxyOk`; `rafthttp.NewRoundTripper.spec` (quantified over every `H`) gives
`roundTripperOk H rt` and the `*Transport` type; `NewRequest_spec` at `K = .stream (fun _ => True) (fun _ => True)`
with `streamHas` proved of `errReader` (its `Read` returns `0, ErrLeaseNotFound`, `p` unchanged); `HeaderSetPtr_spec`
twice, `WithContext_spec`; `reqSendOk` (`streamed R`, `R.body = []`, `□ sreq`); a fresh `reqTicket`; the gRPC run
context's `ctxDoneErr`, `netCtxOk`, `ctxCauseOk`; then form 1, and `notLeaseNotFound` with `errors.Is`'s spec makes the
panic branch unreachable. The server side as in `renewhttpanyurl` (`Serve_ok`, a handler that reads its body).

### F2: a streamed body's `Close` runs on the transport's goroutine (form 1; also `roundTripperOk`, `NewRequest_spec`)

`NewRequest` keeps a body that is an `io.ReadCloser` as it is, and the transport closes the request body after
writing it (`transfer.go:392-394`, `writeBody`, on `persistConn.writeLoop`'s goroutine; on error paths
`req.closeBody()`, `transport.go:617-827`; `Do` itself on a `301`-`303` hop, `client.go:765`). Nothing in the
HTTP boundary specifies that `Close`: `streamHas` speaks of `Read` only. A reader whose `Close` panics meets
`streamHas`, and the program crashes (`MainStreamClose`, as `MainStreamErr` with `&panicCloser{}`: 10/10). The same
program with `RoundTrip` in place of `Do` refutes `roundTripperOk` (`RoundTrip`'s triple, same premises but `reqCtxBg`),
a pre-existing hole of the boundary, not of this axiom. No proved code passes a program-made streamed body: rafthttp's
snapshot sender's reader (`createSnapBody`) closes safely.

### F3: the names-only request reaches a raw TCP program (form 2; also `RenewHTTP.spec`, `promoteHTTPOk`)

Form 2 takes no fact of `R.host`. The net extension lets a program set an address's protocols to its own
(`addr_set_proto`: `addrProto a P Q`, `P` what dialers write), listen, accept and read with `protoPrefix P` of the bytes
read. `Do`'s connection is outside the extension (the axiom does no `dial_au`), so the raw program's proof is not told
of it, but in Go it accepts it and reads `POST /leases HTTP/1.1...`. `Proto.namesOnlyOk` binds only HTTP protocols
(`httpProtoAtG`); a raw address has none.

**Program** (`MainRawAddr`): a raw TCP listener at `RAddr3`, each accepted connection read once and checked to be a
prefix of `"HELO"` (else a panic); a gRPC `Echo` handler calls `Do` names-only (`POST`, `Content-Type`, a
`*bytes.Buffer` body, `&http.Transport{}`) to `http://RAddr3/leases`. Go: the raw goroutine panics, 10/10.

**Derivation (sketch).** `addr_set_proto` at `RAddr3` with `P cn ext := ⌜ext = "HELO"⌝`; `net.Listen`, `Accept`,
`Read` (`read_au`: `recvTokL`, then `protoPrefix P cn R`) prove the check; form 2 needs only `namesOnlyReq R`
(`POST`, keys `[Content-Type]`), `readerHas` of the buffer, the gRPC context's facts. In a single-process closed
theorem `addrsUnclaimed` (b) is the premise in question: its text lists the connections made "through operations ...
specified at a trust boundary", which `Do` is; in the multi-machine (`Robust`) line nothing excludes it.

This is the HTTP analogue of grpc's preface at a raw address (`notes/axiom-review/grpc-preface-anyaddr.md`: F2 fixed it
for HTTP addresses only, F1, the root cause, is #81's). `leasehttp.RenewHTTP.spec` (a per-function axiom on `lean`) has
the same hole today; so does `promoteHTTPOk` (any URL).

## Proposed text (not applied)

Form 1 at a fixed body (what both senders pass), as form 2 already is:

```lean
  (∀ (H : http.HttpNet GF) (c : Loc) (rt : GoInterface) (ti : GoInterfaceOk) (cr : GoFunc)
      (r : Loc) (R : http.HReq) (γk : GName) (bs : List w8) (ctx : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)),
    rt = GoInterface.ok ti → ti.ty = go.GoType.PointerType _root_.Perennial.net.http.Transport.ty →
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗ http.clientAt c rt (W64 0) cr ∗
          http.redirLastOk cr ∗ http.roundTripperOk H rt ∗ leasehttp.doReq r R (.fixed bs) ctx cd ∗
          http.reqSendOk H R γk (.fixed bs) ∗ http.reqTicket γk ∗
          http.httpProtoAt R.host (H.proto R.host) ∗ □ (H.proto R.host).req R γk }}
        ...
```

Form 2 at an HTTP address (any protocol `P`; `httpProtoAt` also gives `proxyOk`, so the bytes go to `R.host`):

```lean
  (∀ (c : Loc) (rt : GoInterface) (t : Loc) (cr : GoFunc) (r : Loc) (R : http.HReq) (bs : List w8)
      (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (P : http.Proto GF),
    rt = GoInterface.ok ⟨go.GoType.PointerType _root_.Perennial.net.http.Transport.ty, #t⟩ →
    http.namesOnlyReq R →
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗ http.clientAt c rt (W64 0) cr ∗
          http.redirLastOk cr ∗ leasehttp.doReq r R (.fixed bs) ctx cd ∗ http.httpProtoAt R.host P }}
        ...
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          ∃ (H' : http.HttpNet GF) (γk : GName), leasehttp.doResp H' R γk resp err }})
```

(With `httpProtoAt R.host P` the post could be `∃ γk, leasehttp.doResp ⟨fun _ => P⟩ R γk resp err`; the `∃ H'` is kept
as the minimal change.) If no user of form 2 is planned in this stage (TimeToLiveHTTP uses form 1), dropping form 2 is
simpler; `RenewHTTP`'s callers have the leader's peer URLs as `raftProto` addresses once T4's cluster law is in.

For F2 beyond this axiom: `streamHas` (or `NewRequest_spec`'s stream case) should state the reader's `Close`, e.g.
"not an `io.ReadCloser`, or `□` a WP of `Close` from any goroutine, any number of times". For F3 beyond it:
`RenewHTTP.spec` and `promoteHTTPOk` need the same host premise (or a law that every address's dialer protocol admits
HTTP requests, which raw protocols would then have to meet). Both for coordinator-E.

## Attacks that failed

1. **Redirects** (`client.go:640-735`). A `3xx` with `Location`: `req.URL.Parse(loc)`, a new hop request built (for
   `307`/`308` `ireq.GetBody()` is called: `NewRequest`'s snapshot of a `*bytes.Buffer`/`*bytes.Reader`, no I/O), then
   `CheckRedirect`, which `redirLastOk` pins to returning `ErrUseLastResponse`'s value, compared with `==`: `resp, nil`,
   the body open, nothing sent (measured: `/target` 0 times; a `307` to another host likewise). No `Location`: returned
   before `CheckRedirect`. Unparsable: a `*url.Error`, the response closed, `nil` returned. The `3xx` is the handler's
   answer to `R`, so `□ resp R γk st w` and the headers are `RoundTrip`'s. A wrapped sentinel (the Go-1 path that
   returns both) has no `redirLastOk` (`notes/axiom-review/http-clientget.md`, attack 1). Failed.
2. **A response and an error together.** Only on the Go-1 `CheckRedirect` path (excluded) or a `RoundTripper` that
   returns both (`send` drops the response, `client.go:268-271`; `*Transport` never does); `send` turns `nil, nil` into
   an error and a nil `Body` into an empty one. Measured on every case: exactly one. Failed.
3. **The errors and `notLeaseNotFound`** (fixed body). The tree under `*url.Error` (`Unwrap`) is net/http's and net's
   (`*net.OpError`, `*os.SyscallError`, `syscall.Errno`, `*errors.errorString`, `net/http`'s `nothingWrittenError` etc.)
   or the context's cause. Their `Is` methods (`syscall.Errno.Is`, `net.canceledError.Is`, `(*net.timeoutError).Is`,
   `(*http.timeoutError).Is`, `(*http.ProtocolError).Is`) compare with their own sentinels and never panic; the cause is
   `Canceled`, `DeadlineExceeded` or `ErrGRPCNoLeader` (`ctxCauseOk`), whose `*status.Error.Is` type-asserts its target
   and answers `false`. `ErrLeaseNotFound` is held only by `lease` and its importers; no fixed body has a reader of the
   program's. Measured on 13 cases (table). Failed (but F1 with a streamed body).
4. **The timeout contexts.** `WithTimeout` of a context that stores `ErrGRPCNoLeader` (etcd's `cancellableContext`,
   `Err()` its reason): the child's `Err()` is `ErrGRPCNoLeader`, its cause `Canceled`; the transport works on its own
   `WithCancelCause(req.Context())` and returns `context.Cause` of it (`transport.go:675, 698`), so `Do` returned
   `context canceled`, never the no-leader error; either is allowed. Done before the call (`propagateCancel` calls `Err`
   and `Cause` synchronously: `ctxDoneErr`'s `"#HErrDone"`, `ctxCauseOk`), cancelled in flight, expired: measured.
   Re-opening `RenewHTTP.spec`'s refutations: `Value` panics (T-h0) is closed by `netCtxOk` plus `"#HValue"`, and
   `TestValueKeys` shows `Do` reads no other key (`tLogKey` is behind a `false` constant); `AfterFunc` (T-h5) and a nil
   `*cancelCtx` by `"#HParentCC"`/`madeCancelCtx`; a cause whose `Is` panics (T-k) by `ctxCauseOk`. A context whose found
   `*cancelCtx` stores a program error in `err` (with a context-error `cause`) meets `ctxDoneErr` (`madeCancelCtx` says
   nothing of `err`) and would reach `Do`'s error through the dial's `mapErr(ctx.Err())`, but needs a program-made
   `ctxCauseOk`, which only grpc's run contexts, etcd's cancellable context, the tracer's `WithValue` links and
   `wp_WithTimeout_weak` give (`SrvCtxWeak.lean:63-96`): none stores such an error. Failed.
5. **`Do` returning a response for a done context** (the docstring's "a cancelled or expired call returns a `*url.Error`
   ..., never a response"): false of a context cancelled after the headers (`TestLateCancel`), but the post does not say
   it; the body read then fails with the cause, which `respRead_spec` allows (`errStrOk`). A docstring correction only.
6. **The response headers** (`respAt ... rhdr ∧ srvView`): `Do` does not touch `resp.Header` (no `Jar`, no `Timeout`
   wrapper); a `3xx`'s headers are the handler's (measured `Location`). As `roundTripperOk`'s. Failed.
7. **Names-only `∃ H'`** (form 2, at an HTTP address). Every HTTP address's protocol admits the request
   (`namesOnlyOk` in `httpProtoAtG`) and the server's own answers (`srvOk`), so a witness exists; at any other host the
   post is still satisfiable by a trivial network (`resp`, `rhdr` all `True`) and `respRead_spec` holds of every
   network, so the existential gives a caller no content beyond Go's typing of a response. The response claim survives;
   the request side does not (F3).
8. **`reqOwn` not returned.** The weaker direction: Go may still read the body (writeLoop) and the request after `Do`
   returns, and net/http's documentation forbids reusing it until the body is closed. `RoundTrip`'s post returns it
   (pre-existing), but `reqRestRaw` is opaque with no law that extracts the body's buffer. Failed.
9. **The ticket and replays** (form 1). A `POST` with `Idempotency-Key` may be replayed by the transport; the handler
   gets the ticket only by `reqTicketOnce` (`onceOnly R`), as for `RoundTrip`. Failed.
10. **The transport's hooks** (form 2: any `*http.Transport`): a `Transport` with a panicking `Proxy`/`DialContext`
    meets the premise, but a verified program allocates only the zero value of the axiomatized type or gets one from
    `NewRoundTripper`/`NewTimeoutTransport`'s specs (`RenewHTTP.spec`'s residual, m4). Not newly opened.
11. **Panics in `Do`**: nil client (excluded by `clientAt`), nil `URL` (`NewRequest`'s), `RequestURI` set (never: no
    spec writes it), `testHookClientDoResult` (nil), concurrent `Do`s on one client (only reads). Failed.
12. **Cross-world**: no entailment; the context and client facts are premises of a triple. Not applicable.

## Not tried

- Building the Lean counterexamples (F1-F3 are sketched over existing specs; the gaps are in the axiom's and the
  boundary's text, not in what Perennial can prove).
- HTTPS and HTTP/2 (`NewRequest_spec` gives only `urlOf` URLs, `http://` by its docstring; an `http://` URL over a
  `*Transport` is HTTP/1.1).
- A proxy for form 2 (`noProxyEnv`): covered by the proposed `httpProtoAt` premise (its `proxyOk`).

## Notes

- `TimeToLiveHTTP`'s body is a `*bytes.Reader`; `readerHas` (what `NewRequest_spec` takes of a fixed body) has only
  `nil` and `*bytes.Buffer`, so T3 needs a case for it (Go's `NewRequest` snapshots both alike).
- No bug in etcd or Go found; F1-F3 are gaps in the trusted text.

## The round tripper's premise once `reqRest` states the URL (2026-12-28)

Proposed (branch `zp3-ax-url/2026-12-28`, not landed): `reqRest` also says that the request's `URL` is read-only and
`urlRenders` (a scheme; no user, opaque part or fragment). `roundTripperOk`'s triple takes `reqOwn`, so `ClientDo.implOk` and
`ClientGet_implOk` then ask less of the round tripper: they hold only if every request they send it has such a URL. A followed
redirect would break that: its URL comes from `Location` and can have a user and a fragment. Neither axiom follows one:

- `leasehttp.ClientDo.implSpecP`'s pre has `http.clientAt c rt (W64 0) cr ∗ http.redirLastOk cr`, and `ClientGet_implSpecP`'s has
  `clientAt c rt tmo cr ∗ redirLastOk cr`: the same `cr`, the client's `CheckRedirect` field (`clientAt` owns the whole struct,
  read-only). `redirLastOk cr` says that `cr r via`, for every `r` and `via`, returns the value of `http.ErrUseLastResponse`.
- go1.27.3 `client.go`, `do`: on a redirect it builds the new request, calls `c.checkRedirect(req, reqs)`, and at
  `err == ErrUseLastResponse` returns the last response, before the loop's next `c.send`. So the round tripper is called once.
- That one request: `Do` sends the caller's, or `send`'s shallow copy with the same `*URL` (`forkReq`), which the axiom's
  `doReq` (`reqOwn`) covers. `Get` sends `NewRequest("GET", "http://" + a + path)`'s, whose URL renders: `urlHostOk a` (no `@`), `path`
  starts with `/` and is `urlPathPlain` (no `?`, `#`, `%`).
- `CheckRedirect` is handed the new request, whose URL need not render. `redirLastOk` quantifies over every `r` and gives `cr`
  nothing about it: no `reqRest`, no points-to. The request is not returned either. `reqRest` comes only from
  `NewRequest_implOk` and `WithContext_implOk`; the other axioms return it only of the request they took.

Measured (`examples/premisefix/httphost/redirect_test.go`, 301, 302, 303, 307, 308, `Do` and `Get`, `Location`
`http://user:pw@b:2/next#frag`): with etcd's `CheckRedirect`, one call of the round tripper, with the caller's URL, while
`CheckRedirect` gets a URL with the user and the fragment. A client without it does send that URL: without `redirLastOk` the
two axioms would be false.
