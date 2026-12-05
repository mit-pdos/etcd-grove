# Review: `http.transportErr`, `leasehttp.doResp`/`ClientDo.spec`'s errors, and the law `leasehttp.transportErr_notLeaseNotFound` (2026-12-05)

**Targets** (branch `ttlhttp/2026-12-05` at `753b846cad`; coordinator-E's scope, #89 7439866161):
1. `http.transportErr ctx err` (`Proof/net/http/Boundary.lean`, over the opaque `transportErrRaw`): its docstring is
   its meaning. `err`'s error tree holds only errors of net/http, `net/url`, `net`, `crypto/tls`, `syscall` and `io`,
   plus at most one foreign value, `context.Cause(ctx)`. The tree's `Error`, `Is` and `Unwrap` return.
2. `leasehttp.doResp` and `leasehttp.ClientDo.spec` (`Spec/go_etcd_io/etcd/server/v3/lease/leasehttp/ClientDo.lean`):
   `Do`'s error arm `errStrOk err ∗ transportErr ctx err`, and the response arm's `□ ∀ e, readErrOf rd e -∗
   transportErr ctx e` (`readErrOf` from `respRead_spec`).
3. `axiom leasehttp.transportErr_notLeaseNotFound : v3rpc.ctxCauseOk ctx ∗ http.transportErr ctx err ⊢
   leasehttp.notLeaseNotFound err` (`Proof/go_etcd_io/etcd/server/v3/lease/leasehttp/RenewErr.lean`), read with
   `errors.noMatchTree` (`Proof/errors/CtxErr.lean`) and `v3rpc.ctxCauseOk` (`SrvCtxWeak.lean`, (i)-(iii)) and its
   producers (`v3rpc.ctxCauseOk_cancellable`, `InvCancellable.lean`).

Checked against go1.27.3 (`net/http/{client,transport}.go`, `net/http/internal/http2/transport.go`, `net`, `crypto/tls`,
`syscall`, `context`) and etcd's `client/pkg/v3/transport` at the etcd pin (`d60ae05955c4`). By the `axiom` skill,
fresh review.

**Evidence.** `examples/axiomcx/leasehttpclientdo/transporterr_test.go` (new), run with
`cd examples && go test ./axiomcx/leasehttpclientdo/ -run . -v -count=1` on `go1.27.3 linux/amd64`, 2026-12-05:
**PASS**, all 12 tests, including the 8 the package already had. For every error `Do` or a body `Read` returns, the
test walks the tree (`Unwrap() error`, `Unwrap() []error`), records each node's dynamic type and package, calls
`Error()` under `recover`, marks the nodes equal to `ctx.Err()` or `context.Cause(ctx)`, and checks that
`errors.Is(err, lease.ErrLeaseNotFound)` and `errors.Is(err, freshSentinel)` are both `false` and do not panic.

| case (HTTP/1.1 over `&http.Transport{}` and `rafthttp.NewRoundTripper(TLSInfo{}, 1s)`) | tree |
|---|---|
| mid-body RST (raw server, `SetLinger(0)`) [Read] | `*net.OpError > *os.SyscallError > syscall.Errno` |
| RST before the headers [Do] | `*url.Error > *net.OpError > *os.SyscallError > syscall.Errno` |
| truncated `Content-Length`; truncated chunked [Read] | `io.ErrUnexpectedEOF` |
| malformed chunk size [Read] | `*errors.errorString` "invalid byte in chunk length" (net/http/internal) |
| malformed status line [Do] | `*url.Error > *fmt.wrapError` (net/http's `%w`) `> *errors.errorString` |
| mid-body cancel, `cancellableContext.Cancel(ErrGRPCNoLeader)` [Read] | `context.Canceled` = `Cause(ctx)` (`Err()` is `ErrGRPCNoLeader`) |
| mid-body, `WithTimeout(cc, 300ms)` expiring [Read] | `context.DeadlineExceeded` = `Cause` = `Err()` |
| mid-body, `WithTimeout(cc, 5s)`, parent `cc` cancelled with no-leader [Read] | `context.Canceled` = `Cause` = `Err()` |
| `Read` after `Close` | `*errors.errorString` "http: read on closed response body" |
| leasehttp's transport, dial timeout 1ns [Do] | `*url.Error > *net.OpError > *net.timeoutError` (the transport's own deadline, mapped by `net`, no `context` value) |
| DNS `no-such-host.invalid` [Do] | `*url.Error > *net.OpError > *net.DNSError` |

| case (HTTP/2, h2c by prior knowledge: `Protocols{UnencryptedHTTP2}`) | tree |
|---|---|
| stream reset (handler `panic(http.ErrAbortHandler)` mid-body) [Read] | `http2.StreamError` (net/http/internal/http2), "INTERNAL_ERROR; received from peer" |
| short `Content-Length` [Read]; server `Close` mid-body [Read] | `io.ErrUnexpectedEOF` |
| mid-body cancel, `Cancel(ErrGRPCNoLeader)` [Read] | **`*status.Error` (grpc `internal/status`) = `ctx.Err()`, not `Cause(ctx)` (`Canceled`)** |
| awaiting headers, `Cancel(ErrGRPCNoLeader)` [Do] | **`*url.Error > *status.Error` = `ctx.Err()`** |
| `WithTimeout` of a done no-leader parent [Do] | `*url.Error > context.Canceled` = `Cause` (the outer `roundTrip`'s check, `transport.go:696-698`) |
| timeout mid-body [Read]; awaiting headers [Do] | `context.DeadlineExceeded` = `Cause` = `Err()` |

| case (TLS) | tree |
|---|---|
| unknown authority, `&http.Transport{}` and leasehttp's transport with `TLSInfo{}` (in `tlsEmpty`'s scope) [Do] | `*url.Error > *tls.CertificateVerificationError > x509.UnknownAuthorityError` |
| etcd `TLSInfo` with certificates and `AllowedCNs` mismatching the server [Do] | `*url.Error > *errors.errorString` "client certificate authentication failed" (allocated by `go.etcd.io/etcd/client/pkg/v3/transport`) |
| etcd `TLSInfo` whose client certificate files were removed after the transport was built [Do] | `*url.Error > *fs.PathError > syscall.Errno` (from `tlsutil.NewCert` in etcd's `GetClientCertificate`) |
| etcd `TLSInfo` with certificates, a successful handshake (sanity) | a response; the mid-body read: `io.ErrUnexpectedEOF` |

In every case `Error()` returned, and both `errors.Is` calls returned `false` without panicking.

`TestErrNotCause` covers F1 below. It uses `errCtx`, a context whose `Err()` returns `lease.ErrLeaseNotFound` once its
`*cancelCtx` has a cause. Cancelled while awaiting headers, HTTP/1.1 gives `*url.Error > context.Canceled`
(`Cause`, `Is` `false`). HTTP/2 gives `*url.Error > lease.ErrLeaseNotFound` (`ctx.Err()`), and
`errors.Is(err, lease.ErrLeaseNotFound)` is **`true`**.

## Verdict

- **Item 3 (the law): survives in the model; its Go justification is incomplete (F1).** No Lean counterexample
  exists. To make `errors.Is` true, a context's `Err()` (which HTTP/2 puts in the tree) would have to return
  `ErrLeaseNotFound`. No producer of `ctxCauseOk` builds such a context, and `ctxCauseOk`'s docstring says no other
  spec may give it. Every measured and read error of the standard library is not `ErrLeaseNotFound` and has no `Is`
  method that answers `true` for it.
- **Item 1 (`transportErr`): its stated meaning is false of Go in two ways (F1, F2).** Neither breaks the law, which
  needs only "no value of `lease` or its importers, and no `Is` answering `true` for a foreign pointer". The meaning is
  what a future general law would be built on, so the docstring should be corrected.
- **Item 2 (`doResp`, `ClientDo.spec`'s arms): survives, given F1 and F2's corrected meaning.** `Error()`, `Is` and
  `Unwrap` return on every tree measured. `readErrOf rd` is per body reader (a fresh `*bodyEOFSignal` on HTTP/1, a
  `transportResponseBody{cs}` holding the stream's fresh pointer on HTTP/2), so `□ ∀ e, readErrOf rd e -∗
  transportErr ctx e` does not leak to another response's context.

### F1 (medium; docstrings): HTTP/2 puts `ctx.Err()` in the tree, not only `context.Cause(ctx)`

**Claim.** `transportErr` says the tree holds "at most one foreign value, `context.Cause(ctx)`". The law's step 2
says "the one foreign value the tree may hold is `context.Cause(ctx)`, a context error or `ErrGRPCNoLeader`
(`ctxCauseOk`)".

**Go.** HTTP/1.1 uses only `context.Cause` of its own `WithCancelCause` child of the request's context
(`transport.go:675, 698, 1640, 1651, 2643, 3139`). For a request on an HTTP/2 connection, `Transport.roundTrip`
hands the original request to `pconn.alt.RoundTrip(req)` (`:723`). There, `internal/http2/transport.go` returns
`req.Context.Err()` / `ctx.Err()` of the caller's context (`:443, 999, 1155, 1227-1229, 1276, 1288, 1345, 1391,
1410, 1823, 2900`). With etcd's `cancellableContext` cancelled by `Cancel(ErrGRPCNoLeader)`, `Err()` is
`ErrGRPCNoLeader` while `Cause` is `Canceled`. The measured trees hold the `*status.Error`: a second foreign value,
which is not the cause.

**Does it matter for the law?** Not for the contexts the model has. `ctxCauseOk`'s meaning, (i) the found
`*cancelCtx`'s cause field and (ii) `Err()` while that field is `nil`, says nothing of `Err()` once the field is set.
`errCtx` (`TestErrNotCause`) meets (i) and (ii), and over HTTP/2 `errors.Is(Do's err, lease.ErrLeaseNotFound)` is
`true`. So the law does not follow from the predicates' stated meanings. It holds only because every producer's
`Err()` returns a cause error:
- grpc's run contexts (`*cancelCtx`, `*timerCtx`, `valueCtx`);
- `cancellableContext`, whose `Err()` is `cancelReason`, which is `nil` or `ErrGRPCNoLeader`, else `c.Err()`
  (`InvCancellable.lean`'s docstring says so);
- `WithTimeout`'s `*timerCtx`, whose `err` is its own context error or, when the parent was already done,
  `parent.Err()`, recursively;
- `Tracer.Start`'s `WithValue`.

Leasehttp's real transport (etcd's `NewTransport`: a custom `DialContext` and `TLSClientConfig`, no
`ForceAttemptHTTP2`, no `Protocols`) speaks only HTTP/1.1. `ClientDo.spec`, however, admits any `*http.Transport`
that has `roundTripperOk`, so the HTTP/2 path is within its claim.

**Suggested fix (not applied).**
- (a) `ctxCauseOk`: add (iv), "every non-nil `c.Err()` is a cause error". It is true of all four producers, by the
  arguments above; `ctxCauseOk_cancellable`'s docstring already argues it for `cancellableContext`.
- (b) `transportErr`: "plus at most `context.Cause(ctx)` and `ctx.Err()` (HTTP/2 returns the latter,
  `internal/http2/transport.go:1227`)".
- (c) The law's step 2: "the foreign values are `Cause(ctx)` and `ctx.Err()`, cause errors by `ctxCauseOk` (iii) and
  (iv)".

### F2 (low; docstring): the package list is incomplete

The list "net/http, `net/url`, `net`, `crypto/tls`, `syscall`, `io`" can be read by the package that allocated a
value or by the package of its type. Under either reading, measured trees hold values outside it:
- `*os.SyscallError` (type `os`; allocated by `net` through `os.NewSyscallError`);
- `x509.UnknownAuthorityError` (`crypto/x509`, through `*tls.CertificateVerificationError`'s `Unwrap`). This one is
  in scope today: leasehttp's transport with `TLSInfo{}` (`tlsEmpty`) at an `https` peer URL.
- `*fmt.wrapError` and `*errors.errorString` (types of `fmt` and `errors`, allocated in net/http and `io`). These are
  covered by an allocation reading.

Outside `tlsEmpty` (so not reachable through `rafthttp.NewRoundTripper.spec` today), etcd's TLS callbacks add values
of a non-standard-library package:
- `go.etcd.io/etcd/client/pkg/v3/transport`'s `errors.New("client certificate authentication failed")`
  (`VerifyPeerCertificate` with `AllowedCNs`/`AllowedHostnames`, `listener.go:458-468`);
- `*fs.PathError` from `tlsutil.NewCert` (`GetClientCertificate`, `listener.go:492-...`).

By reading, the standard library adds more: `vendor/golang.org/x/net/http/httpproxy` (`Proxy: ProxyFromEnvironment`
in etcd's transport), and `internal/poll.ErrDeadlineExceeded` (`os.ErrDeadlineExceeded`) once a conn deadline is
set, which no transport the specs admit sets.

**Does it matter for the law?** No. None of these packages imports `go.etcd.io/etcd/server/v3/lease`: the standard
library imports nothing of etcd's, and `client/pkg` is a dependency of `server`, never the reverse. None has an `Is`
method answering `true` for a foreign pointer. The `Is` methods in these trees:
- `syscall.Errno`: `oserror` sentinels and `ErrUnsupported`;
- net's `canceledError` and `*timeoutError`, and net/http's `*timeoutError`: compare with `context.Canceled` /
  `context.DeadlineExceeded`;
- `*http.ProtocolError`: `ErrNotSupported` against `errors.ErrUnsupported`;
- grpc's `*status.Error`: a type assertion to `*status.Error`.

All of them return.

**Suggested fix (not applied).** State the list by allocation and close it under what the round tripper calls:
"values allocated by the Go standard library (net/http and its internal packages, `net/url`, `net`, `os`,
`crypto/tls`, `crypto/x509`, `syscall`, `io`, `fmt`, `errors`, ...) or by the transport's configured callbacks
(for etcd's peer transport, `client/pkg/v3/transport` and `tlsutil`), none of which imports `go.etcd.io/etcd/server`,
plus `Cause(ctx)` and `ctx.Err()` (F1)". The law's step 1 then reads "none of these holds `ErrLeaseNotFound`, an
`errors.New` of `lease`".

### Attacks that failed

- **`ErrLeaseNotFound` injected through a request body.** Excluded by `ClientDo.spec`'s `.fixed bs` (the earlier
  review's F1). `bytes.Reader` never errs.
- **Through the transport's hooks** (a custom `DialContext`, `Proxy`, `RegisterProtocol`, TLS callbacks returning
  the program's errors). `ClientDo.spec` admits any `*http.Transport`, but only through `roundTripperOk`, whose
  producers (`rafthttp.NewRoundTripper`, `newStreamRoundTripper`, `NewTimeoutTransport` at `tlsEmpty`) build
  etcd's transport, with no program callback.
- **A server sending "lease not found".** `errors.Is` compares by identity; text from the wire is a fresh string
  inside a new `*errors.errorString`.
- **An `Is` method answering `true`, or panicking.** None does (list in F2). `errors.Is`'s `==` against the
  `*errors.errorString` target never compares two values of the same incomparable type.
- **An `Error()` panicking on a nil wrapped error** (`*url.Error`, `*net.OpError`, `*os.SyscallError`). net/http
  and net never build one with a nil `Err` (`client.go`'s `uerr` only on `err != nil`). Every measured `Error()`
  returned.
- **Cross-response `readErrOf`.** Ruled out because each response's body reader is a fresh pointer (item 2 above).
- **`transportErr ctx nil`** (a `Read` with a `nil` error). `errors.Is(nil, target)` is `false`, so the law's
  conclusion holds of `nil` too.

**Not tried.**
- The Lean side (no Lean edits were asked for).
- HTTP/3 (`Transport.h3Transport` is unset in the standard library).
- Proxy failures (`HTTP_PROXY` set): `ProxyFromEnvironment`'s errors, the CONNECT and SOCKS5 paths of
  `socks_bundle.go`, which also uses its dial context's `ctx.Err()` (`:49`). That context is a `WithoutCancel` child
  (`transport.go:1596`), so it is not the request's.

## Applied (2026-12-05, ttlhttp)

- **F1:** `leasehttp.transportErr_notLeaseNotFound` takes `v3rpc.ctxDoneErr ctx cd` as well: its `"#HErrDone"`
  says `Err()` after `Done` is a context error or `ErrGRPCNoLeader`, which is the value HTTP/2 returns. `doReq`
  already carries it, so the law's callers have it. `TestErrNotCause`'s `errCtx` violates `"#HErrDone"`. This
  was chosen over a new clause (iv) of the opaque `ctxCauseOk`, which many axioms state.
  `transportErr`'s docstring names `ctx.Err()` after `Done` as the second foreign value.
- **F2:** `transportErr`'s docstring lists values by allocator: the standard library (`os`, `crypto/x509`,
  `internal/poll`, `fmt`, `errors` included) or the transport's dial and TLS callbacks (etcd's
  `client/pkg/v3/transport`).
