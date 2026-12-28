/-
Trusted code for `net/http`, in namespace `net.http` like the generated package
(`Code/net/http.toml`): its two `init` functions, as `opaque` bodies.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace net.http

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `http2.go`'s `init` (`init.0`, go1.27.3):

```go
func init() {
	http2.LocalAddrContextKey = LocalAddrContextKey
	http2.NoBody = NoBody
}
```

Not translated (`net/http/internal/http2` is not translated; `NoBody` and `LocalAddrContextKey` are
skipped).

**An `opaque` body, not a model.** Nothing here says what it does: it is an uninterpreted constant of
the language, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`). Goose's `Assumptions` pin the function table to it (`init.«0»_unfold :
FuncUnfold init.«0» [] init.«0».impl`), and the one claim made about it is the trust-boundary axiom
`init_0_implOk` (`Proof/net/http/Init.lean`): it returns. That axiom has a model: read this constant
as `λ: <>, #()` and it is the theorem `init_0_implOk_witness` (same file). -/
opaque init.«0».impl [GooseExts] [GoGlobalContext] : val

/-- `servemux121.go`'s `init` (`init.1`, go1.27.3):

```go
func init() {
	if httpmuxgo121.Value() == "1" {
		use121 = true
		httpmuxgo121.IncNonDefault()
	}
}
```

Not translated (`internal/godebug` is not translated; `use121` is names-only, `httpmuxgo121`
skipped; the setting it reads is `godebugHttpmuxgo121`, `Proof/net/http/Boundary.lean`).

**An `opaque` body, not a model**, as `init.«0».impl`: pinned by `init.«1»_unfold`, and the one claim
made about it is the trust-boundary axiom `init_1_implOk` (`Proof/net/http/Init.lean`), with its
model `init_1_implOk_witness`. -/
opaque init.«1».impl [GooseExts] [GoGlobalContext] : val

/-! (etcd-grove#94 N2, 2026-12-15, coordinator-E 7742572960) The functions and methods etcd's proofs call, goose
`trusted` (`Code/net/http.toml`): each an `opaque` body, the same in every semantics instance, to which the
`Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`); the one claim made about each is its
trust-boundary axiom (`Proof/net/http/ImplOk.lean`). Not translated: `net/http`'s bodies reach most of the
package (connections, the HTTP/1 and HTTP/2 machinery). -/

/-- `server.go` (go1.27.3) `func Error(w ResponseWriter, error string, code int)`: deletes `Content-Length`, sets `Content-Type` and `X-Content-Type-Options`, `w.WriteHeader(code)`, `fmt.Fprintln(w, error)`. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim
made about it is the trust-boundary axiom `Error_implOk`. -/
opaque Error.impl [GooseExts] [GoGlobalContext] : val

/-- `request.go` `func NewRequest(method, url string, body io.Reader) (*Request, error)`: `NewRequestWithContext(context.Background(), ...)`. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim
made about it is the trust-boundary axiom `NewRequest_implOk`. -/
opaque NewRequest.impl [GooseExts] [GoGlobalContext] : val

/-- `server.go` `func NewServeMux() *ServeMux`: `&ServeMux{}`. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim
made about it is the trust-boundary axiom `NewServeMux_implOk`. -/
opaque NewServeMux.impl [GooseExts] [GoGlobalContext] : val

/-- `server.go:3529` (go1.27.3) `func (s *Server) Serve(l net.Listener) error`: the accept loop, a goroutine for each connection. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim
made about it is the trust-boundary axiom `ServerServe_implOk`. (Until 2026-12-24 the pinned function was `http.Serve`, which is translated since.) -/
opaque Server.Serve.impl [GooseExts] [GoGlobalContext] : val

/-- `transport.go` `func (t *Transport) CloseIdleConnections()`: closes the idle connections under `t.idleMu`. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim
made about it is the trust-boundary axiom `CloseIdleConnections_implOk`. -/
opaque Transport.CloseIdleConnections.impl [GooseExts] [GoGlobalContext] : val

/-- `roundtrip.go:29` `func (t *Transport) RoundTrip(req *Request) (*Response, error)`: panics on a nil `t`, else
`t.roundTrip(req)` (`transport.go:611`: the request's checks, an idle or new connection, the request written and the
response read). **An `opaque` body, not a model** (etcd-grove#94 batch S, 2026-12-16): pinned by its `_unfold` field
of the `Assumptions`; the claim made about it is `http.roundTripperOk` in the post of the trust-boundary axiom
`transport.NewTimeoutTransport.implOk` (`notes/axiom-review/pinS-http.md`). -/
opaque Transport.RoundTrip.impl [GooseExts] [GoGlobalContext] : val

/-- `server.go:2909` `func (mux *ServeMux) ServeHTTP(w ResponseWriter, r *Request)`: a `400` for the request URI `*`,
else the handler `mux.findHandler(r)` finds (or `mux121`'s under `httpmuxgo121=1`), run on `(w, r)`. **An `opaque`
body, not a model** (etcd-grove#94 batch S, 2026-12-16): pinned by its `_unfold` field of the `Assumptions`; the claim
made about it is the trust-boundary axiom `mux_handlerOk_ok` (`handlerOk` of a built `*ServeMux`). -/
opaque ServeMux.ServeHTTP.impl [GooseExts] [GoGlobalContext] : val

/-- `server.go` `func (mux *ServeMux) Handle(pattern string, handler Handler)`: `mux.register(pattern, handler)` (the 1.22 mux, or `mux121` under `httpmuxgo121=1`). **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim
made about it is the trust-boundary axiom `Handle_implOk`. -/
opaque ServeMux.Handle.impl [GooseExts] [GoGlobalContext] : val

/-- `server.go` `func (mux *ServeMux) HandleFunc(pattern string, handler func(ResponseWriter, *Request))`: `mux.register(pattern, HandlerFunc(handler))`. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim
made about it is the trust-boundary axiom `HandleFunc_implOk`. -/
opaque ServeMux.HandleFunc.impl [GooseExts] [GoGlobalContext] : val

/-- `request.go` `func (r *Request) Context() context.Context`: `r.ctx`, or `context.Background()` if nil. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim
made about it is the trust-boundary axiom `ReqContext_implOk`. -/
opaque Request.Context.impl [GooseExts] [GoGlobalContext] : val

/-- `request.go` `func (r *Request) WithContext(ctx context.Context) *Request`: a shallow copy of `r` with `ctx` (panics on a nil `ctx`). **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim
made about it is the trust-boundary axiom `WithContext_implOk`. -/
opaque Request.WithContext.impl [GooseExts] [GoGlobalContext] : val

/-- `client.go` `func (c *Client) Get(url string) (*Response, error)`: `NewRequest("GET", url, nil)` then `c.Do(req)`. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim
made about it is the trust-boundary axiom `ClientGet_implOk`. -/
opaque Client.Get.impl [GooseExts] [GoGlobalContext] : val

/-- `client.go` `func (c *Client) Do(req *Request) (*Response, error)`: `c.do(req)` (redirects, `send` through the round tripper). **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim
made about it is the trust-boundary axiom `leasehttp.ClientDo.implOk`. -/
opaque Client.Do.impl [GooseExts] [GoGlobalContext] : val

/-- `server.go:1670` `func (w *response) Write(data []byte) (n int, err error)`: `w.write(len(data), data, "")`: an error after a hijack or a body not allowed, else the bytes into the response's buffered writer (the header committed first, `WriteHeader(200)`), `ErrContentLength` past a declared length. **An `opaque` body, not a model** (etcd-grove#94 batch S http2, 2026-12-16): pinned by its `_unfold` field
of the `Assumptions`; the claim made about it is the trust-boundary axiom `respWrite_implOk` (a server handler's writer or request
body, `notes/axiom-review/pinS-http2.md`). -/
opaque response.Write.impl [GooseExts] [GoGlobalContext] : val

/-- `server.go:1202` `func (w *response) WriteHeader(code int)`: logs and ignores it after a hijack or a first call, `checkWriteHeaderCode` (panics outside `100`-`999`), records a `1xx` as informational, else the status and a snapshot of the header map. **An `opaque` body, not a model** (etcd-grove#94 batch S http2, 2026-12-16): pinned by its `_unfold` field
of the `Assumptions`; the claim made about it is the trust-boundary axiom `respWriteHeader_implOk` (a server handler's writer or request
body, `notes/axiom-review/pinS-http2.md`). -/
opaque response.WriteHeader.impl [GooseExts] [GoGlobalContext] : val

/-- `server.go:566-572` (go1.27.3) `func (w *response) requestTooLarge()`: `w.closeAfterReply = true`,
`w.requestBodyLimitHit = true`, and, if `!w.wroteHeader`, `w.Header().Set("Connection", "close")`. Called by
`maxBytesReader.Read` (translated, `request.go:1262-1267`) past its limit, through `l.w.(requestTooLarger)`. **An `opaque`
body, not a model** (etcd-grove#94 pinB4, 2026-12-16, coordinator-E 7778942194): `response`'s type is not translated
(its `conn`, `bufio` fields) and its header map is behind the sealed `respHdrs`; pinned by its `_unfold` field of the
`Assumptions`; the claim made about it is the trust-boundary axiom `requestTooLarge_implOk`. -/
opaque response.requestTooLarge.impl [GooseExts] [GoGlobalContext] : val

/-- `server.go:1144` `func (w *response) Header() Header`: the handler's header map `w.handlerHeader` (cloned first into the commit's snapshot if the status is set but not yet written). **An `opaque` body, not a model** (etcd-grove#94 batch S http2, 2026-12-16): pinned by its `_unfold` field
of the `Assumptions`; the claim made about it is the trust-boundary axiom `RespHeader_implOk` (a server handler's writer or request
body, `notes/axiom-review/pinS-http2.md`). -/
opaque response.Header.impl [GooseExts] [GoGlobalContext] : val

/-- `server.go:1776` `func (w *response) Flush()`: `w.FlushError()`, its error dropped: commits the header if needed and flushes the buffered writers. **An `opaque` body, not a model** (etcd-grove#94 batch S http2, 2026-12-16): pinned by its `_unfold` field
of the `Assumptions`; the claim made about it is the trust-boundary axiom `Flush_implOk` (a server handler's writer or request
body, `notes/axiom-review/pinS-http2.md`). -/
opaque response.Flush.impl [GooseExts] [GoGlobalContext] : val

/-- `server.go:501` `func (c *response) SetReadDeadline(deadline time.Time) error`: `return c.conn.rwc.SetReadDeadline(deadline)`, the
connection's read deadline. **An `opaque` body, not a model** (2026-12-28, as `response.Flush.impl`): pinned by its `_unfold` field of
the `Assumptions`; the claim made about it is the trust-boundary axiom `respSetReadDeadline_implOk`. -/
opaque response.SetReadDeadline.impl [GooseExts] [GoGlobalContext] : val

/-- `transfer.go:847` `func (b *body) Read(p []byte) (n int, err error)`: `(0, io.EOF)` on a nil `b`; under `b.mu`, `ErrBodyReadAfterClose` once closed, else `b.readLocked(p)` (the body's source, a limited or chunked reader of the connection). **An `opaque` body, not a model** (etcd-grove#94 batch S http2, 2026-12-16): pinned by its `_unfold` field
of the `Assumptions`; the claim made about it is the trust-boundary axiom `bodyRead_implOk`, `bodyStreamRead_implOk` (a server handler's writer or request
body, `notes/axiom-review/pinS-http2.md`). -/
opaque body.Read.impl [GooseExts] [GoGlobalContext] : val

/-- `transfer.go:1003` `func (b *body) Close() error`: under `b.mu`, marks it closed and reads and discards at most 256 KiB of the rest (or marks the connection to close). **An `opaque` body, not a model** (etcd-grove#94 batch S http2, 2026-12-16): pinned by its `_unfold` field
of the `Assumptions`; the claim made about it is the trust-boundary axiom `ReqBodyClose_implOk` (a server handler's writer or request
body, `notes/axiom-review/pinS-http2.md`). -/
opaque body.Close.impl [GooseExts] [GoGlobalContext] : val

/-- `server.go:994` `func (ecr *expectContinueReader) Read(p []byte) (n int, err error)`: `ErrBodyReadAfterClose` once closed, writes `100 Continue` on the first read if it may, then `ecr.readCloser.Read(p)` (the `*body` it wraps: `server.go:2129` wraps only a body of nonzero `ContentLength`). **An `opaque` body, not a model** (etcd-grove#94 batch S http2, 2026-12-16): pinned by its `_unfold` field
of the `Assumptions`; the claim made about it is the trust-boundary axiom `bodyRead_implOk`, `bodyStreamRead_implOk` (a server handler's writer or request
body, `notes/axiom-review/pinS-http2.md`). -/
opaque expectContinueReader.Read.impl [GooseExts] [GoGlobalContext] : val

/-- `server.go:1011` `func (ecr *expectContinueReader) Close() error`: disables the `100 Continue`, and on its first call `ecr.readCloser.Close()`. **An `opaque` body, not a model** (etcd-grove#94 batch S http2, 2026-12-16): pinned by its `_unfold` field
of the `Assumptions`; the claim made about it is the trust-boundary axiom `ReqBodyClose_implOk` (a server handler's writer or request
body, `notes/axiom-review/pinS-http2.md`). -/
opaque expectContinueReader.Close.impl [GooseExts] [GoGlobalContext] : val

/-- `http.go:194` `func (noBody) Read([]byte) (int, error) { return 0, io.EOF }` (trusted, not translated: this translation does not import `io`). **An `opaque` body, not a model** (etcd-grove#94 batch S http2, 2026-12-16): pinned by its `_unfold` field
of the `Assumptions`; the claim made about it is the trust-boundary axiom `bodyRead_implOk`, `bodyStreamRead_implOk` (a server handler's writer or request
body, `notes/axiom-review/pinS-http2.md`). -/
opaque noBody.Read.impl [GooseExts] [GoGlobalContext] : val

/-- `transport.go:3250` `func (es *bodyEOFSignal) Read(p []byte) (n int, err error)`: under `es.mu`, `errReadOnClosedResBody` once closed or the sticky read error; else `es.body.Read(p)` (the `*body` or `noBody` it wraps), recording a first error and passing it through `es.fn` (the read loop's: `io.EOF` hands the connection back, another error becomes the connection's cancellation cause if any). **An `opaque` body, not a model** (etcd-grove#94 batch B r3, 2026-12-16): pinned by its `_unfold` field
of the `Assumptions`; the claim made about it is the trust-boundary axiom `respRead_implOk` (a client response's body,
`notes/axiom-review/pinB-r3.md`). -/
opaque bodyEOFSignal.Read.impl [GooseExts] [GoGlobalContext] : val

/-- `transport.go:3273` `func (es *bodyEOFSignal) Close() error`: under `es.mu`, `nil` if already closed; else marks it closed and runs `es.earlyCloseFn` (the read loop's, before any read error: returns `nil`), or returns `nil` after a non-`EOF` read error, or `es.body.Close()` through `es.fn`. **An `opaque` body, not a model** (etcd-grove#94 batch B r3, 2026-12-16): pinned by its `_unfold` field
of the `Assumptions`; the claim made about it is the trust-boundary axiom `RespClose_implOk`, `RespCloseAny_implOk` (a client response's body,
`notes/axiom-review/pinB-r3.md`). -/
opaque bodyEOFSignal.Close.impl [GooseExts] [GoGlobalContext] : val

/-- `transport.go:3401` `func (gz *gzipReader) Read(p []byte) (n int, err error)`: acquires its `*gzip.Reader` (created over `gz.body`, the `*bodyEOFSignal`, on the first read; the sticky error, or `errReadOnClosedResBody` once closed), reads through it and releases it. **An `opaque` body, not a model** (etcd-grove#94 batch B r3, 2026-12-16): pinned by its `_unfold` field
of the `Assumptions`; the claim made about it is the trust-boundary axiom `respRead_implOk` (a client response's body,
`notes/axiom-review/pinB-r3.md`). -/
opaque gzipReader.Read.impl [GooseExts] [GoGlobalContext] : val

/-- `transport.go:3411` `func (gz *gzipReader) Close() error`: `gz.close()` (returns its `*gzip.Reader` to the pool and makes later reads fail with `errReadOnClosedResBody`), then `gz.body.Close()` (the `*bodyEOFSignal`'s). **An `opaque` body, not a model** (etcd-grove#94 batch B r3, 2026-12-16): pinned by its `_unfold` field
of the `Assumptions`; the claim made about it is the trust-boundary axiom `RespClose_implOk`, `RespCloseAny_implOk` (a client response's body,
`notes/axiom-review/pinB-r3.md`). -/
opaque gzipReader.Close.impl [GooseExts] [GoGlobalContext] : val

/-- `client.go:997` `func (b *cancelTimerBody) Read(p []byte) (n int, err error)`: `b.rc.Read(p)` (the round tripper's body); an error other than `io.EOF` replaced by a `*timeoutError` if the client's timer fired (`b.reqDidTimeout()`). **An `opaque` body, not a model** (etcd-grove#94 batch B r3, 2026-12-16): pinned by its `_unfold` field
of the `Assumptions`; the claim made about it is the trust-boundary axiom `respRead_implOk` (a client response's body,
`notes/axiom-review/pinB-r3.md`). -/
opaque cancelTimerBody.Read.impl [GooseExts] [GoGlobalContext] : val

/-- `client.go:1011` `func (b *cancelTimerBody) Close() error`: `b.rc.Close()`, then `b.stop()` (stops the client's timer), returning the former's error. **An `opaque` body, not a model** (etcd-grove#94 batch B r3, 2026-12-16): pinned by its `_unfold` field
of the `Assumptions`; the claim made about it is the trust-boundary axiom `RespClose_implOk`, `RespCloseAny_implOk` (a client response's body,
`notes/axiom-review/pinB-r3.md`). -/
opaque cancelTimerBody.Close.impl [GooseExts] [GoGlobalContext] : val

end code
end

end net.http

end Perennial
