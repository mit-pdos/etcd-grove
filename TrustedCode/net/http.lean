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

/-- `request.go` `func MaxBytesReader(w ResponseWriter, r io.ReadCloser, n int64) io.ReadCloser`: `&maxBytesReader{w, r, n}` (n clamped at 0). **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim
made about it is the trust-boundary axiom `MaxBytesReader_implOk`. -/
opaque MaxBytesReader.impl [GooseExts] [GoGlobalContext] : val

/-- `request.go` `func (l *maxBytesReader) Read(p []byte) (n int, err error)` (go1.27.3 `request.go:1234-1274`): reads at
most `l.n + 1` bytes from `l.r` into `p`; past the limit sets `l.err` to a `*MaxBytesError` and calls
`l.w.(requestTooLarger).requestTooLarge()`. **An `opaque` body, not a model**: pinned by its `_unfold` field of the
`Assumptions` (etcd-grove#94 N2b); the claim made about it is the trust-boundary axiom `MaxBytesReader_implOk`'s post
(`io.readerOkOut` of the returned `*maxBytesReader`). -/
opaque maxBytesReader.Read.impl [GooseExts] [GoGlobalContext] : val

/-- `request.go` `func NewRequest(method, url string, body io.Reader) (*Request, error)`: `NewRequestWithContext(context.Background(), ...)`. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim
made about it is the trust-boundary axiom `NewRequest_implOk`. -/
opaque NewRequest.impl [GooseExts] [GoGlobalContext] : val

/-- `server.go` `func NewServeMux() *ServeMux`: `&ServeMux{}`. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim
made about it is the trust-boundary axiom `NewServeMux_implOk`. -/
opaque NewServeMux.impl [GooseExts] [GoGlobalContext] : val

/-- `server.go` `func Serve(l net.Listener, handler Handler) error`: `(&Server{Handler: handler}).Serve(l)`. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim
made about it is the trust-boundary axiom `Serve_implOk`. -/
opaque Serve.impl [GooseExts] [GoGlobalContext] : val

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

end code
end

end net.http

end Perennial
