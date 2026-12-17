-- The copy for the part `KvRaft/` of `Net/TrustedCode/net/http.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Trusted code for the net/http model's `servemux121.go` (namespace of the generated package; project
models-net of `etc/goose.py`, `Net/Code/net/http.toml`): the variable `httpmuxgo121` (a
`*godebug.Setting`; `internal/godebug` is not translated) and the `init` function that reads it
(`init.«1»`, gc's numbering: `http2.go`'s is `init.«0»`, modelled below as doing nothing), and the environment premise
`GodebugHttpmuxgo121Not1` about that setting. As Perennial's `crypto/fips140`
(`TrustedCode/crypto/fips140.lean`, `godebugFips140`, `GodebugFips140Off`).

```go
var httpmuxgo121 = godebug.New("httpmuxgo121")

var use121 bool

func init() {
	if httpmuxgo121.Value() == "1" {
		use121 = true
		httpmuxgo121.IncNonDefault()
	}
}
```

`use121` itself is translated (`var use121 bool`, zero). The ServeMux's methods read it
(`ServeMux.Handle`, `ServeMux.ServeHTTP`, `ServeMux.Handler`, ...: Go 1.21's matcher `mux121` when
it is true); the proofs cover only the current (Go 1.22) matcher, so they take
`GodebugHttpmuxgo121Not1`, under which this `init` leaves `use121` false.

And the model's `stuck` (#37, the S3 review's item 1): the model's not-modelled point
(`models/net/http/textproto_model.go`; models/README.md, "Not modelled: stuck"), whose Go body is
`select {}`:

```go
func stuck() {
	select {}
}
```

Its model is Perennial's `internal.gomodel.Stuck.impl` (`Panic "not modelled"`: no behaviour, a
stuck panic no `recover` catches and no WP rule steps), the shared stuck point of the Go models,
which a model outside Perennial's overlay declares through a stub of its own. Why it is faithful:
the model calls it only where it does not model Go's behaviour (header continuation lines, a header
block starting with a space, a header name with a space, chunked bodies, TLS, unencrypted HTTP/2,
the Transport's round trip), so the model is less defined than Go there, never more, and a verified
program never reaches it. Not the Go body's blocking `select {}`, whose WP rule
(`chan.wp_select_blocking []`, precondition `True`) would prove anything after it, nor a value
panic, which a program could recover.
-/
module

public import Perennial.Golang.Defn.Pre
public import Perennial.TrustedCode.internal.gomodel

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace net.http

/-- **The run's `httpmuxgo121` GODEBUG setting, as net/http's initializer reads it**: its text,
without the `#`-pattern of `internal/bisect` a setting may carry. Go's runtime hands
`internal/godebug` the process's `GODEBUG` environment variable and the binary's default GODEBUG
(set by the go command from `go.mod`'s `go` and `godebug` lines and the main package's `//go:debug`
directives: `httpmuxgo121=0` for a main module at `go 1.22` or later, `=1` before); the last
`httpmuxgo121=` entry of the variable takes precedence over the default (`godebug.update`). The
setting is not immutable (`internal/godebugs`), but net/http reads it once, in its `init`; the value
here is the one that read returns (an `os.Setenv("GODEBUG", ...)` in a package initialized before
net/http could change it).

The model has no process environment, so the value is opaque: nothing is known or proved about
it, and a theorem about a program holds for every value it could be. A theorem that needs a
particular value takes it as a premise (`GodebugHttpmuxgo121Not1`). -/
opaque godebugHttpmuxgo121 : GoString

/-- **Environment premise: on every machine, `GODEBUG` does not set `httpmuxgo121=1`**
(`godebugHttpmuxgo121` is not `"1"`; it is one constant, so a premise about it is about every machine
of a deployment): on each, neither the process's `GODEBUG` variable (its last `httpmuxgo121=` entry) nor, when the
variable has none, the binary's default GODEBUG sets it to `1`, whatever `#`-pattern follows. Then
net/http's `init` leaves `use121` false, and the ServeMux uses Go 1.22's pattern matcher.

A top-level theorem about a program whose proof needs it (any program registering or dispatching
on a ServeMux) names it as a hypothesis, and then covers only the runs with that setting. It is
not of the overflow kind of `README.md`'s model assumptions: `GODEBUG=httpmuxgo121=1` is a
setting a real run can have (it restores Go 1.21's matcher, which this repository does not
verify). -/
def GodebugHttpmuxgo121Not1 : Prop :=
  godebugHttpmuxgo121 ≠ go!"1"

section code
variable [GooseExts] [GoGlobalContext]

/-- The initializer of `httpmuxgo121` (`var httpmuxgo121 = godebug.New("httpmuxgo121")`):
`New(name)` is `return &Setting{name: name}`, an allocation; it cannot panic.

The model does nothing, and the variable is not allocated (goose emits no allocation for a
trusted variable: its `init` is its whole initialization), so a load or store of it is stuck.
Sound because its only reader is the `init` function below, also trusted, whose model does not
read it; no translated code reads it (`ServeMux` and `Server` read `use121`, not the setting).
Not modelled: `internal/godebug`'s own state, which no translated code reads. -/
def httpmuxgo121.init : val :=
  λ: <>, #()

/-- servemux121.go's `init` (see the file header). Go's `httpmuxgo121.Value()` looks the setting
up once (`sync.Once`, a `sync.Map`, `internal/godebugs.Lookup`, which lists `httpmuxgo121`, so its
"not listed" panic is unreachable) and returns the setting's text, `godebugHttpmuxgo121`; when the
setting carries a `#`-pattern, it returns `""` instead if the pattern does not match the caller's
stack (`bisect.Matcher.Stack`, which may also print a match line to standard error).
`IncNonDefault()` increments the setting's `/godebug/non-default-behavior/httpmuxgo121:events`
metric (`runtime/metrics`; no translated code reads it). Neither can panic.

The model stores `true` into `use121` when the setting is `"1"`, or leaves it, chosen arbitrarily
(leaving it covers a pattern that does not match); when the setting is not `"1"` it leaves it. So
every value Go can leave in `use121` is one of its results. It cannot panic, nor can Go's `init`.
Not modelled: the metric and a bisect match line on standard error. -/
def init.«1».impl : val :=
  λ: <>,
    if: #(decide (godebugHttpmuxgo121 = go!"1")) then
      (if: ArbitraryInt =⟨go.int64⟩ #(W64 0)
       then GlobalVarAddr go!"net/http.use121" #() <-[go.bool] #true
       else #())
    else #()

/-- **`http2.go`'s `init` (gc's `init.«0»`), modelled as doing nothing** (#61; Upamanyu's decision,
2026-11-30). Go's body (go1.27.3 `src/net/http/http2.go:37-47`, the model's `http2.go` the same):

```go
func init() {
	http2.LocalAddrContextKey = LocalAddrContextKey
	http2.NoBody = NoBody
}
```

Why doing nothing is faithful: it stores into two variables of `net/http/internal/http2`
(`src/net/http/internal/http2/api.go:29-32`, `NoBody io.ReadCloser`, `LocalAddrContextKey any`), a
package the part does not translate (`http2` appears in net/http's translation only in type names),
so nothing modelled reads them. Even in Go only the bundled HTTP/2 Transport reads `http2.NoBody`
(`internal/http2/transport.go:511,1103,1176,2332,2340`) and nothing reads `http2.LocalAddrContextKey`;
every HTTP/2 entry point is stuck or opaque in the model (`models/net/http/server.go:1984`, `:2012`,
`onceSetNextProtoDefaults` without its body, `:3939-3958`; `Server.setHTTP2Config.impl` opaque, with
no spec). So those writes cannot be observed, and no execution of the modelled program is lost. It reads net/http's `LocalAddrContextKey` and `NoBody`, set before it, which cannot
fail; it cannot panic. **The obligation it leaves**: if `net/http/internal/http2` is ever translated,
a translated body starts reading its variables, or a spec or model is given to an HTTP/2 entry point
(`setHTTP2Config`, `configureHTTP2`, TLS's `h2`), this model must become the two writes; on a
toolchain bump, check that Go's body is still these two stores
(`etc/gates.sh` checks that `Net/Code/net/http*` names no `net.http.internal.http2` variable). -/
def init.«0».impl : val :=
  λ: <>, #()

/-- `stuck()`: see the file header. -/
def stuck.impl : val := internal.gomodel.Stuck.impl

/-! (etcd-grove#94 pinC, 2026-12-16) goose `trusted` (`Net/Code/net/http.toml`): not translated. Each is
an `opaque` body, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`), to which net/http's `Assumptions` pin the table entry (`FuncUnfold`/
`MethodUnfold`), so that the translated bodies calling it (`response.WriteHeader`, `conn.serve`,
`body.readLocked`, `Server.Serve`, `ServeMux.findHandler`, `readTransfer`, `fixTrailer`) are fixed by
the pin. **An `opaque` body, not a model**: nothing here says what it does, and no axiom claims
anything about it. Each was names-only (pinned nowhere) until then; translating it would pull in
what the line says. Lines are go1.27.3's `net/http` (the model, `models/net/http`, has the same
body, at the line given when it differs). -/

/-- `header.go:186` `func (h Header) WriteSubset(w io.Writer, exclude map[string]bool) error`
(`h.writeSubset(w, exclude, nil)`): writes the header's lines in key order. Not translated:
`writeSubset` sorts through a `sync.Pool` of `headerSorter`s and calls `strings.(*Replacer).Replace`
(on `headerNewlineToSpace`), names-only in Perennial (`Perennial/Code/strings.toml`). -/
opaque Header.WriteSubset.impl [GooseExts] [GoGlobalContext] : val

/-- `server.go:1714` `func (w *response) finishRequest()`: after a handler returns, writes the header if
none was written, flushes the response's buffered writer and its `chunkWriter` (`cw.close`, which
writes the header block: Content-Length, Date, Content-Type sniffing, chunked framing), returns the
writer to its pool, aborts the background read, closes the request body and removes a multipart
form's files. Not translated: `chunkWriter.close`/`writeHeader` and `mime/multipart.(*Form).RemoveAll`
are names-only here. -/
opaque response.finishRequest.impl [GooseExts] [GoGlobalContext] : val

/-- `transfer.go:930` `func (b *body) readTrailer() error`: reads the trailer after a chunked body
(peeks for `\r\n`, else for a header terminator, `seeUpcomingDoubleCRLF`, then reads the trailer's
header block and merges it into the request's or response's `Trailer`). The model's copy reads the
block with its own header reader (`modelReadMIMEHeader`, `models/net/http/transfer.go:958`, marked
MODEL). Reached only from `body.readLocked` at the end of a chunked body, which the model does not
model (reading one is stuck, `models/net/http/textproto_model.go`). Not translated: it calls
`bytes.HasSuffix`, names-only in Perennial. -/
opaque body.readTrailer.impl [GooseExts] [GoGlobalContext] : val

/-- `http2.go:85` `func (s *Server) setHTTP2Config(conf http2ExternalServerConfig)`: registers an
`x/net/http2` server's configuration (`s.h2Config`, its `ServeConnFunc`, `s.configureHTTP2()`).
Reached from `Server.Serve` only when the listener implements `http2ExternalServerConfig`
(`server.go:3530`; `http2.ConfigureServer`'s sneaky registration). Not translated: HTTP/2 is not
modelled (`models/README.md`; `configureHTTP2` is the bundled HTTP/2 server). -/
opaque Server.setHTTP2Config.impl [GooseExts] [GoGlobalContext] : val

/-- `server.go:2687` (the model's `server.go:2633`) `func stripHostPort(h string) string`: `h` without
a trailing `:<port>` (`net.SplitHostPort`'s host, `h` unchanged if it has no `:` or does not split).
Not translated: `net.SplitHostPort` is names-only in the part's `net` (`Net/Code/net.toml`). -/
opaque stripHostPort.impl [GooseExts] [GoGlobalContext] : val

/-- `transfer.go:1093` (the model's `transfer.go:1095`) `func parseContentLength(clHeaders []string)
(int64, error)`: the first Content-Length value, trimmed and parsed (`strconv.ParseUint(cl, 10, 63)`);
an empty value is `0` and an error unless `GODEBUG=httplaxcontentlength=1`. Not translated: that
setting is read through `internal/godebug` (`httplaxcontentlength.Value()`, `IncNonDefault()`), not
translated in the part. -/
opaque parseContentLength.impl [GooseExts] [GoGlobalContext] : val

/-- `server.go:1590` `func foreachHeaderElement(v string, fn func(string))`: calls `fn` on each
non-empty, trimmed comma-separated element of `v`. Not translated: it ranges over
`strings.SplitSeq`, names-only in Perennial. -/
opaque foreachHeaderElement.impl [GooseExts] [GoGlobalContext] : val

end code

end net.http

end Perennial
