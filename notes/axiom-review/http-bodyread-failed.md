# A request body after a failed `Read`: `bodyFailed` and the specs over it (#85 hashkv3, 2026-12-05)

An independent review, by the `axiom` skill, of the proposed restatement in commit `b4a41dc0ef`
(branch `i85-bodyrev/2026-12-05`; text for coordinator-E, #85 7426660907; the Lean proofs over it not
yet repaired) of `Proof/net/http/Boundary.lean` (axioms in `Proof/net/http/Axioms.lean`). Go:
go1.27.3 (`etc/goose.py`'s `GO_TOOLCHAIN`), source at
`/root/go/pkg/mod/golang.org/toolchain@v0.0.1-go1.27.3.linux-amd64/src`. HTTP/2's server is
`net/http/internal/http2/server.go` and `pipe.go` in this toolchain (not a bundled `h2_bundle.go`).
The Go check is `examples/axiomcx/bodyreadfail/`: 24 tests, all PASS at go1.27.3, also with
`-race -count=5`.

## The statements

- `bodyFailed rd R r` (new, opaque, no law): the body's reader after a `Read` returned an error other
  than `io.EOF`.
- `bodyRead_spec` (axiom `http.bodyRead_ok`): from `bodyReader rd R r`, a `Read` returns `n = |ys|`,
  `|ys| ≤ |p|`, `p ↦* (ys ++ xs.drop |ys|)`, and either `err ∈ {nil, EOF}`, `r ++ ys <+: R.body`, EOF
  only at `R.body`, the state `bodyReader rd R (r ++ ys)`; or another error and `bodyFailed rd R (r ++ ys)`.
  The error has an `mbErrTree` and is `ptrTyped`.
- `ReqBodyClose_spec` (`http.ReqBodyClose_ok`): `Close` from `bodyReader ∨ bodyFailed` returns an
  error whose `Error()` returns (`errStrOk`).
- `readerOkUntil Out ri S F E` (new): `io.readerOkOut`'s contract from `S r`, but a `Read` that returns
  an error (EOF included) leaves `F (r ++ ys)`, from which nothing is read.
- `MaxBytesReader_spec` (`http.MaxBytesReader_ok`): over a wrapped reader keeping `readerOkUntil
  io.scratchOut ri S F E` (was `io.readerOkOut`); the give-back of the wrapper's state is now
  `r <+: r'` and `S r' ∨ F r'`.
- `prefixReaderOk rd Src Fail B e` and `ReadAll_spec` (`http.ReadAll_ok`): the prefix contract with
  a failed state `Fail` after a non-EOF error; `io.ReadAll`'s post on an error is `∃ ys, Fail ys` (was
  `Src ys`).
- Also checked, unchanged: `bodyStreamRead_spec` (`http.bodyStreamRead_ok`), whose state after an
  error stays `bodyStream rd Pre Φ (r ++ ys)`.

## Verdict

| statement | verdict |
|---|---|
| `bodyFailed`, `bodyReader` | **survives**: Go's body reader after a non-EOF error is what `bodyFailed` describes, a state nothing is promised of except `Close` |
| `bodyRead_spec` | **survives**: every path that returns `nil` or `io.EOF` is a prefix of the body, `EOF` only at its end; every early end and every server-side close returns an error other than `io.EOF` |
| `ReqBodyClose_spec` | **survives**: `Close` after any failed `Read` (HTTP/1 and HTTP/2) returns `nil` or an error whose `Error()` returns, and does not panic |
| `readerOkUntil`, `MaxBytesReader_spec` | **survives**: `maxBytesReader` never calls the wrapped reader after it returned an error (`EOF` included) or after the limit; its error is sticky; the give-back holds |
| `prefixReaderOk`, `ReadAll_spec` | **survives**: `io.ReadAll` never calls `Read` after an error; the post is true |
| `bodyStreamRead_spec` | **survives** this check: after a non-EOF error, Go's chunked and HTTP/2 readers return the same error forever, or `ErrBodyReadAfterClose`, never `EOF` or more bytes, so the state it gives back promises nothing Go breaks. It depends on streamed bodies arriving chunked (HTTP/1) or over HTTP/2 (below) |

No refutation. The previous `bodyRead_spec`'s defect (the state after `io.ErrUnexpectedEOF` was still
`bodyReader`, whose next `Read` the spec said returns `EOF` only at the end of `R.body`) is fixed by
the new text: `TestReadAfterUnexpectedEOF` (copied from `examples/premisefix/readallclose`) and
`TestCLShort` show Go returning `(0, io.EOF)` 10 bytes into a 1000-byte body, and the new spec puts
that state in `bodyFailed`.

## The Go code the verdicts rest on

- HTTP/1 body, `net/http/transfer.go`: `(*body).Read` (`:847`) returns `ErrBodyReadAfterClose` once
  `closed`; `readLocked` (`:860-906`) returns `(0, EOF)` once `sawEOF`. `sawEOF` is set only when the
  source returns `io.EOF`: with a `Content-Length` source (`*io.LimitedReader`) whose `N > 0` that
  error becomes `io.ErrUnexpectedEOF` (the motivating case), with `N == 0` it is a real end; chunked:
  after a trailer read that succeeds (a bad trailer sets `sawEOF = false, closed = true` and returns
  the trailer's error). It also returns `EOF` early with data when `N` reaches 0 (`:894-899`).
  `Close` (`:1003-1047`): nothing if `closed` or `sawEOF`; otherwise (server bodies have
  `doEarlyClose`) discards up to 256 KiB + 1 through `readLocked` and returns that read's error, or
  gives up if more than 256 KiB of a `Content-Length` remains; never panics.
- The server's own close, `net/http/server.go:1456-1484` (`chunkWriter.writeHeader`): when the
  response header is written while the body is unread, a `Content-Length` body with 256 KiB or more
  left is left alone (`tooBig`: the connection closes after the reply), otherwise the server calls
  `w.reqBody.Close()` (the discard): the handler's later `Read`s return `ErrBodyReadAfterClose`. No
  bytes are skipped under the handler's feet, and no `EOF` appears short of the body.
- `connReader.Read` (`server.go:823`): its panics (`invalid concurrent Body.Read call`, after
  hijack) need a second reader of the connection; the background read starts only after the body's
  `EOF` (`server.go:2143-2146`, `registerOnHitEOF`), after which the body never reads the connection
  again (`sawEOF`). `hitReadLimit`'s `EOF` cannot happen in a body: the limit is infinite once the
  header is read (`server.go:1067`).
- `expectContinueReader` (`server.go:988-1019`): passes the body's results through, or
  `ErrBodyReadAfterClose` once closed.
- Chunked, `net/http/internal/chunked.go`: `chunkedReader.err` is sticky (every error, the
  connection's deadline errors included; `Read` returns `(n, cr.err)` and loops only while it is nil).
- HTTP/2, `net/http/internal/http2/server.go`: `requestBody.Read` (`:2465`) returns `EOF` only after
  the pipe did (or with no body: `pipe == nil`), `Close` (`:2453`) breaks the pipe and returns `nil`.
  `endStream` (`:1820`) closes the pipe with `io.EOF` only when the declared `Content-Length` matches
  the bytes received, otherwise with an error; `closeStream` (`:1572`) with the reset's
  `StreamError` or `errClientDisconnected`; the read deadline with an `os.ErrDeadlineExceeded`
  wrapper. `pipe.go`: the first close wins (`closeWithError`, `:122`), and once the buffered data is
  drained `Read` returns that error every time.
- `maxBytesReader.Read` (`net/http/request.go:1234-1274`): `if l.err != nil { return 0, l.err }`
  first; `l.err = err` after every in-limit call of the wrapped reader (so a wrapped `EOF` or error is
  returned from then on without calling it); past the limit `l.err = &MaxBytesError{}`; `len(p) == 0`
  returns `(0, nil)` without calling it.
- `io.ReadAll` (`io/io.go:709-750`): returns right after the first `Read` returning a non-nil error.

## Attacks

| attack | outcome | test |
|---|---|---|
| HTTP/1 `Content-Length`, exact: `EOF` only at the end, and after it | holds: `EOF` with the last bytes (or `(0, EOF)`), then `(0, EOF)`; `Close` nil | `TestCLExact` (1, 64, 1000 bytes) |
| HTTP/1 `Content-Length`, short (connection ends): an `EOF` short of the body from a `bodyReader` state | blocked: the failing `Read` returns `io.ErrUnexpectedEOF` (→ `bodyFailed`); the `(0, EOF)` after it is from `bodyFailed`, of which nothing is promised. This is the previous text's defect, fixed | `TestReadAfterUnexpectedEOF`, `TestCLShort` |
| HTTP/1 early close by the handler, then `Read` | `ErrBodyReadAfterClose` (no spec gives a reader state after `Close`: it consumes `bodyReader ∨ bodyFailed`) | `TestCLEarlyClose` |
| **The server closing the body when the response header is written first** (`chunkWriter.writeHeader`'s discard): the handler still holds `bodyReader rd R r`; does a later `Read` return `EOF` short, or skip bytes with `nil`? | blocked: under 256 KiB left (and every chunked body) the server calls `Close`, so the next `Read` is `(0, ErrBodyReadAfterClose)` → `bodyFailed`; 256 KiB or more left: the body is untouched, the reads continue, `EOF` at the end. With a truncated body the discard's `Close` sets `closed` too | `TestHeaderFirstSmall` (1 and 4096 response bytes, which flushes), `TestHeaderFirstLarge` (300 KiB), `TestHeaderFirstChunked` (small, 400 KiB) |
| HTTP/1 chunked, valid | `EOF` exactly at the end of the stream, then `EOF` | `TestChunkedValid` |
| HTTP/1 chunked, truncated (mid-chunk, between chunks, mid-size-line) | `io.ErrUnexpectedEOF`, sticky; `Close` returns it (an error with `Error()`) | `TestChunkedTruncated` |
| HTTP/1 chunked, malformed framing | `malformed chunked encoding`, sticky | `TestChunkedMalformed` |
| HTTP/1 chunked, bad trailer (truncated, no colon) | the trailer's error with the last bytes, then `ErrBodyReadAfterClose`; `Close` nil | `TestChunkedBadTrailer` |
| `Expect: 100-continue`, full or short after the `100` | the same as without it (through `expectContinueReader`): `EOF` at the end; short: `ErrUnexpectedEOF` then `(0, EOF)`, as above | `TestExpectContinue` |
| `Expect: 100-continue` with the response header written first (no `100`, the client sends nothing and closes) | an error (observed: `ErrBodyReadAfterClose`), not `EOF` | `TestExpectHeaderFirst` |
| Read deadline (HTTP/1, `Content-Length`) | `*net.OpError` timeout, then the same while the deadline stands; `Close` returns that error (`Error()` returns) | `TestDeadlineHTTP1` |
| Read deadline cleared after the error (HTTP/1) | `Content-Length`: not sticky (`bufio.Reader` reports a read error once): the rest is delivered, `EOF` at the end, all a correct continuation; the new text promises nothing here (`bodyFailed`), so nothing is false. Chunked: sticky even after the deadline is cleared | `TestDeadlineReset` |
| HTTP/2 (h2c, hand-written frames) `END_STREAM` short of `content-length` | `request declared a Content-Length of 100 but only wrote 10 bytes`, sticky, never `EOF`; `Close` nil | `TestH2ShortOfContentLength` |
| HTTP/2 exact `content-length`, and none | `EOF` at the end of the stream, then `EOF` | `TestH2Complete` |
| HTTP/2 `RST_STREAM` mid-body (with and without `content-length`) | `stream error: stream ID 1; CANCEL`, sticky; `Close` nil | `TestH2Reset` |
| HTTP/2 over TLS, Go's client cancelled mid-upload (with and without a length) | the client resets the stream: the same sticky stream error; `Close` nil | `TestH2TLSCancelled` |
| HTTP/2 header first | no discard: the reads go on, `EOF` at the end | `TestH2HeaderFirst` |
| HTTP/2 read deadline | `i/o timeout` (`os.ErrDeadlineExceeded`), sticky | `TestH2Deadline` |
| `MaxBytesReader`: does it call the wrapped reader in `F` (after a wrapped error or `EOF`)? | never (`l.err` checked first, set to every in-limit result): a guard reader recording calls after its error was never hit; the wrapped reader's calls ≤ the wrapper's `Read`s up to its first error | `TestMaxBytes` (6 cases), `TestH2MaxBytes` |
| `MaxBytesReader`: is its error sticky? | yes: the same value (the same `*MaxBytesError` pointer, or the wrapped error, `EOF` included) on every later `Read` | `TestMaxBytes` |
| `MaxBytesReader` over-limit path: the give-back `r <+: r'`, `S r' ∨ F r'` | holds: past the limit the wrapper delivers `l.n` of the wrapped reader's `n` bytes (`r` is a prefix of the wrapped reader's `r'`), and the wrapped reader is in `S r'` (it returned `nil`) or `F r'` (an error); e.g. limit 3: delivered 3, wrapped read 4; limit 5 of a truncated body: delivered 5, wrapped read 6 with `nil` | `TestMaxBytes` |
| `readerOkUntil` enough for `MaxBytesReader`? (does the wrapper need anything from `F`?) | yes, enough: the wrapper's code never touches the wrapped reader after an error, and its own contract after its error is `(0, l.err)` without the wrapped reader. A request body keeps `readerOkUntil` with `S := bodyReader`, `F := bodyReader ∨ bodyFailed` (`EOF` leaves `bodyReader`), whose give-back `ReqBodyClose_spec` takes | argued from the code |
| `io.ReadAll` over `prefixReaderOk`: a `Read` after a non-EOF error, or the post | never (`io.go:724-740`); a reader panicking on a call after its error is not hit, over a failing body too; the post: `nil` only on `err == EOF`, which `prefixReaderOk` gives only at `B` from `Src`; on another error one `Fail ys`, the last `Read`'s | `TestReadAllStopsAtError` |
| `Close` after a failed read (HTTP/1: after `ErrUnexpectedEOF`, a deadline, a chunked error, a bad trailer, the server's close; HTTP/2: after every error above) | no panic in any run; `nil`, or an error whose `Error()` returns (`unexpected EOF`, `malformed chunked encoding`, the `*net.OpError`), checked in the handler | every test's `wait` |
| `bodyStreamRead_spec`: after a non-EOF error its state stays `bodyStream`; does a later `Read` return `EOF` (claiming `Φ`) or bytes outside `Pre`? | no: chunked errors are sticky (`chunkedReader.err`), a bad trailer and the server's discard close the body, HTTP/2's pipe error is sticky; every later `Read` returns `(0, same error)` or `(0, ErrBodyReadAfterClose)`. The one Go reader that does return `(0, EOF)` after an error is HTTP/1 `Content-Length`'s; a streamed body never arrives that way through the boundary (Go's client sends a body of unknown length chunked, or with `Content-Length: 0` when its probe finds it empty; the boundary has no setter of `Request.ContentLength`; Go's HTTP/2 client sends no length and resets the stream on a failing body). If a boundary spec ever lets a client set `ContentLength` on a streamed request, the same defect appears here | `TestChunked*`, `TestH2*`, `TestDeadlineReset` |

## Remarks (not soundness)

- `ReadAll_spec` is no longer an instance of Perennial's proved `io.ReadAll.spec`
  (`Perennial/Spec/io/ReadAll.lean`): that spec takes `io.readerOk`, a `Read` triple from every state
  `S r`, and `prefixReaderOk` gives none from `Fail`. The axiom is still true of Go (`io.ReadAll` stops
  at the first error), but the derivation in `notes/axiom-review/http-readall-src.md` ("Why the new
  post holds") no longer goes through as written. A Perennial `io.ReadAll` spec over a
  `readerOkUntil`-shaped contract (an error state that is not read) would make it one again: a
  candidate entry for `notes/perennial-changes.md`.
- Proofs to repair with the new arity (compile breakage, not trust): `bodyReader_prefixOk` and
  `bodyReader_readerOk` (`Boundary.lean:1900-1925`; the latter, Perennial's single-state
  `io.readerOk`, is no longer derivable and must become the docstring's `bodyReader_readerOkUntil`),
  `ioutil.NewLimitedBufferReader.spec` (`Spec/go_etcd_io/etcd/pkg/v3/ioutil/NewLimitedBufferReader.lean`,
  proved: it threads `prefixReaderOk rd Src B e` and needs `Fail`; true of Go, its `Read` passes the
  wrapped reader's results through), and the handlers using them (`pipelineHandler__ServeHTTP`,
  `leaseHandler__ServeHTTP`).
- After a deadline error the HTTP/1 `Content-Length` reader can resume and deliver correct bytes
  (`TestDeadlineReset`): the new text gives that up (nothing after `bodyFailed`), which no etcd
  handler needs.

## Not tried

- A Lean counterexample (none needed: nothing refuted).
- Hijacked connections, `Server.Shutdown` mid-read, HTTP/1 pipelining, a TLS record error mid-body
  (argued: the connection's error passes through as a non-EOF error, as the deadline's does).
- HTTP/2 flow-control and `GOAWAY` errors, more `DATA` than the declared length, request trailers
  (argued from `pipe.go`: every close is with an error other than `io.EOF` except `endStream`'s
  matching one).
- `Read` with `len(p) == 0` (argued: `(0, nil)` or a pending error, no state change beyond the spec's).
- Two goroutines reading one body at once (excluded: `bodyReader` is exclusive).
