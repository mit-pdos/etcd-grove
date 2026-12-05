# Review: the streamed request body's contract after ttlhttp F2 (`http.streamHas`, `streamCloseOk`), 2026-12-05

**Target.** The HTTP boundary's stream contract as `http.NewRequest_spec` takes it and `http.roundTripperOk`'s
`RoundTrip` consumes it (`reqStream`), after the F2 fix of `notes/axiom-review/leasehttp-clientdo.md`
(`Proof/net/http/Boundary.lean`: `streamReaderOk`, `streamReads`, `streamCloseOk`, `streamHas`, `bodyHas`,
`NewRequest_spec`, `roundTripperOk`, `errStrOk`/`errTreeOk`), with its producers `io.MultiReader.spec`
(`streamReads` only) and `rafthttp.createSnapBody.spec` (`streamHas` of a `*ioutil.ReaderAndCloser`), branch
`ttlhttp/2026-12-05` at `ae35105b52`, against go1.27.3 `net/http` (`request.go`, `transport.go`, `transfer.go`,
`client.go`, `internal/http2/transport.go`) and `io` (`io.go`, `multi.go`). By the `axiom` skill, Go side only (no Lean
edits were asked for; derivations sketched).

**Claims.** `streamHas rd Pre Φ` = `streamReads` (a `Read` contract from a state `Src r`: a read `ys` keeps
`Pre (r ++ ys)`, `io.EOF` only at a complete stream in `Φ`, any other error unconstrained) ∗ `streamCloseOk rd` (if
`rd`'s dynamic type is in `io.ReadCloser`'s type set, its `Close` returns, pre `True`, post `True`, persistent: any
goroutine, any number of times, concurrently with a `Read`). From it `NewRequest` and `RoundTrip` claim: no panic, and
on an error `errStrOk err` (`Error()` returns, `errTreeOk`: `errors.Is` over its tree returns, no `Format`).

**Evidence.** `examples/axiomcx/streamclose/` (`cd examples && GOTOOLCHAIN=go1.27.3 go test -count=1 -v
./axiomcx/streamclose/`, 2026-12-05: **PASS**, 10 tests (4 programs, 6 measurements); `-count=10 -run TestMain`: each of the four programs
panics 10 of 10 runs). Programs: `http.NewRequest("POST", ...)` and `(&http.Transport{}).RoundTrip` to a `http.Serve`
server on loopback; HTTP/2 measured over h2c (`http.Protocols.SetUnencryptedHTTP2`).

| test | measured |
|---|---|
| `TestMainWriteTo` | **panics** (FW): a body whose `Read` yields `"abc"` then `io.EOF` and whose `WriteTo` panics; on `persistConn.writeLoop` (stack below) |
| `TestMainWriteToCloser` | **panics** (FW): the same body with a `Close` returning `nil` (kept by `NewRequest`, wrapped in `readTrackingBody`, unwrapped by `writeBody`) |
| `TestMainWriteToBytes` | **panics** (FW): a `WriteTo` that sends `"evil"` and returns; the server's handler reads `"evil"`, which is not in `Pre` (`x <+: "abc"`); the program's check panics |
| `TestMainReadErr` | **panics** (F2b): `Read` fails with an error whose `Error()` panics; `RoundTrip` returns that error itself; the caller's `err.Error()` panics, on the caller's goroutine |
| `TestReadErrNoCall` | HTTP/1.1 and HTTP/2, 10 runs each: `RoundTrip`'s error **is** the body's error (`streamclose.badErr`, no wrapper); no `net/http` goroutine calls its `Error()` (the process survives); `Client.Do`'s `*url.Error` over it: its `Error()` returns (`url.Error.Error` formats with `fmt`, which recovers the inner panic) |
| `TestCloseErr` | `Close` returning such an error, 50 runs each: HTTP/1.1 **always** fails `RoundTrip` with `*fmt.wrapError > badErr` (`"net/http: HTTP/1.x transport connection broken: %w"`, `transport.go:2407`), whose `Error()` returns; HTTP/2 ignores it (`ok` 50/50) |
| `TestCloseErrIs` | HTTP/1.1, 20/20: a `Close` error whose `Is` panics is in `RoundTrip`'s error tree: `errors.Is(err, io.EOF)` panics |
| `TestCloseConcurrent` | server answers without reading, the body's second `Read` blocks: HTTP/2 closes the body **after `RoundTrip` returned, on another goroutine (`closeReqBodyLocked`'s `go`), during the blocked `Read`**; HTTP/1.1 never closes it (writeLoop stays in `Read`) |
| `TestCloseTwice` | `Client.Do` on `301`/`302`/`303`: the body is closed **twice** (writeLoop, then `Do`'s `req.closeBody()`); `307` (no `GetBody`): once, the `307` returned |
| `TestInMemoryStream` | a `*bytes.Reader` as a "stream": `NewRequest` sets `ContentLength`/`GetBody`, the real `WriteTo` is used; harmless |

## Verdict: `streamCloseOk` is enough for `Close`; the contract is still false, through `WriteTo` (FW, new) and the errors (F2b, confirmed, on the caller's goroutine)

### Q1 (a): `Close`: enough

Every use of the body's `Close` in go1.27.3 is covered by `streamCloseOk` (pre `True`, persistent, any goroutine):
- `NewRequest` (`request.go:916-918`) wraps a non-`ReadCloser` in `io.NopCloser`, whose `Close` returns `nil`: the
  vacuous case of `streamCloseOk` is right.
- HTTP/1.1: `transport.roundTrip` wraps the body in `readTrackingBody` (`transport.go:814`); `writeBody` closes it after
  the copy or in its deferred close on an error (`transfer.go:350-356, 392-395`), on writeLoop; `req.closeBody()` on
  the error paths of `roundTrip` (`transport.go:617-827`) and in `Request.write` (`request.go:606, 759`), on the
  caller's goroutine. `Client.Do` closes again on a `301`-`303` hop (`client.go:765`; measured: twice).
- HTTP/2: `abortStreamLocked`/`abortRequestBodyWrite` → `closeReqBodyLocked` closes it in a new goroutine
  (`internal/http2/transport.go:321-330`), measured after `RoundTrip` returned and during a blocked `Read`.
- Its error: HTTP/2 drops it; HTTP/1.1 returns it from `writeBody` and `RoundTrip` returns it wrapped (F2b below).
No other resource flows through `Close` (the transport gives nothing back), so `True`/`True` is the right shape.

### Q1 (b) FW: the transport calls the body's `WriteTo`, which nothing specifies (new; `NewRequest_spec`, `roundTripperOk`)

`writeBody` unwraps the body (`unwrapBody`, `transfer.go:437-447`: a `NopCloser`'s inner reader, or a
`readTrackingBody`'s `ReadCloser`) and copies it with `io.CopyBuffer` (`doBodyCopy`, `transfer.go:421-430`), which
calls the source's `WriteTo` if it has one (`io.go:407-411`) before anything else. `io.NopCloser` of a reader with
`WriteTo` is `nopCloserWriterTo`, whose `WriteTo` forwards (`io.go:702`); the `GET` probe's `io.MultiReader(
finishAsyncByteRead, body)` (`transfer.go`, `probeRequestBody`) forwards too (`multi.go:44-65`). So on HTTP/1.1 the
body's `Read` is never called if its type has `WriteTo`; `streamReads` speaks only of `Read`. (HTTP/2's
`writeRequestBody` calls `body.Read` directly, `internal/http2/transport.go:1700`; the `ReaderFrom` path of
`bufio.Writer`/`TCPConn`, which type-asserts for `*os.File`, `*net.TCPConn`, is reached only with a known
`ContentLength`, i.e. only for `NewRequest`'s in-memory types, never for a stream of unknown length.)

A body type `T` with a `Read` meeting `streamReaderOk` (here `Pre x := x <+: "abc"`, `Φ x := x = "abc"`, `Src r` the
offset) and no `Close` meets `streamHas` (`streamCloseOk` vacuous); with a `Close` returning `nil` too. Its `WriteTo`
is unconstrained:
- **panicking** (`MainWriteTo`, `MainWriteToCloser`): the program dies on writeLoop:
  ```
  panic: streamclose: the request body's WriteTo
  streamclose.(*wtReader).WriteTo
  io.nopCloserWriterTo.WriteTo
  io.copyBuffer / io.CopyBuffer
  net/http.(*transferWriter).doBodyCopy / writeBody
  net/http.(*Request).write
  net/http.(*persistConn).writeLoop
  created by net/http.(*Transport).dialConn
  ```
- **lying** (`MainWriteToBytes`): `WriteTo` sends `"evil"`; the server's handler reads bytes outside `Pre`, which
  `reqSendOk`/the handler's `bodyStream` contract excludes, and the program's check of them panics. This one breaks
  the protocol claim even with a `WriteTo` that returns.

Derivation (sketch, as `leasehttp-clientdo.md`'s F2): `NewRequest_spec` at `K = .stream Pre Φ` with `streamHas` proved
of `&wtReader{}` (its `Read` by the Goose translation; `streamCloseOk` by `typeSetContains` false, no `Close`), then
`roundTripperOk`'s `RoundTrip` (from `rafthttp.NewRoundTripper.spec` or any producer) at a protocol whose `req`/`sreq`
hold; the triple says no panic. For `MainWriteToBytes`, the server side as in `renewhttpanyurl` (`Serve_ok`, a handler
whose reads are in `Pre` by `bodyRead_ok`), the check discharged by `Pre`.

Not reached by proved code: rafthttp's body is a `*ioutil.ReaderAndCloser` (`struct{ io.Reader; io.Closer }`, method
set `Read`, `Close` only), so the transport calls its `Read`; leasehttp sends fixed bodies. `io.MultiReader`'s result
(which has `WriteTo`) gets only `streamReads`, so it cannot be sent directly: but `streamCloseOk` of it is vacuously
provable (no `Close`), so `streamHas` of a bare `*multiReader` is derivable today. Its `WriteTo` does forward to the
parts' `WriteTo`/`Read`, so the snapshot's parts are safe in Go; the spec simply does not say so.

**Suggested fix.** Exclude `WriteTo` in `streamHas` (not `streamReads`, so `io.MultiReader.spec` stays), e.g.

```lean
def streamHas (rd : GoInterface) (Pre Φ : List w8 → Prop) : IProp GF :=
  iprop(streamReads rd Pre Φ ∗ streamCloseOk rd ∗
    ⌜∀ ri, rd = GoInterface.ok ri → methodSet ri.ty !! go!"WriteTo" = none⌝)
```

(true of `*ioutil.ReaderAndCloser`, so `createSnapBody` re-proves with a `rfl`-style method-set fact; it also excludes
`*bytes.Buffer`/`*bytes.Reader`/`*strings.Reader` as streams, which are `readerHas`'s fixed bodies anyway). The
alternative, a `WriteTo` contract equivalent to repeated `Read`s, is heavier and has no user. Docstrings of
`streamHas`/`NewRequest_spec` should say why (`transfer.go:421-447`, `io.go:407`).

### Q2 F2b: confirmed, but in the caller, not in net/http's goroutines

- **Read error** (`MainReadErr`, 10/10): `RoundTrip` returns the body's `Read` error **itself** on HTTP/1.1 (writeLoop
  unwraps `requestBodyReadError` and records it, `transport.go:2837-2845`; `mapRoundTripError` returns `req.err`,
  `:2383-2389`) and on HTTP/2 (`TestReadErrNoCall`). `roundTripperOk`'s error arm claims `errStrOk err`, so a caller's
  `err.Error()` is proved to return; in Go it panics, on the caller's goroutine:
  ```
  panic: streamclose: the body error's Error
  streamclose.badErr.Error(...)
  streamclose.MainReadErr()
  ```
  No net/http goroutine calls it: the only formatting of it there is `pc.close(fmt.Errorf("write error: %w", err))`
  (`transport.go:3098`), on the caller's goroutine, and `fmt` recovers a panicking `Error` (`%!v(PANIC=Error
  method: ...)`); the process survives every run of `TestReadErrNoCall`. Through `Client.Do`, the `*url.Error`'s
  `Error()` returns (again `fmt`), so `errStrOk` of `Do`'s top error holds; its tree still holds the bad error (only
  `Is`/`Unwrap` matter to `errTreeOk`, and `badErr` has neither: harmless there).
- **Close error**: HTTP/1.1 turns every `Close` error into `RoundTrip`'s error (50/50; `*fmt.wrapError > err`), whose
  `Error()` returns, but whose tree contains the `Close` error: one with a panicking `Is` makes `errors.Is` on
  `RoundTrip`'s error panic (`TestCloseErrIs`, 20/20). `errStrOk` includes `errTreeOk` of the whole tree, so
  `streamCloseOk`'s `True` post is too weak for the same reason. (HTTP/2 drops it.) Also: a `Close` error makes an
  otherwise successful HTTP/1.1 exchange fail; `netErr`'s docstring should mention it (the error arm allows it).
- Not reached by proved code in Go (the snapshot pipe's errors are the backend's; rafthttp logs with `zap.Error`,
  which recovers too), but the boundary's claim is false as stated for any `streamHas` body.

**Suggested fix** (as `notes/audit.md`'s row proposes): `errStrOk err` in `streamReaderOk`'s post (every `Read`
error) and in `streamCloseOk`'s post; threaded through `io.rcCloseOk`, the pipe's and `backend.readerStreams`'s
`Read`/`Close` facts, `snap.Message.fields.spec`'s `Close` triple and `rdCloseOk`. Equivalent and lighter: require
it only of errors other than `io.EOF` (`io.EOF` is `errStrOk` already).

### Q3: `streamReads` vs a concurrent `Close`: nothing claimed that `Close` can falsify

`streamCloseOk`'s triple has pre `True`: whoever proves it cannot use `Src`, so a proved `Close` can only touch the
`Read` state through an invariant, and the `Read` contract holds whatever `Close` did (the logic enforces it; a
`Read` failing after `Close` with a non-`EOF` error meets the contract, which constrains only `io.EOF`). The one place
where both facts are trusted rather than proved is the snapshot pipe (`rdCloseOk` of the exact-size reader from
`io.rcCloseOk`, `NewMessage`'s premise; `backend.readerStreams`): in go1.27.3 a `PipeReader.Read` concurrent with or
after `PipeReader.Close` returns `io.ErrClosedPipe` (`pipe.go`, `readCloseError`: `rerr` set by `CloseWithError(nil)`
→ `ErrClosedPipe`), never `io.EOF`, and data it does return is a writer's next bytes (still in `Pre`); the
exact-size reader turns a short `EOF` into `ErrShortRead`. So `io.EOF` (the only claim with content) is not produced by
a concurrent `Close`. Measured shape: HTTP/2 does close during a blocked `Read` (`TestCloseConcurrent`).

## Not tried

The Lean counterexamples (the derivations above are sketches; no Goose project was added). Bodies with `Len`,
`Seek`, `Stat`, `SyscallConn` (`net`'s sendfile/splice assertions): unreachable for a stream of unknown length
(above). `Expect: 100-continue` (`Request.write` then closes the body without reading it, `request.go:759`, a `Close` already
covered; whether a header spec lets a client set it was not checked),
`CONNECT` (excluded: `POST`/`GET` only), `Request.GetBody`-based retries (no `GetBody` for streams; `rewindBody`
fails on a read body).

## Applied (2026-12-05, ttlhttp)

- FW: `streamHas` gains `⌜∀ ri, rd = ok ri → methodSet ri.ty !! "WriteTo" = none⌝` (not `streamReads`, so `io.MultiReader.spec` is unchanged); `createSnapBody` proves it from `ReaderAndCloser`'s method set.
- F2b: open, recorded in `notes/audit.md`; the fix (`errStrOk` through `io.rcCloseOk`, the pipe, `readerStreams`, `snap.Message.fields`, `rdCloseOk`) is its own item.

## Applied (2026-12-05, f2b)

- F2b: fixed on `f2b/2026-12-05`. `Close` by F2b-1 (`streamCloseOk` and `rcCloseOk` with `errStrOk`/`nil`,
  `snap.closeErr`); `Read` by F2b-2 (`streamHas` reads at `E := http.errStrOk`, through `MultiReader`,
  `readerStreams`, the pipe and `CloseWithError`'s premise, discharged from bbolt's `Tx.WriteTo` through
  `io.CopyN`): reviews `pipe-write-errstr.md`, `stream-read-errstr.md`.
