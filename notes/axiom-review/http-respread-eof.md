# Review: `http.respRead_spec`'s EOF clause (T1 (B) of `notes/ttlhttp-plan.md`, 2026-12-05)

**Target.** `http.respRead_ok : respRead_spec H` (`Proof/net/http/Axioms.lean:133`), statement
`respRead_spec` (`Proof/net/http/Boundary.lean:1391`) as strengthened on branch `ttlhttp/2026-12-05`
(`42d16b68e6`, "T1 texts"; checked at `90429e1ebf`): a response body's `Read(p)` returns `n`, `err` with
`sint.Z n = ys.length ≤ len(p)`, `r ++ ys` a prefix of some `w` with `□ resp R γk st w`, `errStrOk err`,
`io.ptrTyped err`, and, new,

    (⌜err = eof ∧ R.meth ≠ go!"HEAD"⌝ → □ (H.proto R.host).resp R γk st (r ++ ys))

"a read that returns `io.EOF` has delivered the whole body". The server-side obligations meant to make it
true, read with it: `respWrite_spec` (:1408), `respWriteHeader_spec` (:1422), `Flush_spec`, `Error_spec`
(:1566), `handlerDone`/`handlerOk` (:1178), `hdrsReady`/`respHdrsOk`/`respNoKeys` (:626), `Proto.srvOk`/
`srvAnswers`, `Serve_spec` (a zero `http.Server`: HTTP/1 only, no timeouts), `NewRequest_spec` (`GET`/`POST`
only). Go: go1.27.3 (`etc/goose.py`'s `GO_TOOLCHAIN`), `net/http/server.go`. By the `axiom` skill, for
coordinator-E. Earlier reviews of the same specs: `http-readall-prefix.md` (the prefix conjunct; raw keys),
`http-hdr-canonical.md`, `http-srvbody.md`, `http-connclose.md`.

**Evidence.** `examples/axiomcx/respreadeof/` (new): a real server and three clients (Go's `http.Transport`,
etcd's `transport.NewTimeoutTransport`, HTTP/2 over TLS), as `examples/axiomcx/readallresp`. Unlike
`readallresp`'s `TestReadAllEOFWhole`, which compares the bytes read with the bytes the `Write`s *reported*
written (the writer's recorded state), the test tracks the states the specs **asked** `resp` of
(`respWriteHeader_spec`: `(st, [])`; `respWrite_spec`: `(st.getD 200, w ++ bs)` before the call; `Error_spec`:
`(code, msg ++ "\n")`) and checks, at every `io.EOF`, that `(status, bytes read)` is one of them. The two sets
differ: a failed `Write` records `w ++ bs.take k` but asked `resp` only of `w ++ bs`.

    cd examples && GOTOOLCHAIN=go1.27.3 go test ./axiomcx/respreadeof/ -v -count=1 -timeout 300s
    ok  github.com/mit-pdos/etcd-grove/examples/axiomcx/respreadeof  2.0s   (2026-12-05, all PASS)

`TestGap*` pass when Go shows the gap; `TestEOFAsked` (controls), `TestSrvAnswerEOF`, `TestReadErrTypes` pass
when the clause holds.

## Verdict

**Refuted in Go (Lean counterexample not built); needs narrowing.** Three handlers that every server-side spec
admits make a read return `io.EOF` at a `(status, body)` no spec asked `resp` of, so the clause gives
`□ resp R γk st (r ++ ys)` of a state the protocol may exclude. All three on HTTP/1, the only protocol
`Serve_spec`'s server speaks; the second also on HTTP/2. The pre-existing conjuncts (prefix, `n`, `errStrOk`,
`ptrTyped`) survive every attack. The three gaps are closed by two premise narrowings on the server side
(below), after which every attack tried fails.

### F1: a first `Write` that fails at `n = 0` commits `(200, [])` unasked (handler-set `Content-Length: 0`)

`respWrite_spec` from `respWriter none []` asks `resp 200 ([] ++ bs)` and, on an error, records
`(some 200, [] ++ bs.take k)` with `k = 0` allowed. Go's `response.write` (`server.go:1679-1706`) calls
`WriteHeader(StatusOK)` first, then, when the handler's declared `Content-Length` is exceeded, returns
`0, ErrContentLength`. A handler doing `w.Header().Set("Content-Length", "0")` (canonical key, value `"0"`
`hdrValOk`, not in `respNoKeys`: `respHdrsOk` holds; `respHdrsOk_hdrSet` proves it) then `w.Write("abc")` returns
normally (`handlerDone`'s first arm, state `(200, [])`). Go sends `200` with `Content-Length: 0`; the client's
body is `NoBody`, whose `Read` is `0, io.EOF`. The clause gives `□ resp R γk 200 []`; only `resp 200 "abc"` was
asked. (`TestGapContentLengthZero`: h1 and etcd show it; HTTP/2 answers with a stream error, no `io.EOF`.)

The only `n = 0` failures of `response.write` are `ErrHijacked` (no spec reaches `Hijack`), `ErrBodyNotAllowed`
(`bodyAllowedForStatus`, transfer.go:469: only after a `WriteHeader(204/304)`, which asked `(st, [])`; status
`none` becomes `200`) and `ErrContentLength`; `w.contentLength` is set only from the handler's `Content-Length`
(`server.go:1245-1251`) or, at `finishRequest`, by the server itself (`:1387`, after the last write). A failure
with `0 < k < len(bs)` comes from the connection's writer (`chunkWriter.Write`, `:377-400`, closes the
connection on any error), after which no terminating chunk or remaining `Content-Length` bytes are sent: no
`io.EOF` unless the body is close-delimited (F3).

### F2: `http.Error` with a status that has no body (204, 304)

`Error_spec` asks `resp code (msg ++ "\n")` for any `200 ≤ code ≤ 999` and records that state. Go's `Error`
(`server.go:2373-2393`) calls `WriteHeader(code)` and `fmt.Fprintln(w, msg)`, whose `Write` returns
`0, ErrBodyNotAllowed` for 204 and 304. The client reads an empty body and `io.EOF`: the clause gives
`resp code []`, never asked. (`TestGapErrorNoBodyStatus`: all three clients, both codes.) The recorded state
(`msg ++ "\n"`) is also not what Go holds, but no other spec observes it. No etcd caller passes 204 or 304 (the
seven `Error_spec` users pass literal 4xx/5xx codes).

### F3: a close-delimited body cut by a panic (handler-set `Transfer-Encoding: identity`)

`respHdrsOk` admits the canonical `Transfer-Encoding: identity`. Go's HTTP/1.1 server then sends no length and
closes the connection after the reply (`server.go:1534-1537`). On a panic, `conn.serve`'s recover (`:1955-1973`)
calls `c.close()`, whose `finalFlush` flushes the *connection's* `bufio.Writer` (`:1792-1812`) but not the
*response's* 2048-byte one; the client reads up to the connection's end, which for a close-delimited body is
`io.EOF`. A `Write` that overflows the response buffer passes part of its bytes on (`bufio.Writer.Write` fills
the buffer and flushes it). Handler: set the header, `Write(100 × 'x')`, `Write(3000 × 'y')`, `panic`. Asked:
`x¹⁰⁰`, `x¹⁰⁰y³⁰⁰⁰`; the client reads `x¹⁰⁰y¹⁹⁴⁸` and `io.EOF` (`TestGapIdentityPanic`, h1 and etcd, with
`http.ErrAbortHandler` and with another value). `handlerDone`'s first arm admits the panic after the commit. The
prefix conjunct holds (it is a prefix of an asked state); only the EOF clause fails.

Outside the model, the same happens with a `CONNECT` answered 2xx (`server.go:1517-1521`: a tunnel, no framing;
`TestConnectInfo`, logged only): `NewRequest_spec` builds only `GET` and `POST`, so no model client sends one.

### The Lean counterexample (not built)

F1's: protocol `resp R γk st w := ⌜st = 200 ∧ w = "abc"⌝ ∨ ⌜(st, w) ∈ srvAnswers⌝`, `rhdr := True`,
`req := True`, nothing streamed (so `srvOk`, `namesOnlyOk` hold); the handler `Header().Set("Content-Length",
"0")` (`HeaderSet_spec`, `respHdrsOk_hdrSet`), `w.Write([]byte("abc"))` (`respWrite_spec`, error ignored),
return; the client `NewRequest("GET", …)`, `RoundTrip` (a `roundTripperOk`), one `Read` of a 1-byte slice, and
`if n == 0 && err == io.EOF { panic("unreachable") }`. The clause gives `resp R γk 200 []`, which is `False`
(no `srvAnswers` status is 200), so the branch is dead in the proof; Go takes it. Every step is a `wp_apply` of
an axiom etcd's proofs already use. Not built: the brief asked for the Go check and the review.

## Attacks that fail (the clause holds)

Each a subtest of `TestEOFAsked` on the three clients unless noted:

| attack | outcome |
|---|---|
| complete bodies, implicit `200`, auto `Content-Length` or chunked (`write-return`) | EOF at the last asked state |
| empty `Write` only (`empty-write`); `WriteHeader(202)` only | EOF at `(200, [])`/`(202, [])`, asked (`Write([])` asks `resp 200 []`) |
| `WriteHeader(204/304)` then `Write` (`ErrBodyNotAllowed`) | EOF at `(st, [])`, asked by `WriteHeader` |
| `http.Error(…, 500)`, with a handler `Content-Length` set (Error deletes it) | EOF at `(500, "bad\n")`, asked |
| `Content-Length: 3`, `Write("abc")`, `Write("d")` (`ErrContentLength`, k = 0) | EOF at `abc`, asked (HTTP/2: `Write` reports 1, nil; the client errors) |
| `Content-Length: 3`, `Write("ab")`, `Write("cd")` (server's `written` 4 ≠ 3: connection closed) | `unexpected EOF` |
| `Content-Length` exact, panic mid-buffer / after `Flush` | `unexpected EOF` / EOF at the whole asked body (readallresp's `cl-complete-*` too) |
| chunked, panic mid-buffer / after `Flush` | `unexpected EOF` (HTTP/2: `StreamError`) |
| handler-set `Transfer-Encoding: chunked` | Go deletes it and chunks: EOF at the asked body |
| `Transfer-Encoding: identity`, return normally / `Flush` then panic | EOF at the asked body: only a mid-`Write` flush breaks it (F3) |
| `Connection: close`, return / panic mid-buffer | whole / `unexpected EOF` (still chunked) |
| `MaxBytesReader` over its limit (`Connection: close` set by `requestTooLarge`), then `Write` | EOF at the asked body |
| `HEAD` | body dropped, EOF at `[]`: excluded by the clause, rightly |
| server-made answer: a 2 MiB header (`TestSrvAnswerEOF`, 5 runs) | `431` with `431 Request Header Fields Too Large`, EOF: an `srvAnswers` pair, covered by `srvOk` |
| 1xx | unreachable: `respWriteHeader_spec` asks `200 ≤ st`; Go's client skips 1xx (readallresp's `early-hints`) |
| gzip transparent decompression | `Content-Encoding` is in `respNoKeys`, keys canonical (`http-readall-prefix.md`) |
| HTTP/1.0 responses (close-delimited) | Go's client always sends HTTP/1.1; the server answers 1.0 framing only to a 1.0 request |
| server `WriteTimeout`, hijacked connections | unreachable: `Serve_spec`'s server is a zero `http.Server` (no timeouts); no spec gives `Hijack` |
| `Read` after a (concurrent) `Close` | `http: read on closed response body`, never `io.EOF` (`TestReadErrTypes`); `NoBody` returns `io.EOF` after `Close`, but only for a body that is empty in full, so at the same state |

**`n`, `ys.length ≤ len(p)`.** Every reader in the client's chain (`body`/`bodyEOFSignal`/`cancelTimerBody`,
HTTP/2's `transportResponseBody` over its `pipe`, `NoBody`) returns what the reader under it returned, and
`bufio.Reader` panics on a negative count (`errNegativeRead`); `io.ReadAll`'s `b[:len(b)+n]` would panic on a
bad `n` in every run of both packages. Survives.

**`errStrOk`, `ptrTyped`.** `ptrTyped` (Perennial `Proof/io/Reader.lean:48`) constrains only values whose dynamic
type is a pointer type, which in Go always hold a pointer: vacuous for struct-typed errors (HTTP/2's
`StreamError`, `tls.RecordHeaderError`), true of `*errors.errorString` (`io.EOF`, `io.ErrUnexpectedEOF`,
`http: read on closed response body`), `*net.OpError`, `*http.timeoutError` (`Client.Timeout`). Measured types
(`TestReadErrTypes`): `*errors.errorString`, `http2.StreamError`; none, nor any error in their `Unwrap` chains,
has a `Format` method (`errStrOk`). Survives (the error trees: `http-maxbytes.md`, `http-readall-prefix.md`).

## Proposed narrowing (exact text; not applied)

1. `respNoKeys` (`Boundary.lean:626`): the framing keys too, which closes F1 (no handler `Content-Length`, so
   `ErrContentLength` never fires and every `n = 0` failure leaves an asked state) and F3 (no `identity`, so
   every HTTP/1.1 body the server frames is chunked or has the server's own `Content-Length`, both ending only
   at `finishRequest` after a normal return). No proof sets either key (grep of `Proof/`, `Spec/`).

   ```lean
   def respNoKeys : List GoString :=
     [go!"Content-Encoding", go!"Trailer", go!"Keep-Alive", go!"Proxy-Connection", go!"Upgrade",
       go!"Pragma", go!"Content-Length", go!"Transfer-Encoding"]
   ```

   with the docstring adding: "and (http-respread-eof, 2026-12-05) the framing keys `Content-Length` and
   `Transfer-Encoding`: a declared `Content-Length` makes a later `Write` fail at `n = 0` after committing `200`
   (`ErrContentLength`), and `Transfer-Encoding: identity` makes the body close-delimited, so a panic after a
   partial flush ends it with `io.EOF` (`examples/axiomcx/respreadeof`)". (A more general alternative for F1:
   `respWrite_spec`'s pre also asks `□ (H.proto a).resp R γk (st.getD (W64 200)) w`, the state a failed `Write`
   leaves; it costs every handler proof a fact it may not have, e.g. `resp 200 []` before a first `Write`.)

2. `Error_spec` (`Boundary.lean:1566`): a status with a body, which closes F2.

   ```lean
         ⌜200 ≤ sint.Z code ∧ sint.Z code ≤ 999 ∧ sint.Z code ≠ 204 ∧ sint.Z code ≠ 304⌝ ∗
   ```

   (docstring: "Not 204 or 304: Go's `Error` writes the message with `fmt.Fprintln`, whose `Write` returns
   `0, ErrBodyNotAllowed` there, and the client reads an empty body (`examples/axiomcx/respreadeof`)"). The seven
   users pass literal codes; each discharges it by `decide`/`word`.

3. Optional, robustness only (unreachable today): the clause's method test `R.meth ≠ go!"HEAD" ∧ R.meth ≠
   go!"CONNECT"`, in case a spec ever builds another method (a 2xx `CONNECT` is an unframed tunnel).

4. The clause's docstring: replace "what the handler's writes had reported written then is the writer's last
   state, of which every `Write` asked `resp`" by the actual argument: a body of HTTP/1.1 (the only protocol of
   `Serve_spec`'s server) is chunked or has the server's own `Content-Length` (the handler sets neither framing
   key, `respNoKeys`), so `io.EOF` comes only after `finishRequest`, at the writer's final state, after a normal
   return; that state is one `resp` was asked of, because every failed `Write` returns `n = 0` with the writer's
   previous state (asked) or follows a connection failure that ends the body without `io.EOF`. And drop "a
   flushed `Content-Length` body is delivered whole" (no handler `Content-Length` any more).

With 1 and 2 applied, F1-F3 are excluded by `hdrsReady`/`Error_spec`, and every other attack above fails, so the
clause **survives** under them; re-run `TestEOFAsked` after any change to the server-side specs. readallresp's
`cl-complete-*` cases and `TestCanonFramingKeys` then test handlers the specs no longer admit (harmless).

No bug in Go or etcd: Go's behaviour is documented (`ErrContentLength`, `ErrBodyNotAllowed`, "the identity
transfer coding … the connection is closed"), and no etcd handler sets a framing key or calls `Error` with 204
or 304. The defect is this repository's (the strengthened spec), recorded here.
