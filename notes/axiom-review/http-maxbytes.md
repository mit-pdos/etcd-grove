# `http.bodyReaderIo_spec` and `http.MaxBytesReader_spec` (#85 draft): axiom review (2026-12-04)

Reviewed with the `axiom` skill, as if both were axioms. Statements:
`Proof/go_etcd_io/etcd/server/v3/lease/leasehttp/HttpDraft.lean` (worktree `leasehttp-handler`,
uncommitted draft on top of `784936bd47`), in the vocabulary of `Proof/net/http/Boundary.lean`
(`bodyReader`, `bodyRead_spec`, `respHdrs`, `hdrSet`, `canonKey`, `respWriter`, `hdrsReady`) and of
Perennial's `io.readerOk` (`Perennial/Proof/io/Reader.lean`), `io.ReadAll.spec`
(`Perennial/Spec/io/ReadAll.lean`) and `errors.isErrorTree`/`asTypeNode`
(`Perennial/Proof/errors/Base.lean`). Go: go1.27.3, `/usr/local/go/src/net/http`. Client:
etcd's `leasehttp.leaseHandler.ServeHTTP` (`.lake/go-src/etcd/server/lease/leasehttp/http.go:49-170`),
`io.ReadAll(http.MaxBytesReader(w, r.Body, maxLeaseHTTPRequestSize))`, then
`errors.AsType[*http.MaxBytesError](err)`, then `http.Error`.

## Verdict

- **`MaxBytesReader_spec`: refuted.** The limited reader does not keep `io.readerOk`: past its
  limit it returns `n = l.n` while the byte `p[l.n]` holds the wrapped reader's extra byte, and
  `io.readerOk`'s post says the bytes of `p` past `n` are unchanged (`p ↦* (ys ++ xs.drop ys.length)`).
  Go's program panics (`examples/axiomcx/maxbytes/`); the triple of its handler follows from the
  draft (proof outlined below, not built: this review edits no `.lean` file). Everything else in
  the statement survives the attacks below. The leaseHandler itself is not affected in Go
  (`io.ReadAll` never looks at the scratch byte), so the fix is to the statement, not to etcd.
- **`bodyReaderIo_spec`: survives**, with docstring corrections: the list of errors misses HTTP/2's
  and TLS's, and "which have no `As` method" is false of HTTP/2's `StreamError` (the formal
  `mbErrTree` still holds of it). Consistent with `bodyRead_spec`.

## The counterexample

### The false claim

`MaxBytesReader_spec`'s post gives `io.readerOk lr (fun _ _ => True) S' …`, whose per-call post is
`∃ ys, ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length⌝ ∗ p ↦* (ys ++ xs.drop ys.length) ∗ S' (r ++ ys) ∗ …`,
together with `S' r ⊢ ⌜r.length ≤ sint.nat n⌝`.

go1.27.3 `net/http/request.go`:

- `:1246` `if int64(len(p))-1 > l.n { p = p[:l.n+1] }`, then `n, err = l.r.Read(p)`: the wrapped
  reader may fill `l.n+1` bytes of the caller's slice;
- `:1256` past the limit (`int64(n) > l.n`), `n = int(l.n)`, `:1270` `requestTooLarge()`, `:1272`
  `l.err = &MaxBytesError{l.i}`: it returns `l.n`, and `p[l.n]` keeps the wrapped reader's byte.

Go's own `io.Reader` contract allows this (`io/io.go:59`: "Even if Read returns n < len(p), it may
use all of p as scratch space during the call"); Perennial's `io.readerOk` is stronger than Go's
contract, and `maxBytesReader` is a standard-library reader that does not meet it.

### The program

`examples/axiomcx/maxbytes/maxbytes.go`: `Main` serves one request on a loopback listener and POSTs
`"abcdef"`; the handler `handle` does `lr := http.MaxBytesReader(w, r.Body, 3)`, fills `p` (10 bytes)
with `0xAA`, `n, _ := lr.Read(p)`, and if `p[3] != 0xAA` forks a goroutine that panics (a handler's
own panic is recovered by `Serve`, which `handlerDone` allows; a forked goroutine's is not, and
`wp_fork` excludes it).

```
$ cd examples && GOTOOLCHAIN=go1.27.3 go test -v -count=1 ./axiomcx/maxbytes/
=== RUN   TestScratchPastN
    maxbytes_test.go:22: limit 0: n=0 err=http: request body too large (MaxBytesError: true) p="a\xaa\xaa\xaa\xaa\xaa\xaa\xaa\xaa\xaa"
    maxbytes_test.go:22: limit 3: n=3 err=http: request body too large (MaxBytesError: true) p="abcd\xaa\xaa\xaa\xaa\xaa\xaa"
--- PASS: TestScratchPastN (0.00s)
=== RUN   TestBoundaryCases
    maxbytes_test.go:41: negative limit: n=0 err=http: request body too large p="a"
    maxbytes_test.go:46: after the limit: n=0 err=http: request body too large same=true
    maxbytes_test.go:52: within: "ab" <nil>
--- PASS: TestBoundaryCases (0.00s)
=== RUN   TestInHandler
    maxbytes_test.go:65: handler: n=3 err=http: request body too large p="abcd\xaa\xaa\xaa\xaa\xaa\xaa" Connection="close"
--- PASS: TestInHandler (0.50s)
=== RUN   TestHTTP2NoHeaderEffect
    maxbytes_test.go:88: h2 handler: proto=HTTP/2.0 writer=http.http2ResponseWriter err=http: request body too large MaxBytesError=true Connection=""
--- PASS: TestHTTP2NoHeaderEffect (0.01s)
=== RUN   TestMainPanics
    maxbytes_test.go:115: child exit: exit status 2; output starts: ["panic: claim: maxBytesReader left p[3] unchanged" ""]
--- PASS: TestMainPanics (0.01s)
PASS
ok  	github.com/mit-pdos/etcd-grove/examples/axiomcx/maxbytes	0.542s
```

(`TestScratchPastN` with limit 0 shows the extreme case: `n = 0` returned, `p[0]` overwritten.
`TestMainPanics` runs `Main` in a child process: the unrecovered goroutine panic, exit status 2.)

### The proof (outlined, not built)

The triple is of `handle` (the skill's "or the same of the panicking function"), from the
handler's resources as `handlerOk` lends them: `{{ isPkgInit … ∗ reqAt r R rd ∗ bodyReader rd R [] ∗
respHdrs (ok wi) [] ∗ respWriter … none [] }} handle (ok wi) r {{ True }}` (with the protocol of the
program's own address not streaming `R` and admitting status 200), from `bodyReaderIo_spec` and
`MaxBytesReader_spec`:

1. `bodyReaderIo_spec` gives `io.readerOk ri True (bodyReader rd R) (fun _ e => mbErrTree e)`; the
   `□ (∀ r e, E r e -∗ mbErrTree e)` premise is the identity.
2. `MaxBytesReader_spec` with `S := bodyReader rd R`, `n := 3`, `hs := []`: `lr`, `S'`, `S' []`.
3. `wp_reader_Read` on `lr` with `xs := replicate 10 0xAA`: `ys`, `p ↦* (ys ++ xs.drop ys.length)`,
   `S' ys`; the bound gives `ys.length ≤ 3`, so `n ≤ 3` and `p[3] = xs[3] = 0xAA`: the `if` is not
   taken, no fork. Then `WriteHeader(200)` needs `respHdrs` back: the elimination wand on `S' ys`
   gives `respHdrs (ok wi) hs'` with `hs' = [] ∨ hs' = [("Connection","close")]`, which the
   program's protocol admits.

Nothing in it needs more than the draft, the HTTP boundary's `WriteHeader` axiom and Perennial's
proved specs; the `#print axioms` would show the two draft statements (as hypotheses), the
`respWriteHeader_spec` axiom and the generic ones. Building it (a Goose project for the package and
`Proof/github_com/mit_pdos/etcd_grove/examples/axiomcx/maxbytes/Main.lean`) is left for the branch
`axiom/http-maxbytes` if the user wants the formal artifact; the Go side is decisive on its own,
since the post's frame is a plain memory claim the handler checks.

### What rests on it

Nothing yet: both statements are drafts the lease handler's proof takes as hypotheses
(`HttpDraft.lean`'s header). No exported result reaches them.

### Proposed true restatement (not applied)

1. **The general fix (Perennial)**: `io.readerOk`'s post follows Go's contract, the bytes of `p`
   past `n` arbitrary: `∃ ys zs, ⌜sint.Z n = ys.length ∧ ys.length + zs.length = xs.length⌝ ∗
   p ↦* (ys ++ zs) ∗ …`. `io.ReadAll` (reads into `b[len(b):cap(b)]`, keeps `b[:len(b)+n]`) is
   unaffected; `ReadAtLeast`/`ReadFull`'s posts weaken the same way (they never promise the tail of
   `buf` either in Go). A Perennial change of its own (matches `io/io.go:59`, not shaped by this
   proof), recorded in `notes/perennial-changes.md` when proposed.
2. **Until then, locally**: `MaxBytesReader_spec`'s post gives `lr` that weaker contract under a
   local name (`readerScratchOk`, the same definition with the arbitrary tail), and the lease
   handler uses a local theorem `ReadAll_scratch` proved over Perennial's translated `io.ReadAll`
   (no axiom), or the one-call statement of `io.ReadAll(http.MaxBytesReader(w, rd, n))` if a proof
   of the local ReadAll is not wanted (that adds `io.ReadAll` to the trust base: not recommended).
   The rest of the post (bound, elimination wand, errors, header map) stays as drafted.

## Every attack, with its verdict

### `MaxBytesReader_spec`

| # | attack | verdict |
|---|---|---|
| M1 | bytes of `p` past the returned `n` (the `p[:l.n+1]` truncation, past the limit) | **refuted** (above) |
| M2 | adversarial wrapped readers: `n > len(p)`, negative `n`, a panicking `Read` | **holds**: excluded by the pre's `io.readerOk ri` (`sint.Z n = ys.length ≤ xs.length`; the triple excludes a panic). With `0 ≤ n ≤ l.n+1`, `n = int(l.n)` and `p[:l.n+1]` never go out of range. |
| M3 | negative limit | **holds**: `:1210` clamps to 0; `sint.nat n = 0` for a negative `n`, so the bound `r.length ≤ 0` matches (`TestBoundaryCases`). |
| M4 | huge limit (`MaxInt64`) | **holds**: `int64(len(p))-1 > l.n` is false, `l.n+1` never computed. The bound `sint.nat n` is then above `io.ReadAll.spec`'s `2^60`, a client's problem (it cannot use ReadAll), not a false claim. |
| M5 | `len(p) == 0` | **holds**: `:1238` returns `0, nil` without calling the wrapped reader; `ys = []`, `errAt` of `nil`. |
| M6 | the sticky error, reads after the limit | **holds**: `:1235` returns `0, l.err` without calling the wrapped reader; `l.err` is the wrapped reader's (with its `mbErrTree`, persistent, and `ptrTyped`, both recordable in `S'`) or the `*MaxBytesError`. Shown sticky by `TestBoundaryCases`. |
| M7 | the bound `S' r ⊢ r.length ≤ sint.nat n` | **holds**: `l.n` starts at `max n 0` and decreases by each delivered `n`; past the limit it delivers exactly the rest. |
| M8 | the elimination wand `S' r -∗ ∃ r', r <+: r' ∗ S r' ∗ …` | **holds**: within the limit the wrapped reader delivered exactly `r`; past it, `r` plus one byte (`p` truncated to `l.n+1`; at most one byte is dropped, once, and no later call reaches the wrapped reader), so `r <+: r'`. The wand is persistent but consumes `S' r`, which is exclusive (it holds `S` and `respHdrs`), so it is used once. |
| M9 | errors: `mbErrTree` of every error `lr` returns, `io.ptrTyped` | **holds**: the wrapped reader's errors through the pre's `□ (E r e -∗ mbErrTree e)` and its own `ptrTyped`; `&MaxBytesError{l.i}` is a pointer (`ptrTyped`, `AsTypeTyped Loc`: its value is a `Loc`), with only `Error()` (`isLeafError`: `isErrorTree_leaf`). |
| M10 | the header effect: exactly `hs` or `hdrSet hs "Connection" "close"` | **holds**: `(*response).requestTooLarge` (`server.go:566`) does `w.Header().Set("Connection", "close")` only `if !w.wroteHeader`; `Header()` (`:1144`) returns `w.handlerHeader` itself (it clones only when `wroteHeader`), so no new map; `Set` canonicalizes (`canonKey "Connection" = "Connection"`) and replaces the key's values, which `hdrSet` (filter, then append) models as `HeaderSet_spec` does. `TestInHandler`: `Connection = "close"` after the read. |
| M11 | a writer other than HTTP/1's `*response` | **holds**: the only writers with `respHdrs` are the ones `handlerOk` lends, the server's. HTTP/2 (reachable: etcd's peer TLS config sets `NextProtos = ["h2"]`, `client/pkg/transport/listener.go:556`) hands the handler `http.http2ResponseWriter` (`net/http/http2.go:156`), which has no `requestTooLarge` (`grep` of `net/http` and `internal/http2`): `hs' = hs`, allowed. `TestHTTP2NoHeaderEffect`. |
| M12 | `requestTooLarge`'s other effects (`closeAfterReply`, `requestBodyLimitHit`) vs the spec's silence on `respWriter` | **holds**: they decide what happens to the connection after the response (`server.go:2167`, `closeWriteAndWait`; `:1456`, no draining of the unread body; `:1567`, the wire's `Connection: close`), not the status or the bytes of the response. With HTTP/1.1 the framing stays chunked or `Content-Length` (`:1528-1546`, `closeAfterReply` does not change it). A client may see an error (a reset while it still sends its body), which `RoundTrip`/`respRead_spec` allow. |
| M13 | a data race through the header write (`concurrent map writes`) | **holds**: `requestTooLarge` runs inside `lr.Read`, whose state `S'` owns `respHdrs`; until the wand gives it back, no `Header()`, `WriteHeader`/`Write` of an uncommitted writer (which need `hdrsReady none`, i.e. `respHdrs`) or `http.Error` can run. A committed writer (`hdrsReady (some _)`) has no `respHdrs`, so the draft cannot be called then. |
| M14 | the client's view of the `Connection: close` it sets | **pre-existing, not new**: `respHdrsOk` admits `Connection: close`, which Go's client strips (`notes/axiom-review/http-connclose.md`, open). The draft makes that header reachable without a `Set` of the handler; the connclose fix (point 2 there: `hdrsReady` admits the server's own `Connection: close` over headers that meet the protocol) is what the lease handler's `http.Error` needs. |
| M15 | concurrent `Read`s of the body (`connReader`'s "invalid concurrent Body.Read call", `server.go:835`) | **holds**: the limited reader's state owns the wrapped reader's exclusive state; one call at a time. |

### `bodyReaderIo_spec`

| # | attack | verdict |
|---|---|---|
| B1 | `io.readerOk`'s frame (bytes of `p` past `n`) for the server's body readers | **holds**: HTTP/1 `(*body).readLocked` (`transfer.go:860`) over `io.LimitedReader` or the chunked reader over `bufio.Reader` over `connReader` (`server.go:823`) over the `net.Conn`/`tls.Conn`: each copies exactly the bytes it returns (the chunked reader advances `rbuf` contiguously; `connReader` and `LimitedReader` only truncate); `expectContinueReader` passes through; `NoBody` writes nothing; HTTP/2's `requestBody.Read` (`internal/http2/server.go:2465`) copies from its pipe's buffer. |
| B2 | `n`'s range | **holds**, as `bodyRead_spec` already claims (`0 ≤ n ≤ len(p)`). |
| B3 | `mbErrTree` of every error | **holds**. HTTP/1: `io.EOF`, `io.ErrUnexpectedEOF`, `ErrBodyReadAfterClose`, `errTrailerEOF`, the chunked reader's `errors.New`s and `ErrLineTooLong` (`*errors.errorString`, leaves); `textproto.ProtocolError` (a string, a leaf) from a trailer; the connection's: `*net.OpError` (`Unwrap` returns `Err`) over `*os.SyscallError` (`Unwrap`) over `syscall.Errno` (`Is`, no `As`/`Unwrap`), `os.ErrDeadlineExceeded` (`*poll.DeadlineExceededError`, a leaf; `ReadTimeout` is 5 min in etcd's peer server), `net.ErrClosed` (`poll.errNetClosing`, a struct value, a leaf); TLS: `alert`, `RecordHeaderError` (values, leaves), `*tls.permanentError` (`Unwrap`). HTTP/2: `errClientDisconnected`, `errClosedBody`, `fmt.Errorf` strings (leaves), `fmt.Errorf("%w", os.ErrDeadlineExceeded)` (`*fmt.wrapError`, `Unwrap`), and `StreamError` (`closeStream` on `RST_STREAM`, `internal/http2/server.go:1567`), a struct value **with an `As(any) bool` method** (`errors.go:95`): called by `AsType[*MaxBytesError]` with a `**MaxBytesError`, its `reflect.ValueOf(target).Elem()` is a pointer, not a struct, so it returns `false` without writing: `asTypeNode`'s `As` triple holds. Every `Unwrap` returns its field (no panic); no `Unwrap() []error` on these paths; no cycle. No error type of the standard library outside `internal/http2` has an `As` method (`grep '^func (.*) As('`). |
| B4 | `io.ptrTyped` | **holds**: Go's typing (every pointer-typed error holds a pointer); the value types above (`StreamError`, `Errno`, `alert`, ...) are not constrained by it. |
| B5 | `AsTypeTyped Loc (*MaxBytesError)` of each node | **holds**: no server body error has type `*MaxBytesError` (the server sets no body limit of its own: no `MaxBytesError` in `server.go`, `transfer.go` or `internal/http2`), and one that had would hold a `Loc`. |
| B6 | consistency with `bodyRead_spec` | **holds**: two specs of the same call over the same opaque state `bodyReader rd R`, with independent posts (`bodyRead_spec`: the prefix of `R.body`, `EOF` only at the end, given `ioEOF e`; `readerOk`: the frame, `n ≤ len(p)`, the error evidence). Each is true of Go, so their conjunction is; neither has a pure conclusion about the state that the other contradicts, and `bodyReader` is produced only by `handlerOk`. No `False` found. |
| B7 | the docstring | **wrong in two places** (not the formal text): "which have no `As` method" is false of HTTP/2's `StreamError`; the list of errors misses HTTP/2's, TLS's, `textproto.ProtocolError` and `*fmt.wrapError`. Fix the docstring. |

## Not tried

- The Lean proof of the counterexample (outlined above; the review's brief excluded `.lean` edits).
- `bodyRead_spec`'s own claims (reviewed before; not re-attacked beyond what `readerOk` repeats).
- HTTP/2 cleartext (`h2c`) and `Hijack`: etcd's peer server uses neither.

## Revision 2 (2026-12-04): the pre and post over `io.readerOkOut io.scratchOut`

The revised `MaxBytesReader_spec` (`HttpDraft.lean`, uncommitted) takes the wrapped reader and gives
`lr` under Perennial's `io.readerOkOut io.scratchOut` (pin `8ca9f0245`, `Perennial/Proof/io/Reader.lean:113,142`:
`ys <+: c ∧ c.length = xs.length`, no condition on the calls). The rest of the statement is unchanged,
and the `bodyReaderIo_spec` docstring now lists the HTTP/2, TLS, `ProtocolError` and `*fmt.wrapError`
errors and `StreamError`'s `As`.

**Verdict: the statement is sound** (no counterexample; the M1 refutation is closed). One usability
gap remains, see (3).

1. **The post holds of Go, `p[:l.n+1]` included.** Let `k = l.n+1`. If `len(p) > k`, the wrapped
   reader gets `p[:k]` (owning `xs.take k`) and leaves `c₀` with `ys₀ <+: c₀`, `|c₀| = k`. `maxBytesReader`
   itself writes nothing to `p`, so `p` holds `c = c₀ ++ xs.drop k`. That gives `|c| = |xs|`, and the
   delivered `ys` is `ys₀` (within the limit) or `ys₀.take l.n` (past it): a prefix of `ys₀`, so of
   `c₀`, so of `c`. If `len(p) ≤ k` the call is direct and the inner `scratchOut` is the outer one.
   `len(p) == 0` and the sticky error leave `c = xs`, `ys = []` (`scratchOut`'s `refl`). The bound,
   the wand (`r <+: r'`), the errors and the header effect are as in rows M2-M15, which never used
   `keepOut`.
2. **The weaker pre is enough.** The proof of the post needs only the wrapped reader's `ys₀ <+: c₀`
   and `|c₀| = k`, above. Every reader that keeps `io.readerOk` meets the pre
   (`readerOkOut_of_readerOk`, then `readerOkOut_mono` with `keepOut_scratchOut`), the server's body
   (`bodyReaderIo_spec`) included. Go's `io.Reader` contract promises exactly this, so a pre over it
   is the right one.
3. **What else the change breaks: the client's `io.ReadAll`.** At this pin `io.ReadAll.spec`
   (`Perennial/Spec/io/ReadAll.lean`) takes `io.readerOk ri (fun _ _ => True) S E`, and no spec of
   `ReadAll` over `readerOkOut` exists (only `multiReader.Read` uses it). Nothing turns
   `readerOkOut scratchOut` back into `readerOk`: `readerOk_of_readerOkOut` needs `keepOut`. So the
   lease handler cannot apply Perennial's `ReadAll` to `lr` as drafted. This is a completeness gap,
   not a soundness one. Its fix is the general Perennial change already proposed above:
   `io.ReadAll.spec` over `io.readerOkOut io.scratchOut`. It is true of Go: `ReadAll` reads into
   `b[len(b):cap(b)]` and keeps `b[:len(b)+n]`, so the scratch tail stays in capacity it never returns.
   Until then, a local `ReadAll` theorem proved over Perennial's translated `io.ReadAll`, with no axiom,
   would do. No other user of `MaxBytesReader_spec` exists.

## Revision 3 (2026-12-04): `ReqBodyClose_spec`

The statement (end of `HttpDraft.lean`, uncommitted) is
`{{ bodyReader rd R r }} ri.Close() {{ err; errStrOk err }}`. It covers the server's request body at
any point of the body, and is used for the lease handler's `defer r.Body.Close()`.

**Verdict: survives.** No counterexample. One docstring nuance, below.

Every server request body's dynamic type, at go1.27.3:

| type | `Close` | verdict |
|---|---|---|
| `NoBody` (`http.go:195`, a request with no body) | returns `nil` | holds |
| HTTP/1 `*body` (`transfer.go:1003`; the server sets `doEarlyClose`, `server.go:1098`) | `closed`: `nil`. `sawEOF`: nothing read. `hdr == nil && closing`: nothing read. Otherwise (`doEarlyClose`): with more than `maxPostHandlerReadBytes` (256 KiB) left of a declared `Content-Length`, it marks `earlyClose` and reads nothing. Else it reads up to 256 KiB + 1 through `readLocked` (`io.CopyN` to `io.Discard`; trailers included) and maps an `EOF` within the bound to `nil`. It returns `nil` or the read path's error (`ErrUnexpectedEOF`, the chunked reader's and trailer's `errors.New`s, `ErrLineTooLong`, `textproto.ProtocolError`, the connection's `*net.OpError` and its tree, TLS's). `io.EOF` is never returned: `CopyN` gives `EOF` only when it read under its bound, which maps to `nil`. `ErrBodyReadAfterClose` is never returned either: the drain calls `readLocked`, not `Read`. | holds |
| HTTP/1 `*expectContinueReader` (`server.go:1011`, `Expect: 100-continue`) | if the `100 Continue` was not yet sent, `disableWriteContinue(true)` (`:582`) sets `closeAfterReply` and the reader's `closed` flag, so it returns `nil` without draining; else it closes the `*body` as above | holds |
| HTTP/2 `*requestBody` (`internal/http2/server.go:2453`) | in `closeOnce`: `BreakWithError(errClosedBody)` on the pipe, then credits the unread bytes to flow control (`noteBodyReadFromHandler`, a send that also selects on `doneServing`). Always returns `nil` | holds |

- **Blocking.** HTTP/1's drain may wait for the client's bytes, at most 256 KiB, bounded by the
  server's `ReadTimeout` (etcd's peer server: 5 min). HTTP/2's send gives up when the connection
  stops serving. A WP is partial correctness, so blocking is not a counterexample.
- **Panics.** None found. A `nil` `*body` returns `nil`. `b.mu` is not held: the body's state is
  exclusive, so no `Read` runs concurrently. The drain goes through `readLocked`, not through
  `connReader`'s "invalid concurrent Body.Read" path: the background read starts only from
  `onHitEOF`, after the body's end, and `sawEOF` then skips the drain. HTTP/2's `checkNotOn` is a
  debug assertion that holds on the handler's goroutine.
- **The response writer's state.** `Close` never writes the headers, the status or the bytes. It may
  set `earlyClose`, which makes `cw.writeHeader` set `closeAfterReply` (`server.go:1475`), or set
  `closeAfterReply` directly (`disableWriteContinue`). Both decide only whether the connection is
  reused, as in M12, with the client stripping the wire's `Connection: close`. When the response
  was already committed (the lease handler's `http.Error` before the deferred `Close`), the server
  may already have closed the body in `cw.writeHeader` (`:1456-1481`); `Close` then returns `nil`.
  `respWriter` and `handlerDone` track nothing it changes.
- **`errStrOk`'s clauses.** Every error listed is `nil` or has `Error() string`. None has a `Format`
  method: no `Format` is declared in `net`, `os`, `syscall`, `crypto/tls`, `internal/poll`,
  `errors`, `fmt` or `io` (`grep`). `errTreeOk` holds:
  - every `Unwrap` returns its field (`*net.OpError`, `*os.SyscallError`, `*fmt.wrapError`,
    `*tls.permanentError`);
  - `syscall.Errno`'s `Is` compares with `oserror` sentinels and returns, which `errorIsTree`'s
    existential `M` admits;
  - an `==` against a pointer target of another dynamic type is `false` with no panic, even for an
    uncomparable struct error (`tls.RecordHeaderError`);
  - `TreeTyped` is Go's typing.
- **Consistency.** `Close` consumes `bodyReader rd R r` and gives nothing back. So after it, neither
  `bodyRead_spec` nor `bodyReaderIo_spec`'s (persistent) `Read` triple can be used: both need the
  state. No conflicting pure fact. Behind `MaxBytesReader`, the handler first takes `bodyReader`
  back through the elimination wand, then closes it.
- **Docstring nuance.** "It may read and discard the rest of the body" is true only up to 256 KiB:
  beyond that, HTTP/1 gives up and marks the connection to close.
- **Not covered (completeness only).** A streamed body (`bodyStream`): the lease handler's protocol
  does not stream.

Evidence: `examples/axiomcx/maxbytes/close_test.go`, go1.27.3:

```
=== RUN   TestCloseAfterError
    close_test.go:43: size 4 chunked false: status 200 body "ok", Close() = <nil>
    close_test.go:43: size 4 chunked true: status 200 body "ok", Close() = <nil>
    close_test.go:43: size 8 chunked false: status 200 body "ok", Close() = <nil>
    close_test.go:43: size 8 chunked true: status 200 body "ok", Close() = <nil>
    close_test.go:43: size 9 chunked false: status 413 body "too large\n", Close() = <nil>
    close_test.go:43: size 9 chunked true: status 413 body "too large\n", Close() = <nil>
    close_test.go:43: size 1048576 chunked false: status 413 body "too large\n", Close() = <nil>
    close_test.go:43: size 1048576 chunked true: status 413 body "too large\n", Close() = <nil>
--- PASS: TestCloseAfterError (0.59s)
=== RUN   TestCloseTruncated
    close_test.go:68: truncated: Close() = unexpected EOF (*errors.errorString)
--- PASS: TestCloseTruncated (0.05s)
```

## Where the statements went (2026-12-04, #85 R4)

Written into `Proof/net/http/Boundary.lean`/`Axioms.lean` on `i85-r4-lease/2026-12-04` (off
`i85-mux`), each marked "(#85 R4, approved by Upamanyu, #85 7400889674)": `MaxBytesReader_spec`
(`MaxBytesReader_ok`) as revision 2 reviewed it; `ReqBodyClose_spec` (`ReqBodyClose_ok`) as revision 3
did, its docstring with the 256 KiB bound; and the draft `bodyReaderIo_spec` folded into
`bodyRead_spec`'s post (the lead's suggestion: `n ≤ len(p)`, `io.errAt mbErrTree`, `io.ptrTyped`), from
which `bodyReader_readerOk` derives `io.readerOk` as a theorem. The `MaxBytesError.Error` spec was not
needed (the lease handler answers with literal strings).
