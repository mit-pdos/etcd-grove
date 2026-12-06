# Review: `bytes.NewReader.wp_proof` and `http.readerHas`'s `*bytes.Reader` case (T5(b)), 2026-12-05

**Target.** The new trust-boundary axiom `bytes.NewReader.wp_proof` (`Proof/bytes/NewReader.lean`; triple
`Spec/bytes/NewReader.lean`), its predicate `bytes.readerAt l bs` (`Proof/bytes/Reader.lean`), and the third case of
`http.readerHas` (`Proof/net/http/Boundary.lean`), the fixed-body premise of `http.NewRequest_spec` (axiom
`NewRequest_ok`), whose post `reqOwn r ⟨meth, host, path, [], bs⟩` the client contracts (`roundTripperOk`,
`leasehttp.ClientDo.spec`) then send. Branch `t5b/2026-12-05` (uncommitted, on `347a81928c`), Perennial `e52e4905b`,
against go1.27.3 `bytes/reader.go` and `net/http` (`request.go`, `transport.go`, `transfer.go`). By the `axiom` skill,
Go side only.

**Claims.**
- `NewReader(b)`, from `b ↦*{dq} bs` (any `dq`), returns a location `l` with `readerAt l bs`: `l ↦ r` (whole, exclusive)
  for some `r : bytes.Reader`, `r.s ↦*{dq'} all` for some `dq'`, `0 ≤ r.i ≤ len all`, `bs = all[r.i:]`. The caller
  loses `dq` of `b`; nothing gives it back. Nothing is said of `r.s = b` or of `prevRune` (weaker than Go).
- `NewRequest(meth, u, *bytes.Reader l)` with `readerAt l bs` consumes it and returns a request whose body is `bs`;
  `RoundTrip` gives `reqOwn` back, never `readerAt` or the slice share.

**Evidence.** `examples/axiomcx/bytesnewreader/bytesnewreader_test.go` (`cd examples && PATH=/usr/local/go/bin:$PATH
go test -count=3 ./axiomcx/bytesnewreader/`, 2026-12-05: **PASS**; also with `-race -count=3`: PASS). Loopback
`httptest` servers, HTTP/1.1.

| test | measured |
|---|---|
| `TestLayout` | `reflect`: fields `s []byte`, `i int64`, `prevRune int`, in that order (Perennial: `s' : GoSlice` `SliceType byte`, `i' : w64` `go.int64`, `prevRune' : w64` `go.int`) |
| `TestFresh` | 3000 calls (same `b`, `nil`, `b[:0]`): every `*Reader` distinct, non-nil (`return &Reader{b, 0, -1}`) |
| `TestBodyExact` | sizes 1, 13, 64 KiB+1, 1 MiB, via `RoundTrip` and leasehttp's `Client.Do`: `ContentLength == len(b)`, `GetBody` set; server reads exactly `b`, `Content-Length` `len(b)`, no `Transfer-Encoding`; `b` unchanged |
| `TestEmpty` | `[]byte{}` and `nil`: `ContentLength 0`, `Body == NoBody`; server reads nothing, CL 0 |
| `TestPartlyRead` | reader advanced by 1, 3, 9, 10: `ContentLength = Len()`, server reads `b[i:]`, `GetBody` replays `b[i:]` (the `readerAt` claim at `i > 0`, though only `i = 0` is reachable from the Lean) |
| `TestRedirect` | default client, 307 and 308: second hop carries `b` with CL `len(b)` (GetBody's snapshot), the original reader drained; leasehttp's client (`ErrUseLastResponse`) returns the 307, body sent once |
| `TestRetry` | `Idempotency-Key` POST, server drops the second request on a kept-alive connection: transport retries through `rewindBody`/`GetBody`, the handler receives `b` again (3 runs, 1 dropped) |
| `TestReused` | the same `*Request` through `RoundTrip` twice: the second succeeds (200) and the server again reads exactly `b` (the drained body writes 0 of 9 bytes, `transfer.go:400`, nothing flushed → `nothingWrittenError`, `transport.go:2853`, retried with `GetBody`, `:868`) |
| `TestAliasWrite` | a write to `b` after `NewRequest` changes the bytes sent (`"zzzz"`): the reader aliases `b`, so the fraction discipline is load-bearing |

## Findings

**Q1, layout: matches.** go1.27.3 `bytes/reader.go:18-22` and Perennial's `Code/bytes.lean` (`structure Reader`,
`Reader.fieldsUnsealed`) agree in names, order and types; `readerAt` reads `i` with `sint` (Go's `int64`), and its
`0 ≤ i ≤ len` is what `NewReader` makes (`i = 0`). `Len()`'s `i ≥ len → 0` case is outside `readerAt`.

**Q2, the fraction and aliasing: no writer can exist.** `NewReader` neither copies nor writes `b`; every `Reader`
method only reads `s`. The share `dq` goes into `readerAt` (an existential `dq'` over an existential `r.s`), which
`NewRequest_spec` consumes; no spec returns it (`NewRequest`'s post is `reqOwn ∗ reqStream` (`True` for a fixed body);
`roundTripperOk`'s and `ClientDo`'s posts give `reqOwn`/`doResp` only; there is no spec of `GetBody`, of the
`Reader`'s methods, or of `req.Body`). So after `NewRequest` the caller holds at most `1 - dq` of `b`, read-only, for
ever, and every later read by net/http (the HTTP/1 `writeLoop` copying after `RoundTrip` returned on an early
response; HTTP/2's body writer; `GetBody`'s snapshot on a retry, `TestRetry`, `TestReused`) races only reads. A program
cannot rebuild `readerAt` around other bytes either: it would need a store to `l`'s unexported fields, which no Go code
outside `bytes` can make, and `r.s ↦*` of the new contents. A typed-nil `*bytes.Reader` (where `v.Len()` panics) is
excluded: `l ↦ r` does not hold at `nil`. No program.

**Q3, bytes on the wire: as claimed.** Go sends `s[i:]` with `Content-Length` `Len()` (`request.go:942-948`), never
chunked, and an empty one as `NoBody` (`:971-974`); every resend (307/308 redirect, transport retry, a reused request)
reads the snapshot `GetBody` took at `NewRequest`, i.e. the same `s[i:]`, unchanged because no writer exists (Q2).
leasehttp's client never follows a redirect. No program.

**Remark (not a defect).** `readerAt` is weaker than Go (no `r.s = b`, no `prevRune = -1`); harmless while
`NewRequest` is its only consumer. HTTP/2 (an `https` peer URL) reads the body with `Read` and the same known length;
not measured here (the stream review measured h2c for streamed bodies).

## Verdict: **survives** (no counterexample)

Every attack tried (layout, a writer through a kept share, late reads after `RoundTrip`/`Do`, redirect, retry, reused
request, `i > 0`, empty and `nil` slices, typed nil) is blocked by Go's behaviour or by the consumed share. Not tried:
the Lean side (no Goose project), HTTP/2 over TLS. No bug in the Go code.
