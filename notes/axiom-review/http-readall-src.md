# `http.ReadAll_ok` giving back the reader's state (#85 hashkv3, 2026-12-04, h21-C)

A fresh review of the approved change (coordinator-E, #85 7426055636; ledger,
`notes/specs-only/ledger.md`, "`http.ReadAll_spec` gives back the reader's state"), by the `axiom`
skill, before the Lean edit lands. Go: go1.27.3 (`etc/goose.py`'s `GO_TOOLCHAIN`), Perennial at the
pin `e52e4905b`. The Go check is `examples/premisefix/readallclose/` (PASS at go1.27.3, and at go1.27.1
with `-race -count=5`).

## The change

`http.ReadAll_spec` (`Proof/net/http/Boundary.lean`; the axiom `http.ReadAll_ok`,
`Proof/net/http/Axioms.lean`), from `prefixReaderOk rd Src B e ∗ Src [] ∗ ioEOF e`. Its post:

- before: `⌜err ≠ nil⌝ ∨ ⌜err = nil⌝ ∗ sl ↦* B`;
- after: `(⌜err ≠ nil⌝ ∗ ∃ ys, Src ys) ∨ (⌜err = nil⌝ ∗ sl ↦* B ∗ Src B)`.

The new claims, in plain words: (1) after a failed `io.ReadAll`, the reader is in some state `Src ys`
its own `Read` triple can reach; (2) after a successful one, it is in the state `Src B`, at the end of
the bytes. The client in view: `hashKVHandler.ServeHTTP` (etcd `server/etcdserver/corrupt.go`),
`defer r.Body.Close()` then `io.ReadAll(r.Body)`, which needs `bodyReader rd R r` back (at any `r`)
for `ReqBodyClose_spec`.

## Verdict

- **The change survives.** The new post is an instance of Perennial's proved spec of the translated
  `io.ReadAll` (below), modulo two model-level hypotheses that the axiom already dropped before the
  change; it hands back exactly one copy of the state the last `Read` returned.
- **But it makes a pre-existing falsity of `http.bodyRead_spec` composable through `io.ReadAll`**:
  a request body's `Read` after an `io.ErrUnexpectedEOF` returns `(0, io.EOF)` at a state short of
  the body (`TestReadAfterUnexpectedEOF`), where `bodyRead_spec` promises `EOF` only at the end
  (`err = e → r ++ ys = R.body`), from any state `bodyReader rd R r`, the one after an error
  included. It was reachable before the change without `io.ReadAll` (a handler calling `r.Body.Read`
  until an error, then once more), and through Perennial's `io.ReadAll.spec` with
  `bodyReader_readerOk` (which also gives the state back). No etcd handler reads its body after an
  error, so no exported result rests on it; it is a false trust-boundary statement all the same.
  The Lean counterexample is not built (Go only). Proposed fix below; not applied.

## Why the new post holds

go1.27.3 `io/io.go:709-750`:

```go
b := make([]byte, 0, 512)
...
for {
	n, err := r.Read(b[len(b):cap(b)])
	b = b[:len(b)+n]
	if err != nil {
		if err == EOF {
			err = nil
		}
		if len(chunks) == 0 {
			return b, err
		}
		// copy chunks and b into a right-sized final slice; return final, err
	}
	if cap(b)-len(b) < cap(b)/16 { /* move b to chunks, allocate the next b */ }
}
```

`ReadAll` touches the reader only through `Read`, never twice concurrently, and returns right after
the first `Read` that returns an error. So the reader's state at return is the one its last `Read`
left, and the bytes in the result are the concatenation of what every `Read` delivered, including
the `n` bytes of a `Read` returning `n > 0` with an error (`b = b[:len(b)+n]` precedes the error
check; `TestReadAllKeepsBytesWithError`). It returns `nil` only when that error `== EOF`.

Mechanically: Perennial's `io.ReadAll.spec` (`Perennial/Spec/io/ReadAll.lean`, proved by
`io.ReadAll.wp_proof`, `Perennial/Proof/io/ReadAll.lean`, no `sorry`, over the Goose translation
`Perennial/Code/io.lean`'s `ReadAll.impl`) gives, from `io.readerOk ri _ S E ∗ S r0`,
`∃ ys, sl ↦* ys ∗ S (r0 ++ ys) ∗ (⌜err = nil⌝ ∗ □ E (r0 ++ ys) eof ∨ ⌜err ≠ nil ∧ err ≠ eof⌝ ∗ …)`.
Take `S := Src`, `r0 := []` and `E r err := ⌜err = e → r = B⌝`: `prefixReaderOk`'s `Read` triple
is `io.readerOk`'s for this `S`, `E`, but for three things:

- `ys.length ≤ xs.length`: implied, `p ↦* (ys ++ xs.drop ys.length)` has `p`'s length
  (`ownSlice_len`, `Perennial/Golang/Theory/Slice.lean:157`);
- `⌜io.ptrTyped err⌝` (an error whose dynamic type is a pointer type has a pointer value): true of
  every Go value, a fact the untyped model lacks, which the `err == EOF` comparison needs to step;
- Perennial's bound `∀ r, S r ⊢ ⌜r.length < 2^60⌝`: `ReadAll`'s `int` sizes overflow only past
  `2^63` bytes held in memory, not reachable on a real machine (48-bit address space).

Both missing hypotheses were already missing before the change (the old post claimed the same
`Read` loop terminates without a stuck comparison or an overflow), and so were `isPkgInit pkg_id.io`
(any real run has `io` initialized) and `globalAddr io.EOF ↦□ eof` (`ioEOF e`). Then the success case:
`E ys eof` with `eof = e` (two persistent points-to of `io.EOF`'s address agree) gives `ys = B`, so
`sl ↦* B ∗ Src B`; the error case gives `Src ys`. That is the new post.

## Attacks tried

| attack | outcome |
|---|---|
| `Src` after a **failed** `ReadAll` not a reachable state | no: it is the post of the last `Read`'s triple; `ReadAll` does nothing to the reader after that `Read` (above) |
| a `Read` returning **`n > 0` with an error**: bytes lost, or the state ahead of the result | no: `b = b[:len(b)+n]` before the check (`io.go:723`), Perennial's model the same; `TestReadAllKeepsBytesWithError` (`"abc", errX`) |
| **`nil` with `Src` short of `B`** | no: `nil` only on `err == EOF` (pointer identity with `io.EOF`'s value; a wrapped EOF is returned as an error), and `prefixReaderOk` gives `err = e → r ++ ys = B`. On the wire: a body cut before its `Content-Length` ends in `io.ErrUnexpectedEOF`, not `EOF` (`TestTruncatedRaw`, `TestTruncatedGoClient`: 0/10/100 KiB of 10/1000/200 KiB, half and full close, Go's client cancelled mid-upload); a full body returns `nil` with every byte (`TestFullRead`, 0 B to 3 MiB, across the 512-byte and chunk boundaries) |
| a **panic inside `Read`** (or `Read` stuck) | excluded by the premise: `prefixReaderOk`'s `Read` triple is a WP (no panic); for a request body it is `bodyRead_spec`'s claim, not this axiom's. `ReadAll` has no `recover`, so nothing half-done is observed |
| a **concurrent `Close`** while `ReadAll` runs | not provable: `ReqBodyClose_spec` takes `bodyReader rd R r`, which the caller passed to `ReadAll` as `Src` (exclusive, `opaque bodyReader`, documented exclusive); a duplicable `Src` gains nothing from the post, the caller could already copy it. (In Go, `(*body).Close` waits on `b.mu`, held by the blocked `Read`.) |
| **`http.MaxBytesReader`** (the lease handler's `S'`) | out of scope: its reader keeps `io.readerOkOut io.scratchOut` (the bytes past `n` arbitrary), not `prefixReaderOk` (they are kept), so no `prefixReaderOk` of it is derivable and `ReadAll_spec` does not apply; the lease handler uses `io.ReadAllScratch.spec` with Perennial's form of the post (state given back). Were it to apply, `S' ys` is a state its own triple reached and gives back the wrapped reader's (`MaxBytesReader_spec`) |
| **duplication**: the post returns `Src` and the caller keeps it | no: `Src []` is consumed by the pre; one `Src ys` comes back |
| the deferred **`Close` after a failed or a full read** | returns `nil` in every run (`ReqBodyClose_spec` claims `errStrOk`; checked: no panic, the handler returns and answers) |
| **another `Read` from the returned state** | **falls, against `bodyRead_spec`** (next section) |

## The finding: `bodyRead_spec` after `io.ErrUnexpectedEOF`

go1.27.3 `net/http/transfer.go:860-887`, `(*body).readLocked`:

```go
if b.sawEOF {
	return 0, io.EOF
}
n, err = b.src.Read(p)
if err == io.EOF {
	b.sawEOF = true
	if b.hdr != nil { /* chunked: trailer */ } else {
		if lr, ok := b.src.(*io.LimitedReader); ok && lr.N > 0 {
			err = io.ErrUnexpectedEOF
		}
	}
}
```

When the connection ends before a declared `Content-Length`, the `Read` that sees it returns
`io.ErrUnexpectedEOF` but sets `sawEOF`, so every later `Read` returns `(0, io.EOF)`, with fewer bytes
read than the request carried. `TestReadAfterUnexpectedEOF`: 10 of 1000 declared bytes,
`ReadAll` = 10 bytes, `unexpected EOF`; then `r.Body.Read` = `(0, EOF)`. `TestTruncatedGoClient`
shows the truncation inside the closed world: Go's own client, its request's context cancelled
mid-upload, closes the connection after 64 KiB of a 1 MiB body. `HReq.body` is the client's bytes
(Boundary's header, D42: "A fixed body's bytes are the request's"), so `bodyRead_spec`'s
`err = e → r ++ ys = R.body` is false at that state, which its post hands back
(`bodyReader rd R (r ++ ys)` whatever `err`).

A counterexample program (not built in Lean): a protocol whose requests' bodies are exactly ten
bytes, a client that sends one and cancels, and the handler
`b, err := io.ReadAll(r.Body); if err != nil { n, err2 := r.Body.Read(buf); if err2 == io.EOF && len(b)+n != 10 { panic("short") } }`.
With the new `ReadAll_spec` and `bodyRead_spec` the branch is unreachable (`b ++ ys = R.body`, length
10); Go takes it. The same without `io.ReadAll` (a `Read` loop, then one more `Read`) needs only
`bodyRead_spec`, so the falsity predates this change. Chunked bodies are not affected (the chunked
reader's `ErrUnexpectedEOF` is sticky, `sawEOF` unset); HTTP/2 not tried.

Not reachable from etcd: `pipelineHandler`, the lease handler and `hashKVHandler` each read their
body once (one `ReadAll`) and only `Close` it after an error.

Proposed fix (not applied; a trusted-statement change, for coordinator-E): `bodyRead_spec`'s post
after an error other than `e` gives a closed-for-reading state, not `bodyReader`: e.g.
`(⌜err = nil ∨ err = e⌝ ∗ bodyReader rd R (r ++ ys)) ∨ (⌜err ≠ nil ∧ err ≠ e⌝ ∗ bodyReaderFailed rd R)`,
`ReqBodyClose_spec` taking either; `prefixReaderOk` and `ReadAll_spec` gain the failed state as a
parameter `F` (post `⌜err ≠ nil⌝ ∗ ∃ ys, F ys`), which `bodyReader_prefixOk` instantiates with
`fun _ => bodyReaderFailed rd R` (and `bodyReader_readerOk` / Perennial's `io.readerOk` the same,
whose state after an error is `S` too). Weakening the `EOF` clause instead (`EOF` also with `ys = []`)
would lose `ReadAll`'s `nil → Src B`.

## Not tried

HTTP/2 request bodies (`internal/http2`'s `requestBody`: a pipe with a sticky error); TLS; the Lean
counterexample (the HTTP program needs `Serve_ok`, a protocol and a client: a large proof for a
statement whose Go side is already measured).
