# `http.MaxBytesReader_ok`'s EOF clause (lease 7(b) Phase A): axiom review (2026-12-09)

Change reviewed by coordinator-E (#84 7554564116, OK'd 7554579585, checked against go1.27.3); for Frans via
etcd-grove-03 with the rest of Phase A's texts. Branch `lease-7b/2026-12-09`. Statement: `MaxBytesReader_spec`,
`Proof/net/http/Boundary.lean`; the axiom `http.MaxBytesReader_ok` (`Proof/net/http/Axioms.lean`) is unchanged
in name, its statement is the spec's. Earlier reviews of the same axiom: `http-maxbytes.md` (the scratch byte,
`readerOkUntil`), `http-bodyread-failed.md`.

## The change

- **Before (post):** `io.readerOkOut io.scratchOut lr S' (fun _ e => mbErrTree e)`
- **After (post):** `io.readerOkOut io.scratchOut lr S' (fun r e => iprop(mbErrTree e ∗ (∀ x, ioEOF x -∗ ⌜e = x⌝ -∗ E r e)))`

`E` is the wrapped reader's error predicate (the premise's `readerOkUntil io.scratchOut ri S F E`), `ioEOF x` is
`globalAddr io.EOF ↦□ x`. Reading: an `io.EOF` the limited reader returns, after delivering `r` in all, is one the
wrapped reader returned after delivering the same `r`. Every other error is as before (`mbErrTree`).

**Polarity:** the post is stronger: the axiom claims more.

## Why it is true of Go

go1.27.3 `net/http/request.go:1233-1271`, `(*maxBytesReader).Read`:

- `if l.err != nil { return 0, l.err }`: the error is sticky; a re-read delivers nothing more and returns the same
  error, after the same cumulative bytes.
- `if len(p) == 0 { return 0, nil }`; `if int64(len(p))-1 > l.n { p = p[:l.n+1] }`: the trim changes no delivered
  bytes, only how many the wrapped reader may give.
- `n, err = l.r.Read(p)`; `if int64(n) <= l.n { l.n -= int64(n); l.err = err; return n, err }`: **under the limit**
  the wrapped reader's `n` and `err` are returned unchanged, so an `io.EOF` here is the wrapped reader's after the
  same bytes (cumulatively: every earlier call delivered exactly the wrapped reader's bytes too).
- Otherwise (**over the limit**): `n = int(l.n)`, `l.n = 0`, `requestTooLarge()`, `l.err = &MaxBytesError{l.i}`,
  returned: never `io.EOF`.
- **At exactly the limit** (`l.n = 0`): the trim makes `p` one byte long; the wrapped reader returns `(0, io.EOF)`,
  which passes as above (`0 ≤ 0`), or a byte, which is over the limit (`*MaxBytesError`).

## Go check

`examples/axiomcx/maxbytes/eof_test.go` (run with go1.27.3: `GOTOOLCHAIN=go1.27.3 go test -run TestEOF .`, passes):

- `TestEOFIsWrappedEOF`: bodies of 0, 1, 5, 7, 8 (= the limit), 9 and 100 bytes, read in 3-byte calls through a
  counting wrapped reader. Every `io.EOF` of `lr` comes after exactly the bytes after which the wrapped reader
  returned `io.EOF` (at the limit included); over the limit the error is `*MaxBytesError`. A re-read returns
  `(0, same error)`.
- `TestEOFWithBytesInOneCall`: a wrapped reader returning `(k > 0, io.EOF)` in one call, under and at the limit:
  `lr` returns the same `(k, io.EOF)`; over the limit, `*MaxBytesError`.

## Attacks considered

- **A wrapped reader whose `EOF` comes short of its contract's end:** the clause only passes `E` on; what `E` says at
  `EOF` is the wrapped reader's own claim (for a request body, `bodyRead_spec`'s `err = e → r ++ ys = R.body`, kept
  by `bodyReader_readerOkUntilEOF`; after a failed `Read` the body is `bodyFailed`, whose `E` claims nothing at
  `EOF`).
- **The `p[l.n]` scratch byte** (`http-maxbytes.md`): over the limit, never `EOF`; under it, no scratch byte.
- **`io.EOF` reassigned:** `ioEOF x` is the global's value at the time the caller holds it (persistent, read-only),
  the same value the limited reader compares nothing against: the clause is stated against whatever value the
  global has, as `io.ReadAll.spec`'s.
- **Concurrent reads:** the reader is exclusive (`readerOkOut`'s state); not used concurrently by etcd.

## Reach

`MaxBytesReader_ok`'s one user is `leasehttp.leaseHandler.ServeHTTP` (`grep MaxBytesReader_spec`): it instantiates
`E` with `bodyReader_readerOkUntilEOF`'s predicate and gets `ys = R.body` at `EOF`, which closes its `nil`-request
arm (the `sorry`) together with `raftProto`'s request clause and `UnmarshalPb`'s uniqueness clause.
