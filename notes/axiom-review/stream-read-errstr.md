# F2b-2's chain: a streamed request body's `Read` errors are `errStrOk`

Short review (2026-12-05, branch `f2b/2026-12-05`; ledger 2026-12-05 "F2b-2's chain"; `notes/audit.md` F2b,
review `http-stream-close.md`, F2b). The texts reviewed:

- `http.streamHas` (`Proof/net/http/Boundary.lean`, what `NewRequest` takes as a streamed body) reads the stream at the
  error predicate `http.errStrOk`, `streamReads rd Pre Φ errStrOk`: every `Read` returns `nil`, `io.EOF` or an error
  whose `Error()` returns and whose tree is well formed. (`streamReaderOk`/`streamReads` gain the parameter `E`,
  default `True`; `bodyStream_streamReaderOk`, the server's side, stays at `True`.)
- `io.MultiReader.spec` (trusted) gives that contract of `io.MultiReader(buf, rc)`, for `buf` a `*bytes.Buffer` and
  `rc` a `backend.readerStreams` reader.
- `backend.readerStreams`'s meaning (opaque, `InvSnapshot.lean`): its `Read` errors other than `io.EOF` are `errStrOk`.
- `io.PipeWriter.CloseWithError.spec` (trusted) takes `http.errStrOk err` of its argument: the pipe's reader returns
  that error itself.
- What discharges the premises (proved): `newSnapshotReaderCloser` passes `snapshot.WriteTo`'s error, which is
  `errStrOk` (`backend.snapshot.WriteTo` → `bbolt.Tx.WriteTo` → `io.CopyN` at `E := errStrOk`: the writer's errors, by
  F2b-2 (c)'s pipe; the file's `ReadAt` errors, by F2b-2 (d)'s `osErrKnown` and `errStrOk_of_osErrKnown`; `io.EOF`;
  bbolt's meta-page `errors.New` error).

**Go (go1.27.3; etcd `pkg/v3/ioutil/readcloser.go`, `io/pipe.go`, `io/multi.go`, `bytes/buffer.go`):**
- The body is `createSnapBody`'s `MultiReader(bytes.NewBuffer(env), ReaderAndCloser{exact(pr)})`, `exact` being
  `ioutil.NewExactReadCloser(pr, size)` (`snap.NewMessage`).
- `*bytes.Buffer.Read` fails only with `io.EOF` (empty buffer), which `MultiReader` swallows to move to the next reader.
  `MultiReader` returns the other readers' errors unchanged, and `io.EOF` only after the last reader's.
- The exact reader returns `ErrExpectEOF` past the size, `ErrShortRead` on `(0, _)` before it (masking the pipe's
  error), and otherwise the pipe's `(n, err)` unchanged. Both are `fmt.Errorf` with no `%w`, so `*errors.errorString`s.
- The pipe's reader returns `io.EOF` after the writer's `Close`, the writer's `CloseWithError(e)` value `e` itself
  (`e ≠ nil`), or `ErrClosedPipe` once the reader end is closed.
- So a `Read` error other than `io.EOF` is one of `ErrShortRead`, `ErrExpectEOF`, `ErrClosedPipe` (`errStrOk`, leaves),
  or the writer's `e`, which the `CloseWithError` premise makes `errStrOk`.

**Check:** `examples/axiomcx/streamreaderr` (6 tests, PASS ×30 with `-race`). They drive the sender's body over
a real pipe:
- a complete stream gives `io.EOF` after the envelope and the data;
- the writer's `CloseWithError(e)` reaches the body's `Read` as `e` itself once the size's bytes came. This holds
  for an `errors.New` error and a `fmt.Errorf` one;
- before the size's bytes came, the exact reader's `ErrShortRead` replaces it;
- `ErrShortRead`/`ErrExpectEOF` are `*errors.errorString`;
- closing the reader end during a blocked `Read` gives `ErrClosedPipe` or `ErrShortRead`;
- **the excluded case:** a writer error whose `Is` panics reaches the body's `Read` unchanged at the exact size, and
  `errors.Is` on it panics. This is why `CloseWithError` takes the premise.

**Seen while checking (not this review's claim):** `exactReadCloser.Close` reads its byte count `br` with no
synchronization, so a `Close` concurrent with a `Read` is a data race under `-race`. The first version of the
`ErrClosedPipe` test called it from another goroutine during a blocked `Read`, and failed 1 in 10. `streamCloseOk`
allows that concurrency ("concurrently with a `Read` included", from net/http's own `Close` after `RoundTrip`
returned: review `http-stream-close.md`, Q3). The exact reader is inside `snap.NewMessage`'s trust-boundary axiom
(not translated), whose `Close` claim is `snap.closeErr`: `nil` or `ErrShortRead`. Go's memory model lets a racy read
of a word-sized `int64` see only some value that was written (no tearing on 64-bit targets), so the comparison
gives one of the two results and `closeErr` holds under the race too. The axiom is not falsified. If the exact reader
is ever translated, its proof cannot rely on this, since a racy non-atomic access is undefined in Perennial; it
would need `Close` serialized after the last `Read`. etcd's snapshot sender reaches it (the peer stopped mid-send,
or the receiver answering early, while net/http's writeLoop still reads the body): `issues/etcd-rafthttp-snapshot-
close-races-body-read.md` (coordinator-E #89 7444353840 asked for the entry), `blocks-proof: no`.

**Verdict:** true of Go for every writer error the premise admits.
