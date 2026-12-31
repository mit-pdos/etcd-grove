# `io.PipeWriter.CloseWithError`: a close with `io.EOF` is a clean close

2026-12-28, `zp3-ax-snap/2026-12-28`. Found while defining `backend.readerStreams`.

**Verdict: false of Go.** `io.PipeWriter.CloseWithError.wp_proof` asked the closer for `Φ bs` (the bytes written are a
complete stream) only when `err = nil`. Go's `closeWrite` (go1.27.3 `io/pipe.go`) stores `io.EOF` for a nil error, so
`CloseWithError(io.EOF)` cannot be told from `Close`: the reader gets `io.EOF` after however many bytes were written.
`io.Pipe.wp_proof` gave the reader `readerStreams … Φ`, whose streams ending in `io.EOF` satisfy `Φ`, and
`io.MultiReader.wp_proof` turned that into a contract a program can use (`http.streamReads`). The premise `□ E err` does
not exclude `io.EOF`: `http.errStrOk` holds of it.

**Evidence**

- `examples/axiomcx/pipecloseeof/pipecloseeof_test.go`, run on go1.27.3 with `-race`: "ab" written of "abcd", closed with
  `io.EOF`: the reader of `io.MultiReader(empty buffer, pipe)` gets "ab" and `io.EOF`, exactly as after a nil close.
- `examples/axiomcx/pipecloseeof/Contradiction.lean`: with `Φ := False`, the three axioms prove that a read after
  `CloseWithError(io.EOF)` never returns `io.EOF`. Not built: the axioms it uses are gone.

**Reach.** `newSnapshotReaderCloser` closes the pipe with the error of `snapshot.WriteTo`, of which its spec said only
`errStrOk`. So the proof used the axiom where nothing excluded `io.EOF`.

**Not an etcd bug**: `nonissues/etcd-snapshot-pipe-closed-with-eof.md`.

**Change.** The axioms are not repaired but removed: `newSnapshotReaderCloser` is proved over the real `io/pipe.go`
(`io.PipeExact.wp_pipe_exact`), where a stream is complete when it has the snapshot's exact size, whatever the close.
That is also what `exactReadCloser`, the message's reader, checks.
