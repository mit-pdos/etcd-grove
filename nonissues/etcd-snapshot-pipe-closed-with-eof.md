---
upstream: none
checked: 2026-12-28
links:
blocks-proof: no
---
# etcdserver: a snapshot whose `WriteTo` failed with `io.EOF` closes its pipe as if it were complete

`newSnapshotReaderCloser` (`server/etcdserver/snapshot_merge.go`) streams a database snapshot through an `io.Pipe` and
closes the writer with `pw.CloseWithError(err)`, `err` being `snapshot.WriteTo`'s error. If that error is `io.EOF`, the
pipe's reader sees a normal end of stream: `closeWrite` stores `io.EOF` for a nil error (`io/pipe.go`), so
`CloseWithError(io.EOF)` and `Close` are the same to it.

**Why not an issue:** the reader of the message is not the pipe but `ioutil.NewExactReadCloser(rc, size)`
(`snap.NewMessage`), which returns `ErrShortRead` when the pipe ends before the snapshot's size. The send fails, as it
should. Found by reading; that `WriteTo` can return `io.EOF` at all was not shown.

## Proof

no: the proof states a snapshot's stream complete by its exact size, not by the pipe's `io.EOF`. Until 2026-12-28 an
axiom about `CloseWithError` got this case wrong (`notes/axiom-review/pipe-close-eof.md`).

## Notes

- `exactReadCloser.Read` (`pkg/ioutil/readcloser.go`) returns `ErrShortRead` only when the inner read gave no bytes: a
  reader that returned its last bytes together with `io.EOF`, which `io.Reader` allows, would end short with a plain
  `io.EOF`. `io.Pipe`'s reader never does: with an error it returns 0 bytes. `Close` also returns `ErrShortRead` then.
