---
upstream: none
checked: 2026-12-04
links:
blocks-proof: no
---
# etcd: a failed WAL write drops the bytes another goroutine buffered, and a later `Sync` returns nil

The WAL's encoder writes through one shared page buffer (`ioutil.PageWriter`). When a flush of that
buffer fails, `PageWriter.flush` empties the buffer anyway (`bufferedBytes = 0` whatever `Write`
returned). The raft loop and the apply goroutine write the same WAL under `w.mu` in turn, so bytes one of
them buffered without a sync (a `Save` whose hard state changed only the commit index, which does not
need a sync) are dropped when the other one's write fails, and a later `Sync` flushes nothing and returns
nil: the records it was meant to make durable never reach the file.

**Why not an issue:** found by code reading, no test. Reaching it needs a write error on the WAL's tail
(`EFBIG` at the file system's maximum file size, or an I/O error), and the goroutine whose write failed
calls `lg.Fatal` (etcd's server on every `Save`/`SaveSnapshot` error), which ends the process before
anything acknowledged depends on the dropped records. Code: `PageWriter.flush`
(`pkg/ioutil/pagewriter.go`), `WAL.sync` (`server/storage/wal/wal.go`), at the etcd pin of
`etc/goose.py`.

## Proof

no: the WAL's proof keeps the shared handle on such a failure as a stuck handle (unit `wal-stuck`,
`notes/wal-units/stuck.md`), on which `Sync` and `Close` are specified to return nil with nothing made
durable (the unit's steps 3-4); the failing thread's `Fatal` is the exit the robustness theorem counts as
safe.

## Notes

Agreed with etcd-grove-03 on #50 (7420253720): no harm, since the failing goroutine `Fatal`s.
