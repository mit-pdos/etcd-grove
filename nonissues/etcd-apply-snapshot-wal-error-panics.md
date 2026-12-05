---
upstream: none
checked: 2026-12-05
links: issues/etcd-wal-flush-error-drops-buffered-state.md
blocks-proof: yes
---
# etcd: the apply goroutine panics, not exits, when its snapshot's WAL write fails

The raft loop `Fatal`s on every WAL error (`SaveSnap`, `Save`, `Sync`: `etcdserver/raft.go:269-292`), but
the apply goroutine also writes the WAL: `EtcdServer.snapshot` (`etcdserver/server.go:2121`), reached from
`applyAll` through `snapshotIfNeededAndCompactRaftLog`, calls `s.r.storage.SaveSnap(snap)`, i.e.
`WAL.SaveSnapshot`, and on an error calls `lg.Panic("failed to save snapshot", ...)` (`server.go:2160-2161`).
The apply goroutine snapshots after batch k's `notifyc` and `raftAdvancedC`, while the raft loop already
runs batch k+1, so the two threads' WAL calls interleave under `w.mu`.

One interleaving: the raft loop's `Save` fails with `EFBIG` (the tail at the file system's maximum file size)
and unlocks `w.mu`; before it reaches its `Fatal`, the apply goroutine's `SaveSnapshot` takes `w.mu`,
fails on the same full tail (its record cannot land), and panics. The apply goroutine's own `SaveSnapshot`
can also be the first write to cross the limit.

**Why not an issue:** found by code reading, no test (reaching it needs a WAL tail at ext4's `s_maxbytes`,
16 TiB, or another write error). In a real process a panic and a `Fatal` both end it, before anything
acknowledged depends on the failed write; the difference is the exit's form, not data. Code at the etcd pin
of `etc/goose.py`.

## Proof

yes: the robustness theorem counts an exit (`Fatal`) as safe and a panic as a failure. Under the
no-I/O-error environment assumption (`NoIoErr`, `walCov`) `EFBIG` stays reachable (the reopened tail can be
arbitrarily long, `notes/wal-units/noioerr.md`), so this panic is reachable in the model, and no WAL
specification refutes it: the apply goroutine's `SaveSnapshot` really can fail. The WAL unit `wal-stuck`'s
writer-token design (only the raft loop writes) rests on a false premise
(branch `wal-stuck/2026-12-04`, `notes/wal-units/stuck.md`, "Second blocker found 2026-12-05").

## Notes

Found 2026-12-05 by the `wal-stuck` unit (#50 7430256877). With Upamanyu (via coordinator-E) to decide:
(a) an environment assumption excluding `EFBIG` at the maximum file size (etcd-grove-03 and the worker
support it, #50 7430282682), (b) a fork change bounding the WAL tail, or (c) a named known limitation.
