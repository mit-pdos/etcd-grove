---
upstream: none
checked: 2026-12-26
links:
blocks-proof: no
---

# etcdserver: many concurrent snapshot requests on a slow disk crash the member with "thread exhaustion"

A member's process exits with Go's `fatal error: thread exhaustion` when about 10,000 `Snapshot` requests
wait for the disk at the same time. That takes a slow or stalled disk and a database that is not in the page cache.

**Expected:** a member should refuse or delay snapshot requests beyond what it can serve, and keep running, as it
does for proposals (`etcdserver: too many requests`).

**Impact:** any client allowed to take a snapshot (with authentication enabled, a user with the root role) can
end a member's process, and the process cannot recover from this error. The default configuration has no limit
that prevents it: neither connections nor streams per connection are limited to fewer. It takes thousands of
simultaneous snapshots, so it is a robustness problem and unlikely in ordinary use. Reproduced on `main`; the
3.4, 3.5 and 3.6 release branches start the copy in the same way but were not tested.

**Reproduction:** `TestSnapshotManyConcurrentSlowDisk` in
[`issues/etcd-snapshot-rpc-thread-exhaustion/snapshot_slow_disk_test.go`](etcd-snapshot-rpc-thread-exhaustion/snapshot_slow_disk_test.go),
copied into `tests/e2e` at etcd-io/etcd@f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1 (2026-12-22, `main`), go1.27.5
linux/amd64, with the `etcd` binary built from the same commit in `bin/`. The test runs that binary with its data on
an ext4 file system over a device-mapper `delay` device, writes 64 MB, pages the database out, delays reads by 5 s and
sends 12,000 `Snapshot` requests on 12 connections. It needs root and the `dm-delay` module, is skipped without them,
and takes about three and a half minutes:

```
$ (cd tests && go test ./e2e -run '^TestSnapshotManyConcurrentSlowDisk$' -count=1 -v)
    snapshot_slow_disk_test.go:97:
        	Error:      	Should be true
        	Messages:   	the member exited; its last output:
        	            	runtime: program exceeds 10000-thread limit
        	            	fatal error: thread exhaustion
--- FAIL: TestSnapshotManyConcurrentSlowDisk (205.74s)
```

**Cause:** [`maintenanceServer.Snapshot`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/etcdserver/api/v3rpc/maintenance.go#L140-L152)
starts a goroutine for each request that copies the database file with bbolt's `Tx.WriteTo`, and nothing limits how
many run at once. A goroutine blocked in a file read holds an operating system thread, and the Go runtime exits a
process that needs more than 10,000 threads (`runtime/debug.SetMaxThreads`).

## Proof

no: the model of Go the proofs use has no limit on operating system threads, so no theorem says that a member stays
under it. The fork carries a fix all the same (2026-12-26, approved by zeldovich): the fix is `d927d559c`
(branch `goose-lean-snaplimit-on-4fdcfabf/2026-12-26`, an ancestor of `etc/goose.py`'s pin), with which the test above passes.

## Fix

`Snapshot` copies at most 64 snapshots at once and refuses further requests with `ErrTooManyRequests`. The slot is
given back when the copy ends, which can be after the handler returned. The commit has the test above and a unit test,
`TestSnapshotConcurrencyLimit` (`server/etcdserver/api/v3rpc`). There is no branch off upstream `main` yet.

**If a reviewer asks**: requests are refused, not queued, because a copy lasts as long as its client takes to read it,
so a queued request could wait without bound behind slow clients, and `etcdctl snapshot save` has no deadline. The
number 64 is a choice: far below the thread limit, and more snapshots than a member is asked for at once.

## Notes

The limit covers `Snapshot` only. Other requests that read or write the disk were not tested for the same outcome.
The refusal reaches a client that is not etcd's Go client with the gRPC code `Unknown`
(`nonissues/etcd-v3rpc-togrpcerror-etcderror-unknown-code.md`).
