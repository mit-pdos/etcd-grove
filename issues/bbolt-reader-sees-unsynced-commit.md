---
upstream: none
checked: 2026-12-04
links:
  - etcd-io/bbolt#1335 issue open: a reopen after a failed meta fdatasync trusts the page cache; the same unsynced meta page, a different outcome (corruption after a failed sync), not this bug
  - etcd-io/bbolt#331 issue closed: the order of Commit's two flushes; related, not this bug
blocks-proof: yes
---

# bbolt: a read transaction can return a commit that a power loss then erases

A `View` (any read-only transaction) that begins while another goroutine's `Update` is committing
can read that commit's data before the commit is durable. If the machine then loses power before
the commit's last sync completes, the reopened database does not have that data: the reader
returned values from a transaction that, after recovery, never happened. The writer's `Update` never
returned, but the reader's answer may already be with a client. Default options (a sync at every
commit), ext4 with its defaults.

**Expected:** a read-only transaction should see only commits that survive a crash, since bbolt
"supports fully serializable ACID transactions"
([README.md#L816](https://github.com/etcd-io/bbolt/blob/d0fa177da62e9fb90330953a432386a02dc6699d/README.md#L816)):
a reader that sees a transaction which is then rolled back by a crash has read uncommitted data.

**Impact:** any program that serves reads from bbolt to someone outside the process (a server
answering clients) and relies on bbolt alone for durability: after a power loss or kernel crash
its clients may have seen writes that are gone, although each write either returned an error or
nothing to its own client. The window is the second `fdatasync` of every commit, a few
milliseconds on a fast disk and longer on a slow or busy one; a process crash alone does not lose
the data (the page cache keeps it). etcd is not affected: it begins its backend's read
transactions only after its own commits returned, and rests its durability on its WAL. Every
release through v1.5.0 and `main`.

**Reproduction:** `TestReaderSeesUnsyncedCommit` in
[`issues/bbolt-reader-sees-unsynced-commit/reader_test.go`](bbolt-reader-sees-unsynced-commit/reader_test.go)
(with [`disk_test.go`](bbolt-reader-sees-unsynced-commit/disk_test.go), a module of its own whose
`go.mod` replaces `go.etcd.io/bbolt` by a checkout of etcd-io/bbolt@d0fa177da62e9fb90330953a432386a02dc6699d
(2026-12-03)), go1.27.3 linux/amd64, Linux 7.0, run as root (it makes a 1 GiB ext4 disk on dm-flakey
over a loop device, optionally under dm-delay). A child process opens the database, commits
`k = 1, 2, ...` one `Update` at a time, and runs `View` after `View`, reporting each new value of
`k` over a pipe to the test process. The test cuts the disk's power as soon as a `View` reports a new
value (dm-flakey drops every later write; the child is killed; the filesystem is unmounted and
mounted again, replaying its journal), then reopens the database and reads `k`. With every write
to the disk taking 100 ms (`BOLTREADER_DELAY_MS=100`, dm-delay; bbolt unmodified):

```
$ go test -c -o boltreader.test . && sudo BOLTREADER_TRIALS=3 BOLTREADER_DELAY_MS=100 ./boltreader.test -test.run TestReaderSeesUnsyncedCommit
--- FAIL: TestReaderSeesUnsyncedCommit (16.13s)
    reader_test.go:253: trial 0: client held: View returned up to 1, Update returned up to 0; power cut (25ms to switch); after reboot k = 0: LOST READ: a View returned a value the database no longer holds
    reader_test.go:253: trial 1: client held: View returned up to 1, Update returned up to 0; power cut (25ms to switch); after reboot k = 0: LOST READ: a View returned a value the database no longer holds
    reader_test.go:253: trial 2: client held: View returned up to 1, Update returned up to 0; power cut (25ms to switch); after reboot k = 0: LOST READ: a View returned a value the database no longer holds
    reader_test.go:256: 3 trials (mode react, delay 100 ms, failpoint false): 3 with a read ahead of the last returned Update at the cut, 3 lost reads, 0 lost acknowledged commits
FAIL
```

**Cause:** `Tx.writeMeta` writes the new meta page under `metalock`, releases the lock, and only
then calls `fdatasync`
([tx.go#L606-L615](https://github.com/etcd-io/bbolt/blob/d0fa177da62e9fb90330953a432386a02dc6699d/tx.go#L606-L615)).
`beginTx` takes `metalock` and copies the current meta through the read-only mapping
([db.go#L796](https://github.com/etcd-io/bbolt/blob/d0fa177da62e9fb90330953a432386a02dc6699d/db.go#L796),
`meta()` at [db.go#L1141](https://github.com/etcd-io/bbolt/blob/d0fa177da62e9fb90330953a432386a02dc6699d/db.go#L1141)),
which shows the page cache, so a reader begun after the unlock picks the new meta (the higher
valid txid) while it is not yet on disk. A power loss before that `fdatasync` completes leaves the
previous meta page on disk, and `Open` uses it.

## Proof

yes (fixed on the fork, 2026-12-04: see "Fix"): `examples/bbolt/netscw`'s checker requires every answered read-only transaction to be
linearizable with the audits that follow it, so `netscw_robust` is false as stated
(`notes/bbolt-netscw-proof-plan.md`, F1). bbolt's frozen specs record the behavior:
`Tx.Commit.spec` fires its update at the meta write, and `boltCrashRec` falls back to `Dl` until the
commit is synced. The plan's proposed sidestep was a program change (the server makes a read-only
transaction's view durable before answering it); with the fork's fix it is not needed, but bbolt's
specs do not say yet that a reader sees only synced commits: `Tx.writeMeta`'s proof now holds
`metalock` across the sync (spec unchanged), and stating it (`Tx.Commit.spec`/`beginTx`, the
commit's synced mark) is part of the netscw proof (`notes/bbolt-netscw-proof-plan.md`).

## Fix

On the goosed fork (decided by Upamanyu, 2026-12-04; not filed upstream): `upamanyus/bbolt@9084601`
(branch `goose-lean-metasync`, on `c7bf5a9`), `etc/goose.py`'s project `bbolt` pin since then.
`writeMeta` keeps `metalock` from the meta page's `writeAt` through its `fdatasync`, releasing it
before logging a failed sync (as on a failed write):

```diff
 	tx.db.metalock.Lock()
 	if _, err := tx.db.ops.writeAt(buf, int64(p.Id())*int64(tx.db.pageSize)); err != nil {
 		tx.db.metalock.Unlock()
 		lg.Errorf("writeAt failed, pgid: %d, pageSize: %d, error: %v", p.Id(), tx.db.pageSize, err)
 		return err
 	}
-	tx.db.metalock.Unlock()
 	if !tx.db.NoSync || common.IgnoreNoSync {
 		// gofail: var beforeSyncMetaPage struct{}
 		if err := fdatasync(tx.db); err != nil {
+			tx.db.metalock.Unlock()
 			lg.Errorf("[GOOS: %s, GOARCH: %s] fdatasync failed: %v", runtime.GOOS, runtime.GOARCH, err)
 			return err
 		}
 	}
+	tx.db.metalock.Unlock()
```

Why this one: it is the smallest change that makes the new meta invisible until its sync returned
(`beginTx` copies the meta under `metalock`). The alternative, `beginTx` taking the meta of the last
synced txid, needs a new field kept in step with both meta slots. Cost: a `Begin`, and a read
transaction's `Rollback` (`removeTx` takes `metalock`), waits for at most one meta sync; readers
already running are not delayed (they hold only `mmaplock`). No deadlock: while holding `metalock`
the writer takes no other lock (the order `metalock` before `mmaplock` of `beginTx`, `Close` and
`beginRWTx` is unchanged; a remap takes `mmaplock` in the writer's own `allocate`, before
`writeMeta`). With `NoSync` there is no sync, as before. Out of scope: after a *failed* meta sync the
lock is released and the page cache still holds the new meta (`etcd-io/bbolt#1335`).

Regression test in the fork: `TestFailpoint_ViewWaitsForMetaSync` (`tests/failpoint`, with gofail's
`beforeSyncMetaPage` at `sleep(2000)`, built after `make gofail-enable`): a `View` loop beside an
`Update` must not see the new value before the sleep ends. It fails at `c7bf5a9` (the new value seen
10 ms after the `Update` began) and passes at `9084601`. bbolt's own suite at `9084601`: `make test`
(both freelist types) and `make test ENABLE_RACE=true` pass, and the whole `tests/failpoint` package
passes with the failpoints enabled (go1.27.1 linux/amd64, `GOTOOLCHAIN=local`).

This issue's test against the fix (2026-12-04, the same harness and machine as below, `replace`
pointed at a checkout of `9084601`, and at a gofail-enabled copy of it for the failpoint):

| setup | trials | lost reads |
|---|---|---|
| 100 ms per write (dm-delay), cut at the first new `View` | 20 | 0 |
| bbolt's failpoint `beforeSyncMetaPage=sleep(3000)` | 5 | 0 |
| random cuts, 5 ms per write | 100 | 0 |
| random cuts, 20 ms per write | 100 | 0 |
| random cuts, no delay | 100 | 0 |
| contrast: unfixed `c7bf5a9`, 100 ms per write | 5 | 5 |

No lost acknowledged commit, every reopened database passed `Tx.Check`.

## Notes

How reachable it is (2026-12-04, the test above at the goosed fork `upamanyus/bbolt@c7bf5a9`, which
has the same `writeMeta`; 1 GiB ext4 on a loop device on the host's disk):
- **no widening**, the power cut at a random time 20-400 ms into the commits
  (`BOLTREADER_MODE=random`): 0 lost reads in 100 trials, although in 67 of them the test held a
  value a `View` had returned before its `Update` returned. dm-flakey cannot drop a write already
  submitted to the device (`dmsetup suspend` waits for it), and `writeMeta` submits the meta page
  microseconds after the unlock, before a reader's report reaches the test process, so this harness
  cannot cut power inside a fast disk's sync. A real power loss can (the write may still be in the
  disk's volatile cache), so the natural rate on real hardware is not measured here;
- **a slow disk** (dm-delay on every write, bbolt unmodified), random cuts: 19 of 100 trials lost a
  read at 5 ms per write, 23 of 100 at 20 ms; cuts on the first report: 20 of 20 at 100 ms (the
  fork), 10 of 10 at 100 ms on upstream `main` (`d0fa177`) and on v1.5.0;
- **bbolt's own failpoint** `beforeSyncMetaPage` (between the unlock and the `fdatasync`), enabled
  by bbolt's `make gofail-enable` in a copy of the fork, at `sleep(3000)` (`BOLTREADER_FAILPOINT=1`,
  built with `go.mod`'s `replace` pointed at that copy): 5 of 5.
No trial lost an acknowledged commit, and every reopened database passed `Tx.Check`.
