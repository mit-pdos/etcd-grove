---
upstream: known
checked: 2026-12-16
links:
  - etcd-io/etcd#22517 issue open: this bug (HashKV changes while a compaction deletes every key); its reporter did not reproduce the false alarm end to end
  - etcd-io/etcd#22515 pr open: the fix (filter by Keep(compactRev) when Keep(rev) is empty), not approved yet; cherry-picked into the fork (319645612)
  - etcd-io/etcd#23017 issue open: a different false CORRUPT path (Compact(0) caches a revision-0 hash)
  - etcd-io/etcd#15919 issue closed: an earlier hash mismatch on resuming a scheduled compaction after a restart
blocks-proof: yes
---

# mvcc: HashKV differs between members while one is still compacting a key space with no live key, and the periodic corruption check raises a false CORRUPT alarm

When no key is live at a revision, `HashKV` at that revision includes every old revision at or below the
compaction revision that the member has not yet physically deleted. Two members holding the same data
then answer `HashKV` at the same revision, with the same compaction revision, with different hashes while
one of them is still compacting, and the leader's periodic corruption check raises a `CORRUPT` alarm,
which stops writes to the cluster until an operator disarms it.

**Expected:** members with the same data should answer `HashKV` at the same revision and compaction
revision with the same hash, as the corruption checker assumes (`PeriodicCheck`: "same compact revision
then hashes must match"); a cluster without corruption should never raise `CORRUPT`.

**Impact:** clusters with `--corrupt-check-time` set. The window is a compaction's progress: from the
compaction's apply until its deletes are committed (with the default batch limit of 1000 revisions and
the default backend commit interval of 100 ms, up to about 100 ms for a small key space; longer with many
revisions or a larger `--experimental-compaction-sleep-interval`). The key space must hold no live key at
the hashed revision (every key deleted, for example a test or a cleared prefix-only cluster), so it is
rare in a Kubernetes cluster and common in a freshly cleaned one. All releases with the hash's keep
filter (since 3.3).

**Reproduction:** `TestPeriodicCheckNoFalseAlarmDuringCompaction` in
[`issues/etcd-hashkv-compaction-no-live-key-false-corrupt/corrupt_compaction_test.go`](etcd-hashkv-compaction-no-live-key-false-corrupt/corrupt_compaction_test.go),
run as package `tests/integration` against etcd-io/etcd@14eeb37c0bb9 (main, 2026-12-15; the
`go.etcd.io/etcd/*` modules at that pseudo-version), go1.27.3 linux/amd64. A 3-member cluster; member 2 is
restarted with `CompactionBatchLimit: 1`, `CompactionSleepInterval: 1h` (a per-member setting that makes
its compaction slow); ten keys are put and deleted, a key is put and deleted, the cluster is compacted at
the first delete's revision; every member's `HashKV` at the last revision, then the leader's
`PeriodicCheck`, then `AlarmList`:

```
$ go test ./integration -run TestPeriodicCheckNoFalseAlarmDuringCompaction -count=1
    corrupt_compaction_test.go:72: HashKV at revision 14 (compaction revision 12): [{hash:2598991840 compactRev:12} {hash:2598991840 compactRev:12} {hash:136718906 compactRev:12}]
        Messages:   	members 0 and 2 disagree on HashKV at the same revision and compaction revision
        Error:      	Not equal:
        	            	expected: []*etcdserverpb.AlarmMember(nil)
        	            	+  Alarm: (etcdserverpb.AlarmType) 2,
        Messages:   	alarms after the periodic check
--- FAIL: TestPeriodicCheckNoFalseAlarmDuringCompaction (1.24s)
```

The same test fails the same way at the etcd fork's pin (`8b012706e`, `etc/goose.py`'s project etcd).

**Cause:** `kvHasher.WriteKeyValue`
([hash.go#L72](https://github.com/etcd-io/etcd/blob/14eeb37c0bb9/server/storage/mvcc/hash.go#L72)) skips a
revision at or below the compaction revision unless `Keep(rev)` holds it, but only `if len(h.keep) > 0`.
With no live key, `Keep(rev)` is empty, so the hash takes every such revision still in the backend, which
the scheduled compaction is deleting batch by batch: the hash depends on the compaction's progress, not
on the data. `PeriodicCheck`
([corrupt.go#L250](https://github.com/etcd-io/etcd/blob/14eeb37c0bb9/server/etcdserver/corrupt.go#L250))
compares the leader's hash with each follower's at the same compaction revision and alarms on a
difference.

## Proof

yes, fixed in the fork: the defragmentation-and-hash extension of `etcd_robust` (the defrag-hash plan:
the maint workload's HashKV agreement check and its no-`CORRUPT` check) asserts exactly this agreement, and a
deployment with the kv workload (whose transactions may delete every key) beside maint and an
auto-compactor reaches the window. The fork carries PR #22515's fix (`etc/goose.py`'s etcd pin
`319645612`, branch `fix-hashkv-empty-keep/2026-12-16`; approved by Frans, #92 7754198853), so the
statement needs no exclusion.

## Fix

**Branch**: `fix-hashkv-empty-keep/2026-12-16` in upamanyus/etcd (pushed): 72474c37a test (fails),
319645612 fix (etcd-io/etcd PR #22515's de2627f9f cherry-picked unchanged; the test passes, as do
`server/storage/mvcc`, `server/etcdserver` and `tests/integration`'s `TestPeriodicCheck*`,
`TestCompactHashCheck*`, `TestV3HashKV`)
**Base**: the fork's pin 8b012706e (upstream etcd-io/etcd@14eeb37c0bb9 for the reproduction)

**PR draft**: upstream's #22515 covers it; our test adds the end-to-end false alarm its issue lacks.

## Notes

Found by reading `hash.go` while writing the maint workload; the unit-level mismatch (one store's
`HashByRev` during and after its own compaction) and the cluster-level alarm above were both reproduced
before the upstream search found #22517.
