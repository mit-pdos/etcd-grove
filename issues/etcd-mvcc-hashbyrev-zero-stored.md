---
upstream: none
checked: 2026-11-03
links:
blocks-proof: yes
---

# mvcc: after a compaction at revision 0, HashKV of the latest revision returns the hash of revision 0, and the corruption check raises a false CORRUPT alarm

After a client's `Compact(0)` (accepted: nothing was compacted before), every later `HashKV` at
revision `0`, which means the latest revision, returns the hash stored by that compaction, of the
empty revision 0, with hash revision `0`, instead of hashing the current keys. `etcdctl endpoint
hashkv` (whose `--rev` defaults to `0`) reports it, and it stays until ten later compactions push it
out of the stored hashes. With the periodic corruption check on, a leader that has applied the
compaction raises a `CORRUPT` alarm against a follower that has not applied it yet, although every
member holds the same data, and the cluster then refuses writes.

**Expected:** `HashKV` with revision `0` should hash "all keys" at the latest revision, as
[`Maintenance.HashKV`'s documentation](https://github.com/etcd-io/etcd/blob/4b0b745025716b893c64dbee443e3f969931a16b/client/v3/maintenance.go#L66-L69)
says and as it does without a stored hash at revision `0`; and the corruption check should not raise
`CORRUPT` on members with the same data.

**Impact:** a cluster on which a client ran `Compact(0)` (no etcd compactor issues it: the periodic
one compacts at a revision it read, the revision one skips revisions at or below `0`). From then on
`HashKV(0)` and `etcdctl endpoint hashkv` report the same constant hash on every member that applied
the compaction, whatever the data. With `--corrupt-check-time` (off by default), the leader's
periodic check reads its own `HashByRev(0)` (the stored hash: revision `0`, compaction revision `-1`)
and asks its peers for revision `0`: a follower that applied the compaction answers with the same
stored hash, so a real divergence goes undetected until the stored hash is evicted (ten later
compactions; never, without compactions); a follower that has not applied it yet (lagging, or cut off
for a moment) answers with the hash of its current keys, also with compaction revision `-1`, and the
leader raises `CORRUPT` against it. Reproduced on `main`; release branches not checked.

**Reproduction:** `TestHashKVLatestAfterCompactZero` in
[`issues/etcd-mvcc-hashbyrev-zero-stored/hashkv_after_compact_zero_test.go`](etcd-mvcc-hashbyrev-zero-stored/hashkv_after_compact_zero_test.go),
copied (as `zz_hashkv_after_compact_zero_test.go`) into `tests/integration/clientv3` at
etcd-io/etcd@4b0b745025716b893c64dbee443e3f969931a16b (2026-11-03), go1.27.3 linux/amd64 (a
1-member cluster: `Compact(0)`, three puts, then `HashKV` at `0` and at the last put's revision):

```
$ (cd tests && go test ./integration/clientv3 -run '^TestHashKVLatestAfterCompactZero$' -count=1)
--- FAIL: TestHashKVLatestAfterCompactZero (0.23s)
    zz_hashkv_after_compact_zero_test.go:52:
        	Error:      	Not equal:
        	            	expected: 4
        	            	actual  : 0
        	Test:       	TestHashKVLatestAfterCompactZero
        	Messages:   	HashKV(0) should hash the latest revision
FAIL
```

The false alarm: `TestPeriodicCheckNoFalseAlarmAfterCompactZero` in
[`issues/etcd-mvcc-hashbyrev-zero-stored/periodic_check_after_compact_zero_test.go`](etcd-mvcc-hashbyrev-zero-stored/periodic_check_after_compact_zero_test.go),
copied (as `zz_corrupt_compact_zero_test.go`) into `tests/integration` at
etcd-io/etcd@83327da60caa05f3cb88ee20d11f3068b8f0ad02 (main, 2026-12-16), go1.27.1 linux/amd64. A
3-member cluster; three puts, applied by every member; one follower is cut off from the others
(`InjectPartition`: raft messages only, its peer HTTP handler still answers); `Compact(0)` through the
leader; once the leader has stored the compaction's hash, the leader's `PeriodicCheck`, then
`AlarmList`:

```
$ (cd tests && go test ./integration -run '^TestPeriodicCheckNoFalseAlarmAfterCompactZero$' -count=1)
--- FAIL: TestPeriodicCheckNoFalseAlarmAfterCompactZero (1.18s)
    zz_corrupt_compact_zero_test.go:69: leader's stored hashes: [{Hash:1084519789 CompactRevision:-1 Revision:0}]
    logger.go:146: ... WARN	m1	same compact revision then hashes must match	{"member": "m1", "leader-compact-revision": -1, "leader-hash": 1084519789, "follower-compact-revision": -1, "follower-hash": 3194447918, "follower-peer-id": "6557acc62e301fc7"}
    zz_corrupt_compact_zero_test.go:77:
                Error:          Not equal:
                                expected: []*etcdserverpb.AlarmMember(nil)
                                actual  : []*etcdserverpb.AlarmMember{(*etcdserverpb.AlarmMember)(0x131627838480)}
                Messages:       alarms after the periodic check
FAIL
```

Both tests fail the same way at the etcd fork's pin (`a49521940`, on `3677461a6`; as
`server/storage/mvcc`'s `TestHashByRevZeroAfterCompactZero` and `tests/integration`'s
`corrupt_compact_zero_test.go`, commit `62f140cf5`), and pass with the fix below (`9e431751e`).

**Cause:** [`hashStorage.HashByRev`](https://github.com/etcd-io/etcd/blob/4b0b745025716b893c64dbee443e3f969931a16b/server/storage/mvcc/hash.go#L139-L153)
first returns any stored hash with `Revision == rev`, before
[`store.hashByRev`](https://github.com/etcd-io/etcd/blob/4b0b745025716b893c64dbee443e3f969931a16b/server/storage/mvcc/kvstore.go#L193-L195)
resolves `rev == 0` to the current revision; a compaction at `0` passes
[`updateCompactRev`](https://github.com/etcd-io/etcd/blob/4b0b745025716b893c64dbee443e3f969931a16b/server/storage/mvcc/kvstore.go#L207-L232)
(`0 > compactMainRev = -1`) and
[stores](https://github.com/etcd-io/etcd/blob/4b0b745025716b893c64dbee443e3f969931a16b/server/storage/mvcc/kvstore.go#L260)
a hash with `Revision: 0` and `CompactRevision: -1`. `PeriodicCheck`
([corrupt.go#L250](https://github.com/etcd-io/etcd/blob/83327da60caa05f3cb88ee20d11f3068b8f0ad02/server/etcdserver/corrupt.go#L250))
alarms when a follower's compaction revision equals the leader's and the hashes differ; a follower
that has not applied the compaction still has compaction revision `-1`.

## Proof

yes: the corruption checker's obligation (`notes/defrag-proof/plan.md` §4 row 7: `PeriodicCheck`
and the apply invariant "no CORRUPT ever committed") reads `HashKV` at revision `0`, and is false with
a client's `Compact(0)` on a never-compacted cluster and a lagging follower. Fixed in the fork: the
pin is `9e431751e` (`etc/goose.py`, branch `fix-hashbyrev-zero-stored/2026-12-19`), whose
`HashByRev` never returns a stored hash for `rev = 0`
(`Proof/go_etcd_io/etcd/server/v3/storage/mvcc/hashStorage__HashByRev.lean`), so no statement needs
to exclude `Compact(0)` for this bug (`etcd-restore-scheduled-compact-zero` is a separate one).

## Fix

**Branch**: `fix-hashbyrev-zero-stored/2026-12-19` in upamanyus/etcd (pushed): 62f140cf5 tests (fail),
9e431751e fix (on a49521940, the monitor race fix on the fork's pin 3677461a6; approved by
coordinator-E on #92). With it, both tests pass, as do `go test ./storage/mvcc/...`, `./etcdserver/`'s
corruption tests and tests/integration's `TestPeriodicCheck*`, `TestCompactHashCheck*`,
`TestCorrupt*` (five runs).
**Base**: etcd-io/etcd@83327da60caa05f3cb88ee20d11f3068b8f0ad02 (the reproduction); the fork's a49521940 (the fix)

**PR draft**:

Title: mvcc: HashByRev(0) hashes the latest revision, never a stored hash

`HashByRev` returns a stored hash whose `Revision` equals `rev` before `hashByRev` resolves `rev == 0`
to the current revision, so after a `Compact(0)` it answers `HashKV(0)` with the hash of the empty
revision 0, and the periodic corruption check compares it with a lagging follower's current hash at the
same compaction revision and raises `CORRUPT`. This PR skips the stored hashes when `rev == 0`.

**If a reviewer asks**: rejecting `Compact(rev <= 0)` with `ErrCompacted` would close this and
[`etcd-restore-scheduled-compact-zero`](etcd-restore-scheduled-compact-zero.md) together, but changes
an accepted request's answer; this fix changes only `HashKV(0)`.

## Notes

Another edge of a compaction at revision 0: [`etcd-restore-scheduled-compact-zero`](etcd-restore-scheduled-compact-zero.md)
(rejecting `Compact(0)` would close both).
