---
upstream: none
checked: 2026-12-17
links:
  - etcd-io/etcd#22515 pr open: the fix of the related empty-keep bug (Keep(compactRev) when Keep(rev) is empty); it does not fix this one (the test fails with and without it)
  - etcd-io/etcd#22517 issue open: a related bug (HashKV changes while a compaction deletes every key), a different trigger and cause
  - etcd-io/etcd#15919 issue closed: why a compaction stores its hash only when the previous compaction finished; the same agreement this bug breaks
blocks-proof: yes
---

# mvcc: the hash a compaction stores differs from HashKV of a member that has not applied the compaction yet, when no key is live at the compaction revision, and the corruption checks raise a false CORRUPT alarm

After every key has been deleted, compacting at the delete's revision makes the member store a hash for
that revision that differs from the hash a member holding the same data computes before it applies the
compaction, at the same revision and the same compaction revision. The leader's periodic and compaction
hash checks compare exactly these two answers, so a lagging follower (or the leader itself, if the
majority lags) is reported `CORRUPT`, which stops writes to the cluster until an operator disarms it.

**Expected:** two members holding the same data should answer `HashKV` at the same revision and
compaction revision with the same hash, whether the answer is a hash a compaction stored or one computed
on demand, as the corruption checker assumes (`PeriodicCheck`: "same compact revision then hashes must
match"; `checkPeerHashes`, which groups peers by hash at the leader's compaction revision).

**Impact:** clusters with `--corrupt-check-time` or the `CompactHashCheck` feature gate. The key space
must hold no live key at a compaction revision `r` while some key was live at the previous compaction
revision (every key deleted, then compacted at the delete: a cleared cluster, a test, a prefix-only
workload), and a member must answer between applying revision `r` and applying the compaction (a
follower a few entries behind, or any member when the compaction request is proposed after the delete).
Releases that store compaction hashes, by the code (only main and the fork were run).

**Reproduction:** `TestStoredCompactionHashMatchesFreshHash` in
[`issues/etcd-hashkv-stored-compaction-hash-differs/stored_fresh_hash_test.go`](etcd-hashkv-stored-compaction-hash-differs/stored_fresh_hash_test.go),
copied into `server/storage/mvcc` at etcd-io/etcd@83327da60caa05f3cb88ee20d11f3068b8f0ad02 (main,
2026-12-16), go1.27.3 linux/amd64. Two stores with the same history (a put at revision 2, a compaction
at 2, a delete of the key at 3); the first also compacts at 3 (as the leader does on applying the
compaction), the second has not yet (a lagging member); both answer `HashStorage().HashByRev(3)`, the
call `HashKV` and the corruption checker make:

```
$ go test ./storage/mvcc -run TestStoredCompactionHashMatchesFreshHash -count=1 -v
    stored_fresh_hash_test.go:39: s1 (compacted at 3): {Hash:3681333679 CompactRevision:2 Revision:3}; s2 (compacted at 2): {Hash:3520211144 CompactRevision:2 Revision:3}
        Error:      	Not equal:
        	            	expected: 0xdb6cb1af
        	            	actual  : 0xd1d228c8
        Messages:   	same revision and compaction revision, different hashes
--- FAIL: TestStoredCompactionHashMatchesFreshHash (0.00s)
```

The same at the etcd fork's pin `319645612` (with etcd-io/etcd#22515) and at its parent `8b012706e`
(without it): the same two hashes.

**Cause:** `scheduleCompaction(rev, prev)`
([kvstore_compaction.go](https://github.com/etcd-io/etcd/blob/83327da60caa05f3cb88ee20d11f3068b8f0ad02/server/storage/mvcc/kvstore_compaction.go))
hashes the revisions at or below `prev` filtered by `keep := kvindex.Compact(rev)`, which holds the
tombstone at `rev` and so is not empty: a revision live at `prev` but deleted by `rev` is skipped. A
member that has not applied the compaction computes the hash at `(rev, prev)` in `store.hashByRev`
([kvstore.go](https://github.com/etcd-io/etcd/blob/83327da60caa05f3cb88ee20d11f3068b8f0ad02/server/storage/mvcc/kvstore.go))
with `keep := kvindex.Keep(rev)`, which drops tombstones and is empty here: the hasher then filters
nothing below `prev` (without #22515) or filters by `Keep(prev)` (with it), and in both cases hashes the
revision live at `prev`. The two keep sets differ only when `Keep(rev)` is empty and `Compact(rev)` is
not. `HashByRev` returns the stored hash where it has one, so the leader's answer is the first and a
lagging follower's the second.

## Proof

yes: the defragmentation-and-hash extension of `etcd_robust` (the maint workload's check that two
members' `HashKV` answers at the same revision and compaction revision agree, and its no-`CORRUPT`
check; approved by Frans, #92 7754198853) is false at the fork's pin `319645612`: a deployment with the
kv workload (whose transactions may delete every key), maint and the compact workload or an auto-compactor
reaches it. Fixed in the fork: the pin is `3677461a6` (`etc/goose.py`, branch
`fix-hashkv-stored-keep/2026-12-17`), so the statement needs no exclusion; the proof's obligation is
`storedFresh.law` (`Proof/go_etcd_io/etcd/server/v3/storage/mvcc/HashModel.lean`) against the fixed code.

## Fix

**Branch**: `fix-hashkv-stored-keep/2026-12-17` in upamanyus/etcd (pushed): 1caa77dfa test (fails), 3677461a6 fix
(on the fork's pin 319645612; fix (a) below, approved by coordinator-E on #92, 2026-12-17). With it,
`TestStoredCompactionHashMatchesFreshHash` passes, as do `go test ./storage/mvcc/...` (the fake index's
`TestStoreCompact` and `TestScheduleCompaction` answer the extra `Keep`) and tests/integration's
`TestPeriodicCheck*`, `TestCompactHashCheck*` and `TestV3HashKV`; a randomized check (two stores, one
lagging, 400 random histories of puts, deletes and compactions over three keys, every `HashByRev` pair at
the same revision and compaction revision compared) finds the bug without the fix and nothing with it.
**Base**: etcd-io/etcd@83327da60caa05f3cb88ee20d11f3068b8f0ad02 (the reproduction); the fork's 319645612 (the fix)

**PR draft**:

Title: mvcc: hash a compaction with the keep set HashKV uses at the same revisions

`scheduleCompaction(rev, prev)` stores a hash that filters the revisions at or below `prev` by
`kvindex.Compact(rev)`, while `hashByRev` at the same `(rev, prev)` filters by `Keep(rev)` (or
`Keep(prev)` when that is empty, #22515). `Compact`'s set holds the tombstone at `rev`, `Keep`'s does not,
so with no key live at `rev` the two hashes differ and the corruption checks compare them. This PR takes
`hashByRev`'s keep set before the index is compacted and hashes the compaction with it; the deletes still
use `Compact`'s set.

**If a reviewer asks**: (b), filtering everything at or below the compaction revision when `Keep(rev)` is
empty, would change the hash older releases compute after a compaction finishes, which #22515 kept.

## Notes

Found while stating `storedFresh.law` (`Proof/go_etcd_io/etcd/server/v3/storage/mvcc/HashModel.lean`,
branch `defrag-proof/2026-12-17`): the stored and the computed hash at the same `(rev, prev)` must be
equal for members to agree. Upstream was not searched beyond the linked threads (this session had no
GitHub API access): search before filing. An end-to-end test (a 3-member cluster with a follower held
between the delete and the compaction, then `PeriodicCheck` and `AlarmList`, as
`etcd-hashkv-compaction-no-live-key-false-corrupt`'s) is still to be written; the unit test calls the
store as `HashKV` and the checker do.
