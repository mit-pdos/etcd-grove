---
upstream: none
checked: 2026-12-12
links: []
blocks-proof: no
---

# mvcc: the background compaction deletes and commits outside any raft entry, under a later entry's consistent index

The physical compaction (`scheduleCompaction`, run by the store's FIFO scheduler after a `Compaction` entry is applied)
takes the backend's batch lock with `LockOutsideApply`, deletes compacted revisions from the `key` bucket in batches,
and force-commits after each batch; the last batch records `finishedCompactRev` in `meta`. Each commit stores whatever
consistent index the apply loop has reached, so a crash can leave a database with some revisions deleted, a consistent
index past the compaction's entry, and `finishedCompactRev` below `scheduledCompactRev`.

**Why not an issue:** the state is recovered: the compaction's entry stored `scheduledCompactRev` in its own apply
(`mvcc/store.go:39,47`, force-committed, `kvstore.go:213,216`), and the store's restore resumes any compaction whose
finished revision is below it (`kvstore.go:330-342`, `:389-412` at etcd-io/etcd@8b012706e4ed, the fork pin); the deletes
are of revisions below the compaction revision that are not the latest of their key (`keep`,
`kvstore_compaction.go:56-71`), so a resumed pass deletes the same set. No reader of the KV at or above the compaction
revision sees a difference. By code reading.

## Proof

no: the writes are outside the rest buckets (`key`, and `meta`'s `finishedCompactRev`), which the batch lock's rest-bucket
invariant does not read (`restImg_congr`, `restImg_insert_other`, `Proof/go_etcd_io/etcd/server/v3/etcdserver/SrvPr.lean`):
the compaction's `Unlock` keeps it with no counter raise. The KV side's compaction state is the mvcc invariant's.

## Notes

- Not checked: the compaction's hash (`kvHasher`, `hash.go:50-90`) covers the revisions it deletes in
  `(prevCompactRev, compactRev]`; a pass resumed after a crash no longer sees the ones an earlier batch deleted, so the
  hash it records may differ from a peer's for the same compaction revision (the compaction hash check, off by default).
