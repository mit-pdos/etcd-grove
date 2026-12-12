---
upstream: none
checked: 2026-12-08
links: []
blocks-proof: no
---

# lease: a crash can apply half of a lease checkpoint batch, resetting the other leases' remaining TTL after restart

With lease checkpointing on (`--feature-gates=LeaseCheckpoint=true`, persisted by default at cluster
version 3.6 and later), one raft entry checkpoints a batch of leases (up to 1000). A member that crashes
while applying that entry can restart with the entry recorded as applied but only some of the leases
checkpointed: the others come back with their full TTL, as if never checkpointed. The restarted member
never re-applies the entry.

**Expected:** a member should apply a raft entry atomically with the consistent index it records for it
(as the backend's consistent-index mechanism is meant to ensure), so that after a restart every lease in an
applied checkpoint entry keeps its checkpointed remaining TTL, which is what persisted checkpointing is for
(a TTL that does not reset on restart or leader change).

**Impact:** clusters with the alpha `LeaseCheckpoint` feature gate on (default off). A lease lives
longer than it should, by up to one checkpoint interval (5 minutes); no key is lost early. The member's
lease bucket also differs from the other members'. Reaching the bad state needs a backend commit between
two leases of one batch and a crash before the next commit: the test forces the commit with
`--backend-batch-limit=1`; with the defaults, by code reading, the 100 ms batch-interval commit or the
10000-write batch limit can land there, more likely the larger the batch.

**Reproduction:** `TestLeaseCheckpointSplitEntry` in
[`leasecp_test.go`](etcd-lease-checkpoint-entry-half-applied/leasecp_test.go) (with
`helpers_test.go`, `sig_test.go`), copied into `tests/restlaw` at
etcd-io/etcd@948fbeb5d483a3ec6d664658ee88adf18665bb89 (main, 2026-12-08), go1.27.1, run against an
etcd binary built from that commit with gofail enabled (`ETCD_BIN=... RESTLAW_SLOW=1`; about 5
minutes, the checkpoint interval). It grants two leases with TTL 900s, waits for their checkpoint (one
entry, both at 600s), and panics through gofail `afterCommit` right after the first lease's commit.
At main:

```
$ ETCD_BIN=../bin/etcd RESTLAW_SLOW=1 go test ./restlaw -run TestLeaseCheckpointSplitEntry
    leasecp_test.go:120: crash state: ci=9
    leasecp_test.go:122:   lease 792a2569a9e7504: TTL=900 RemainingTTL=600
    leasecp_test.go:122:   lease 792a2569a9e7506: TTL=900 RemainingTTL=0
    leasecp_test.go:147: after restart: lease 792a2569a9e7504 TTL=598 granted=900
    leasecp_test.go:147: after restart: lease 792a2569a9e7506 TTL=898 granted=900
    leasecp_test.go:159: lease 792a2569a9e7506 lost the checkpoint of applied entry 9: remaining TTL reset to the full 900s
--- FAIL: TestLeaseCheckpointSplitEntry (307.86s)
```
The WAL entry at index 9 is one `lease_checkpoint` holding both leases at `remaining_TTL:600`. The
fork pin 18ab647b0 gives the same result.

**Cause:** `applierV3backend.LeaseCheckpoint` calls `lessor.Checkpoint` once per lease
([`apply/backend.go#L99-L107`](https://github.com/etcd-io/etcd/blob/948fbeb5d483a3ec6d664658ee88adf18665bb89/server/etcdserver/apply/backend.go#L99-L107)), each persisting in a
lock section of its own (`Lease.persistTo`,
[`lease.go#L55-L61`](https://github.com/etcd-io/etcd/blob/948fbeb5d483a3ec6d664658ee88adf18665bb89/server/lease/lease.go#L55-L61)). Each `LockInsideApply` moves the consistent
index to the entry being applied, so any commit after the first section stores the entry's index
([`batch_tx.go#L355`](https://github.com/etcd-io/etcd/blob/948fbeb5d483a3ec6d664658ee88adf18665bb89/server/storage/backend/batch_tx.go#L355),
[`backend.go#L469-L474`](https://github.com/etcd-io/etcd/blob/948fbeb5d483a3ec6d664658ee88adf18665bb89/server/storage/backend/backend.go#L469-L474)). On restart the apply loop
skips entries at or below that index.

## Proof

no: needs the `LeaseCheckpoint` feature gate, which the verified deployments do not enable; but it
falsifies the rest-bucket law's exact-bytes claim for the `lease` bucket wherever checkpoints are
applied (it is the only applied entry found whose rest writes span two lock sections).

## Fix

Persist all of an entry's checkpoints in one lock section (a `lessor.CheckpointBatch` taking the
whole request, one `LockInsideApply` around the puts).

## Notes

- Duplicate, older record: `nonissues/etcd-apply-lease-checkpoint-sections.md` (2026-11-01; a unit test through
  `newApplierV3Backend` with the post-lock hook and a batch limit of 1, and a fix branch
  `fix/etcd-apply-lease-checkpoint-sections`, upamanyus/etcd, never filed), superseded by this file.
