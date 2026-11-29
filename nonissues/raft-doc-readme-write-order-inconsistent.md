---
upstream: none
checked: 2026-11-29
links:
blocks-proof: no
---
# raft: `doc.go` and the README give different orders for persisting a Ready

The package documentation ([`doc.go`](https://github.com/etcd-io/raft/blob/ae830f4a15a0bdb5f59bb7988e50663e92cc028f/doc.go#L75-L77), "Usage" step 1) says "Write HardState,
Entries, and Snapshot to persistent storage"; the README ([step 1](https://github.com/etcd-io/raft/blob/ae830f4a15a0bdb5f59bb7988e50663e92cc028f/README.md#L117)) says "Write
Entries, HardState and Snapshot to persistent storage in order, i.e. Entries first, then HardState
and Snapshot". Neither puts the snapshot first, which etcd does. Writing the HardState before the
entries or the snapshot can make a restart panic: a follower that was sent a snapshot has a
HardState whose commit is above its stored log until the snapshot is written, and `loadState`
panics on a commit above the last index. The test of
[issues/raft-readme-snapshot-write-order.md](../issues/raft-readme-snapshot-write-order.md) shows
it for the README's order; `doc.go`'s order (HardState first) has the same window, longer.

**Why not an issue:** documentation only: the two texts disagree and neither is a guarantee raft
makes (raft states no crash-consistency contract for the order of the writes); the bad outcome
itself is the issue linked above.

## Proof

no: the proof takes the storage's contents at a restart as a premise and the verified driver writes
the order etcd uses.

## Notes

At etcd-io/raft@ae830f4a15a0bdb5f59bb7988e50663e92cc028f (2026-11-19). The fix is one order in both texts (snapshot, entries, HardState).
