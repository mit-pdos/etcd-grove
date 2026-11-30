---
upstream: none
checked: 2026-11-29
links: []
blocks-proof: no
---
# raft: doc.go and the README give different orders for persisting a `Ready`

The package documentation's step 1 lists the writes `HardState` first
([doc.go](https://github.com/etcd-io/raft/blob/b867cf13f6bc0dae21204302df97bc2355c3af55/doc.go#L75-L77):
"Write HardState, Entries, and Snapshot to persistent storage if they are not empty"), while the
README's step 1 prescribes an order with the entries first
([README.md](https://github.com/etcd-io/raft/blob/b867cf13f6bc0dae21204302df97bc2355c3af55/README.md?plain=1#L116):
"Write Entries, HardState and Snapshot to persistent storage in order, i.e. Entries first, then
HardState and Snapshot if they are not empty"). An application writing the three separately cannot
tell from the two which order raft relies on. Same text at `main` (ae830f4a15a0).

**Why not an issue:** documentation only, no code bug: the two documents disagree on the order and
neither says what a crash between the writes may leave. Which order is crash-safe is
[`issues/raft-readme-snapshot-order-uncommitted-apply.md`](../issues/raft-readme-snapshot-order-uncommitted-apply.md)'s
subject: both orders put the `HardState` before the snapshot, which it shows unsafe; etcd writes
the snapshot first.

## Proof

no: documentation; the verified drivers use etcd's order.

## Notes

A fix to the README's order (the issue above) should change doc.go's step 1 to the same text.
