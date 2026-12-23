---
upstream: known
checked: 2026-11-01
links:
  - etcd-io/etcd#16380 issue closed: same bug (put in an earlier nested txn vs delete in a later sibling passes; reversed order rejected); confirmed by ahrtr, closed not planned (stale) in 2025
  - etcd-io/etcd#16395 pr closed: fix for #16380, never merged; ahrtr found its pairwise check too costly and asked for the expected semantics first
  - etcd-io/etcd#22395 pr open: related, not this bug (checkIntervals and from-key deletes)
blocks-proof: yes
---

# etcdserver: a txn may put a key in one nested txn and delete it in a later sibling, though it may not modify a key twice

`Txn` rejects a transaction that modifies one key twice ("duplicate key given in txn request"),
including a delete in one nested transaction and a put in a later one, but accepts the same two
operations in the other order: `Then(OpTxn(nil, [Put(k)], nil), OpTxn(nil, [Delete(k)], nil))`
succeeds and writes a put and a delete of `k` in one revision, so watchers see a put event whose
value never was the key's value at that revision. A compaction at that revision then keeps only the
delete, so a watch from the compaction revision (where a client re-watches from after
`ErrCompacted`) misses the put event it reported before the compaction.

**Reproduction:** `TestTxnSiblingPutThenDelete` in
[`issues/etcd-txn-check-intervals-sibling/txn_sibling_put_delete_test.go`](etcd-txn-check-intervals-sibling/txn_sibling_put_delete_test.go),
copied (as `zz_txn_sibling_put_delete_test.go`) into `tests/integration/clientv3` at
etcd-io/etcd@1573d59416efa220421c451f5266b24a5d8374ef (2026-10-28), go1.27.3; the flat txn and the
reversed order are rejected, the last case is not:

```
$ (cd tests && go test ./integration/clientv3 -run '^TestTxnSiblingPutThenDelete$' -count=1)
    zz_txn_sibling_put_delete_test.go:48:
        	Error:      	Expected error with "etcdserver: duplicate key given in txn request" in chain but got nil.
        	Test:       	TestTxnSiblingPutThenDelete
        	Messages:   	txn(put), txn(delete)
FAIL
```

The watch consequence: `TestWatchFromCompactRevAfterSiblingPutDelete` in
[`issues/etcd-txn-check-intervals-sibling/watch_after_compact_test.go`](etcd-txn-check-intervals-sibling/watch_after_compact_test.go),
copied (as `zz_watch_after_compact_test.go`) into `tests/integration/clientv3` at
etcd-io/etcd@a2e3642bcd2cca3a802503cdb09f64a3dc15cdf5 (2026-11-02), go1.27.3 (event types: 0 `PUT`,
1 `DELETE`):

```
$ (cd tests && go test ./integration/clientv3 -run '^TestWatchFromCompactRevAfterSiblingPutDelete$' -count=1)
    zz_watch_after_compact_test.go:66:
        	Error:      	Not equal:
        	            	expected: []mvccpb.Event_EventType{0, 1}
        	            	actual  : []mvccpb.Event_EventType{1}
        	Messages:   	events of revision 3 for a watch from it, before and after compacting at it
FAIL
```

## Proof

yes: the proof needed the fork fix a86c6b486 (branch `goose-lean-kvfixes/2026-12-05` of upamanyus/etcd, on d60ae0595; etc/goose.py's etcd pin since 2026-12-05): a reverse pass of `checkIntervals` over the level's nested transactions checks each one's puts against the deletes of the ones after it. The fork's fix is ours, not #16395's pairwise check (never merged): linear in the operations. Before the fix, the proof sidestepped the bug: what `checkIntervals` gives the transaction's run (each key written at most once per revision,
`v3rpc.check_gives_nodup`, `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/CheckNodup.lean`)
needed the premise `ReqOp.siblingSafeL`, which etcd did not enforce, and the client's watch was verified
under it; both hold without it since 2026-12-23 (`srvNoDupKeys`, `Proof/go_etcd_io/etcd/client/v3/InvWatch.lean`).

## Fix

**Branch**: `txn-check-intervals-investigate` in `~/etcd-fixes/txn-check-intervals-investigate` (upamanyus/etcd, not pushed): fc6254021 test and fix
**Base**: etcd-io/etcd@3aaab3479b6c4f5fe1b2b8f33437093c2caae88a

**In the goosed fork**: a86c6b486 (`goose-lean-kvfixes/2026-12-05`, on d60ae0595, 2026-12-05; approved by the user, #84 7445988085), the same reverse pass as fc6254021 written afresh on the fork (a `nestedIntervals` record per nested txn). With it, `TestTxnSiblingPutThenDelete` passes and `TestWatchFromCompactRevAfterSiblingPutDelete` fails earlier, at the txn it needs, now rejected with `ErrDuplicateKey`. The watch consequence is not a separate bug: it needs one revision that puts and deletes the same key, and at the fork's fix no request makes one. `checkIntervals` now refuses every such pair: a flat pair, a nested txn's put against the deletes of its level, of earlier siblings or (the fix) of later ones, a level's put against any nested delete, and the reverse orders. Then and else branches stay exempt, but only one of them runs. A lease revoke deletes only. Split into two txns, the put and the delete get two revisions, and a watch from either revision sees the same events before and after compacting there (checked at a86c6b486: the test with the txn split in two passes, events `[PUT DELETE]` from the put's revision and `[DELETE]` from the delete's, before and after). So the watch test stays as the evidence of this bug's consequence at the upstream commit; at the fork's fix its shape is unreachable (2026-12-05, #84 7446384652).

A reverse pass over the level's nested transactions checks each one's puts against the deletes of
the transactions after it (the forward pass already checks the earlier ones), never against its own
else branch: linear in the operations, answering #16395's cost objection (+25 lines in `key.go`;
`siblings` benchmark +32%, only for two or more nested txns at one level).

## Notes

Low impact for reads: a read at that revision sees the delete, and the reverse order, which does
corrupt compaction (`etcd-compaction-delete-then-put`), is rejected. Not harmless to watches,
though (2026-11-01, found by this repository's review of watches across a compaction,
`notes/watch-compaction-plan.md`): `keyIndex.doCompact` keeps one revision of the key at or below the
compaction revision, the tombstone, and `scheduleCompaction` deletes the put's backend key, so a
watch from that revision gets the `DELETE` alone. The root cause is the same (a revision with two
changes of one key), and the cheap fix removes both. With the watch consequence, a follow-up comment
on #16380 has more to say than the cost argument.

A further consequence (2026-11-17, auth-lease S4 item 7b): with a nested put and a later sibling's delete of the same
key carrying a lease, the apply attaches the key to the lease and then detaches it within one entry, so a concurrent
lessor reader (`LeaseTimeToLive` with keys) can see the item transiently, at no revision; the proof's write permit
excludes it (`txn.txnKeysNodup` in `txnPermit`/`txnPermitOn`, from `v3rpc.txnKeysNodup_of_check`).
