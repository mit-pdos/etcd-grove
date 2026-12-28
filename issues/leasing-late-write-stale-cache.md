---
upstream: none
checked: 2026-12-24
links:
  - etcd-io/etcd#20704 issue closed: related, not this bug (our leasing report, closed by the stale bot; does not list this)
blocks-proof: yes
---
# clientv3/leasing: a write that times out and commits later leaves the writer serving the old value

When a leasing KV writes a key it holds, the write times out, and etcd commits it only later, the
leasing KV can have cached the key again in between. It then keeps returning the value from before
the write, while etcd and every other client have the new one, until another client writes the key
or the session ends.

**Expected:** once the late write has committed, the leasing KV should return the value etcd has, as
the package "serves linearizable reads from a local cache"
([doc](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/client/v3/leasing/doc.go#L15-L18)).

**Impact:** users of `client/v3/leasing` whose write fails with an unknown outcome (a timeout, a lost
connection) and commits more than 2 seconds later (a slow leader, a cut-off member that forwards its
proposal after the network heals), if they read the key in between. No error is reported.

**Reproduction:** `TestLeasingLateWriteStaleCache` in
[`issues/leasing-late-write-stale-cache/leasing_late_write_test.go`](leasing-late-write-stale-cache/leasing_late_write_test.go),
copied into `tests/integration/clientv3/lease` at etcd-io/etcd@f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1 (2026-12-22), go1.27.5 (the leasing KV's client `KV` is wrapped to send one transaction late, after its caller's
timeout):

```
$ go test ./integration/clientv3/lease -run '^TestLeasingLateWriteStaleCache$' -count=1
--- FAIL: TestLeasingLateWriteStaleCache (2.80s)
        	Error:      	Not equal:
        	            	expected: "v2"
        	            	actual  : "v1"
        	Messages:   	expected the leasing KV to return etcd's value
FAIL
```

**Cause:** on an error, [`serverTxn`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/client/v3/leasing/txn.go#L191) and
[`tryModifyOp`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/client/v3/leasing/kv.go#L218-L234) evict the key from the cache but keep its leasing key. After the
[2s back-off](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/client/v3/leasing/cache.go#L28) `Get` acquires the key again; the leasing key is still this client's, so
[`acquire`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/client/v3/leasing/kv.go#L265-L299) succeeds without changing it. The late write's guard compares the
leasing key's create revision, which has not changed, so the write commits and the new entry is not
updated.

## Proof

yes: a workload that reads a key after its owner's write failed can see the old value. The leasing
workload proposed for `examples/etcd/dist/client` ends a round at the owner's first failed write; the
verified fork carries no fix.

## Fix

Give up the leasing key when a guarded write fails with an unknown outcome (delete it, as `rescind`
does): the late write's guard, or the next acquisition's new create revision, then tells the two
apart. No branch yet.
