---
upstream: known
checked: 2026-12-24
links:
  - etcd-io/etcd#22417 issue open: this bug
  - etcd-io/etcd#22507 pr open: a fix (reset Count to 0 when a cached key is deleted)
  - etcd-io/etcd#22585 pr open: another fix (clear leasing cache Count after key delete)
  - etcd-io/etcd#20704 issue closed: related, not this bug (our leasing report; does not list this)
blocks-proof: no
---
# clientv3/leasing: a cached Get of a deleted key returns Count 1 with no key-values

After a leasing client deletes a key that it has cached, its `Get` of the key returns no `Kvs` but
`Count` 1, until the key is evicted.

**Expected:** `Count` 0, as etcd answers: `Count` is "the number of keys within the range when
requested" (`rpc.proto`).

**Impact:** users of `client/v3/leasing` that test for a key with `resp.Count` (or
`WithCountOnly`, which the cache answers too) after deleting it with the same client.

**Reproduction:** `TestLeasingDeleteCachedCount` in
[`issues/leasing-delete-cached-count/leasing_delete_count_test.go`](leasing-delete-cached-count/leasing_delete_count_test.go),
copied into `tests/integration/clientv3/lease` at etcd-io/etcd@f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1 (2026-12-22), go1.27.3:

```
$ go test ./integration/clientv3/lease -run '^TestLeasingDeleteCachedCount$' -count=1
--- FAIL: TestLeasingDeleteCachedCount (0.16s)
        	Error:      	Not equal:
        	            	expected: 0
        	            	actual  : 1
        	Messages:   	expected the leasing KV's Count of the deleted key to be etcd's
FAIL
```

**Cause:** [`leaseCache.delete`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/client/v3/leasing/cache.go#L160-L165) sets the cached response's `Kvs` to nil and
its header, and leaves its `Count`. (`Update` sets `Count` when it adds a key-value.)

## Proof

no: no property a top-level test checks reads `Count`. The proof states the entry's record
(`entryExact`, `Proof/go_etcd_io/etcd/client/v3/leasing/InvLeaseExact.lean`) and leaves `Count` free
(`leasing_getCached_exact`).

## Fix

`li.response.Count = 0` beside `li.response.Kvs = nil`, as in the open pull requests.
