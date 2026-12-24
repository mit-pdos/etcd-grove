---
upstream: none
checked: 2026-12-24
links:
  - etcd-io/etcd#20704 issue closed: related, not this bug (our leasing report, closed by the stale bot; does not list this)
blocks-proof: yes
---
# clientv3/leasing: a Put or Delete whose response is lost is sent again, and applied more than once

When the response of a `Put` or `Delete` of a cached key is lost (the server applied it, the client gets
`Unavailable`), the leasing KV sends the write again instead of returning the error, and reports success.
The write is applied more than once, and an earlier copy still in flight can also land after later writes
and undo them.

**Expected:** a write whose outcome is unknown should be returned to the caller as an error, as the etcd
client does: it retries a write only when it knows the write was not sent
([retry policy](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/client/v3/retry.go)).

**Impact:** every user of `client/v3/leasing` that writes keys it has read, on a connection that breaks
during a write (a member restart, a network cut). Versions and watch events show the extra writes.

**Reproduction:** `TestLeasingPutLostResponseOnce` in
[`issues/leasing-put-retried-after-error/leasing_put_retried_test.go`](leasing-put-retried-after-error/leasing_put_retried_test.go),
copied into `tests/integration/clientv3/lease` at etcd-io/etcd@f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1 (2026-12-22), go1.27.5 (the leasing KV's client `KV` is wrapped to lose one transaction's response):

```
$ go test ./integration/clientv3/lease -run '^TestLeasingPutLostResponseOnce$' -count=1
--- FAIL: TestLeasingPutLostResponseOnce (0.18s)
    leasing_put_retried_test.go:55: Put returned <nil>
        	Error:      	Not equal:
        	            	expected: 2
        	            	actual  : 4
        	Messages:   	expected the Put applied once
FAIL
```

**Cause:** [`put`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/client/v3/leasing/kv.go#L236-L263) and [`delete`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/client/v3/leasing/kv.go#L380-L411) call `revoke` with the same
operation `if err != nil || wc == nil`, so an error of the first commit leads to a second one. (One of the
extra writes here is `leasing-modify-uncached-once`'s: the error evicted the key, so the retry takes the
uncached path, which commits twice.)

## Proof

yes: a write that returned success can take effect again after a later one. The leasing workload proposed
for `examples/etcd/dist/client` makes the owner's writes by transactions, which are sent once; the verified
fork carries no fix.

## Fix

Return `tryModifyOp`'s error; call `revoke` only when the guard failed. No branch yet.
