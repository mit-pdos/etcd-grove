---
upstream: none
checked: 2026-12-24
links:
  - etcd-io/etcd#20704 issue closed: related, not this bug (our leasing report, closed by the stale bot; does not list this)
  - etcd-io/etcd#19091 issue closed: related, not this bug (our report: stale cached Get after the session lease expires; here the session stays alive)
blocks-proof: yes
---
# clientv3/leasing: a key acquired again while its release is still in flight is served stale for the rest of the session

When another client asks for a key, the owner evicts it from its cache and then deletes its leasing
key. If that delete takes more than 2 seconds, a `Get` by the owner in the meantime caches the key
again; the delete then commits, the other client writes the key, and the owner keeps returning the old
value for the rest of its session, although its session is alive.

**Expected:** after another leasing client's `Put` returns, the owner should not return the old value:
"the owner relinquishes its exclusive access, permitting the writer to modify the key"
([doc](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/client/v3/leasing/doc.go#L36-L37)).

**Impact:** users of `client/v3/leasing` with two or more leasing clients on a prefix, when the owner's
connection is slow or cut for more than 2 seconds just as it releases a key it reads often. The stale
value is not bounded in time and no error is reported.

**Reproduction:** `TestLeasingRescindAfterReacquire` in
[`issues/leasing-rescind-after-reacquire/leasing_rescind_reacquire_test.go`](leasing-rescind-after-reacquire/leasing_rescind_reacquire_test.go),
copied into `tests/integration/clientv3/lease` at etcd-io/etcd@f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1 (2026-12-22), go1.27.5 (the owner's client `KV` is wrapped to hold its delete of the leasing key for 2.5s):

```
$ go test ./integration/clientv3/lease -run '^TestLeasingRescindAfterReacquire$' -count=1
--- FAIL: TestLeasingRescindAfterReacquire (7.75s)
        	Error:      	Condition never satisfied
        	Messages:   	expected the leasing KV to return the value the completed Put wrote
FAIL
```

**Cause:** [`rescind`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/client/v3/leasing/kv.go#L191-L202) evicts the entry, then deletes the leasing key, retrying until
it succeeds. Only the [2s back-off](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/client/v3/leasing/cache.go#L28) keeps `Get` from acquiring the key in between: after
it, [`acquire`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/client/v3/leasing/kv.go#L265-L299) finds the leasing key still under its own lease and reports success. The
delete's guard (`CreateRevision < rev`) still holds, so it removes the leasing key under the new entry,
and [`monitorLease`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/client/v3/leasing/kv.go#L159-L188) ignores the delete event.

## Proof

yes: a check that the owner sees another client's completed `Put` while its session is alive would fail.
The leasing workload proposed for `examples/etcd/dist/client` checks a reply only while the leasing key
is still there; the verified fork carries no fix.

## Fix

`acquire`'s already-owner path should not count a leasing key whose value is `"REVOKE"` as acquired, and
`monitorLease` should evict the entry when it sees the leasing key deleted. No branch yet.
