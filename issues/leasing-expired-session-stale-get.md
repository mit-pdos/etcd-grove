---
upstream: reported
checked: 2026-12-24
links:
  - etcd-io/etcd#19091 issue closed: this bug (our report); closed by the stale bot
  - etcd-io/etcd#19092 pr closed: our fix, closed unmerged
  - etcd-io/etcd#20704 issue closed: related, not this bug (our leasing report, closed by the stale bot; does not list this)
blocks-proof: yes
---
# clientv3/leasing: a cached Get returns a stale value after the session lease has expired

When the session lease of a leasing KV expires on etcd before the client notices (its keep-alives are cut off
or late), other clients can write the keys it held, and its `Get`s keep returning the old values from the
cache until the client learns that the session is gone.

**Reproduction:** `TestLeasingExpiredSessionStaleGet` in
[`issues/leasing-expired-session-stale-get/leasing_expired_session_test.go`](leasing-expired-session-stale-get/leasing_expired_session_test.go),
copied into `tests/integration/clientv3/lease` at etcd-io/etcd@f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1 (2026-12-22), go1.27.5 (the session lease is revoked by another client, as when it expires):

```
$ go test ./integration/clientv3/lease -run '^TestLeasingExpiredSessionStaleGet$' -count=1
--- FAIL: TestLeasingExpiredSessionStaleGet (0.28s)
        	Error:      	Not equal:
        	            	expected: "v2"
        	            	actual  : "v1"
        	Messages:   	expected the value the completed Put wrote
FAIL
```

## Proof

yes: cached reads are not linearizable for a workload whose session may expire. The leasing workload proposed
for `examples/etcd/dist/client` checks a reply only if the leasing key has existed since the reply's revision;
the verified fork carries no fix.
