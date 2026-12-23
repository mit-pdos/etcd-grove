---
upstream: none
checked: 2026-12-23
links:
  - etcd-io/etcd#22397 issue open: stale cache entries for an open-ended range, a different case
  - etcd-io/etcd#21870 pr closed: concurrent refills during writes, a different case
blocks-proof: no
---

# The gRPC proxy can serve a partial transaction as a serializable range

On an empty store, run one transaction through the proxy. Put `a`, read
`[a,c)`, then put `b` in a nested transaction. A separate serializable
range through the proxy returns only `a`. The member went directly from
neither key at revision 1 to both keys at revision 2. The proxy reports
revision 2 for the partial result.

**Expected:** A serializable read can see an older revision. Here even the older revision
cannot explain the result. The [KV API guarantees](https://etcd.io/docs/v3.6/learning/api_guarantees/)
describe atomic operations and a single revision for a transaction. The
[gRPC proxy guide](https://etcd.io/docs/v3.6/op-guide/grpc_proxy/#abusive-clients-protection)
says that caching preserves consistency.

**Impact:** One client, one member and a bounded range suffice. There are no concurrent
requests or failures. A client asking for a serializable read can act on an
intermediate result that was never a committed state. A default read takes
the forwarding path.

**Reproduction:** Copy [the integration test](etcd-grpcproxy-txn-intermediate-range/txn_snapshot_test.go)
to `tests/integration/proxy/grpcproxy/` at
etcd-io/etcd@f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1 (2026-12-22).
From `tests/`, using Go 1.27.5 on linux/amd64, run

```
$ go test ./integration/proxy/grpcproxy -run '^(TestKVProxyRange|TestKVProxySerializableRangeAfterNestedTxn)$' -count=1 -v
--- PASS: TestKVProxyRange (0.25s)
    txn_snapshot_test.go:72:
        Messages: serializable range at revision 2 returned ["a"], which was never committed
--- FAIL: TestKVProxySerializableRangeAfterNestedTxn (0.21s)
```

**Cause:** The range inside the transaction correctly sees the first put.
[txnToCache](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/proxy/grpcproxy/kv.go#L98-L112)
caches its response for standalone serializable reads. It handles top-level
puts and deletes but skips the nested transaction that writes `b`.
[Range](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/proxy/grpcproxy/kv.go#L47-L57)
returns that entry without contacting a member.

## Proof

No. The current top-level workload does not use the proxy. A proxy extension
cannot give every serializable cache hit the semantics of a read at a
committed revision. The ordinary linearizable read bypasses this lookup.

## Fix

Skip cache insertion for ranges in transactions that can write, including
nested writes. Keep invalidation for writes and visit the selected nested
branches when invalidating.
