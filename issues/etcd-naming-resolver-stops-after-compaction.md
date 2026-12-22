---
upstream: none
checked: 2026-12-22
links:
blocks-proof: no
---

# client/v3/naming: the gRPC resolver silently stops updating after its revision is compacted

A gRPC client that resolves a service through etcd (`naming/resolver`) keeps the endpoints it last saw
forever if it was cut off from etcd while the revision it was watching from was compacted. When it
reconnects, the watch fails with `required revision has been compacted`; the resolver's goroutine exits
and tells gRPC nothing, so endpoints added or removed later are never seen, and no error is reported.

**Expected:** the resolver should list the endpoints again and go on watching, or at least report the
failure to gRPC, as [`resolver.ClientConn.ReportError`](https://pkg.go.dev/google.golang.org/grpc/resolver#ClientConn)
is for.

**Impact:** any gRPC client using etcd for service discovery on a cluster that compacts
(`--auto-compaction-retention`, or Kubernetes-style explicit compaction), after a disconnection longer
than the compaction interval during which the keyspace changed. It recovers only by dialing a new `grpc.ClientConn`.

**Reproduction:** `TestEtcdGrpcResolverCompactedWhileDisconnected` in
[`issues/etcd-naming-resolver-stops-after-compaction/resolver_compact_test.go`](etcd-naming-resolver-stops-after-compaction/resolver_compact_test.go),
copied into `tests/integration/clientv3/naming` at etcd-io/etcd@a859bf2eb4d58866d6f49ed07351cea9bfd41cc0 (2026-12-21):

```
$ go test ./integration/clientv3/naming -run TestEtcdGrpcResolverCompactedWhileDisconnected
    logger.go:146: WARN m0.client watch failed {"member": "m0", "target": "foo", "error": "etcdserver: mvcc: required revision has been compacted"}
--- FAIL: TestEtcdGrpcResolverCompactedWhileDisconnected (21.75s)
        	Error:      	Condition never satisfied
        	Messages:   	20s after reconnecting, the resolver has reported neither the new endpoint nor an error
```

The same test without the compaction passes.

**Cause:** `endpointManager.watch` logs a failed watch and returns, closing the update channel
([endpoints_impl.go](https://github.com/etcd-io/etcd/blob/a859bf2eb4d58866d6f49ed07351cea9bfd41cc0/client/v3/naming/endpoints/endpoints_impl.go)); `resolver.watch` returns when that channel closes
([resolver.go](https://github.com/etcd-io/etcd/blob/a859bf2eb4d58866d6f49ed07351cea9bfd41cc0/client/v3/naming/resolver/resolver.go)), without `ReportError` and without opening a new watch channel.
The initial read is serializable, so a watch opened through a lagging member can fail the same way.

## Proof

no: the `naming` workload of `etcd_robust` ends unchecked when its watch channel closes, and checks no
liveness of the resolver.

## Fix

No branch yet. When the channel closes and its context is not done, `resolver.watch` could open a new
watch channel (whose first update is the current endpoints, replacing the old map) with a backoff.
