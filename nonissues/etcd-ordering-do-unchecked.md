---
upstream: none
checked: 2026-12-21
links:
  - etcd-io/etcd#22086 issue open: the ordering wrapper's retry reissues a write transaction (different finding, same wrapper)
  - etcd-io/etcd#9192 issue closed: stabilizing the proxy's experimental serializable ordering (stale; does not mention this)
blocks-proof: no
---

# ordering: the ordering wrapper checks only `Get` and `Txn`'s `Commit`; `Do` goes unchecked, so the gRPC proxy's `--experimental-serializable-ordering` checks no proxied request

`client/v3/ordering`'s documentation says that once `cli.KV = ordering.NewKV(cli.KV, vf)`, "calls
using 'cli' will reject order violations with an error" (`client/v3/ordering/doc.go:38-40`). But
`kvOrdering` embeds the wrapped `clientv3.KV` and overrides only `Get`, `GetStream` and `Txn`
(`client/v3/ordering/kv.go:30-35,55,82,86`): `Do`, `Put`, `Delete` and `Compact` are the inner KV's,
with no revision check and no update of `prevRev`. So `cli.Do(ctx, clientv3.OpGet(k,
clientv3.WithSerializable()))`, the stale read the package exists to catch (`doc.go:20-24`), is
returned unchecked. The same holds for any wrapper stacked over it that reads through `Do`: the
namespace wrapper calls its inner KV's `Do` for every `Get`, `Put` and `Delete`
(`client/v3/namespace/kv.go:44,61,79,92`), so `namespace.NewKV(ordering.NewKV(kv, vf), p)` checks
transactions only; the leasing KV's reads use `lkv.kv.Do` (`client/v3/leasing/kv.go:312,328`).

Its one in-tree user is affected: the gRPC proxy's `--experimental-serializable-ordering` ("Ensure
serializable reads have monotonically increasing store revisions across endpoints",
`server/etcdmain/grpc_proxy.go:178`) sets `client.KV = ordering.NewKV(client.KV, vf)`
(`grpc_proxy.go:468-469`), but the proxy's KV server answers `Range`, `Put`, `DeleteRange` and `Txn`
with `p.kv.Do` (`server/proxy/grpcproxy/kv.go:39,62,86,94,116`). Only the proxy's start-up `Get`
(`grpc_proxy.go:472`) is checked; a proxied serializable range that a lagging member answers is
returned whatever its revision.

**Why not an issue:** found by code reading (2026-12-21, etcd-grove's #101 item 8, choosing the
stacking order of etcd_safe's kv workload), with no failing test. It is a candidate for `issues/`: a
test would run the proxy with the flag over two endpoints, one partitioned and behind, and show a
proxied serializable range returning a revision below one the proxy already returned. A write's reply
cannot go back in revision on a correct cluster, so only serializable reads (and serializable
read-only transactions) are missed.

**How:** `kvOrdering` has no `Do` method (`client/v3/ordering/kv.go:41-96`); Go promotes the embedded
field's.

## Proof

no: etcd_safe's kv workload stacks the ordering wrapper outside the namespace wrapper
(`examples/etcd/dist/kvremote`'s `Ordered`), so its `Get` and `Commit` reach the check, and its reads
are linearizable.
