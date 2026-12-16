/-
Trusted code for `k8s.io/apiserver/pkg/storage/etcd3/metrics`, in namespace `k8s_io.apiserver.pkg.storage.etcd3.metrics` like the generated package (`Code/k8s_io/apiserver/pkg/storage/etcd3/metrics.toml`):
the names-only functions and methods its axioms speak of, `opaque` (etcd-grove#94 N9a).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace k8s_io.apiserver.pkg.storage.etcd3.metrics

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-! ### The names-only functions and methods the axioms speak of (etcd-grove#94 N9a, 2026-12-15)

Each is goose `trusted`: an `opaque` body, the same in every semantics instance, to which the package's
`Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). **Not models**: an `opaque` body, not a
model; the claim made about each is its trust-boundary axiom `X.implOk` (`Proof/k8s_io/apiserver/pkg/storage/etcd3/metrics/ImplOk.lean`). -/

/-- apiserver fork `upamanyus/kubernetes` `ef23adaea1b3` (the `replace` of `examples/k8s/etcd3/go.mod`), `pkg/storage/etcd3/metrics/metrics.go`:394-398 `func NewEtcdMetricsTracker(groupResource schema.GroupResource) *EtcdMetricsTracker`: `&EtcdMetricsTracker{Get: NewOperationLatencyTracker("get", groupResource)}`, the tracker (`metrics.go:370-378`) holding `etcdRequestLatency`'s and `etcdRequestCounts`' `WithLabelValues(verb, group, resource)`. Claim: `NewEtcdMetricsTracker.implOk`. -/
opaque NewEtcdMetricsTracker.impl [GooseExts] [GoGlobalContext] : val

/-- apiserver fork `upamanyus/kubernetes` `ef23adaea1b3` (the `replace` of `examples/k8s/etcd3/go.mod`), `pkg/storage/etcd3/metrics/metrics.go`:380-386 `func (t *OperationLatencyTracker) Record(err error, startTime time.Time)`: `t.latency.Observe(sinceInSeconds(startTime))`, `t.requests.Inc()`, and on a non-nil `err` `etcdRequestErrorCounts.WithLabelValues(..., errorReason(err)).Inc()`. Claim: `OperationLatencyTracker.Record.implOk`. -/
opaque OperationLatencyTracker.Record.impl [GooseExts] [GoGlobalContext] : val

/-- apiserver fork `upamanyus/kubernetes` `ef23adaea1b3` (the `replace` of `examples/k8s/etcd3/go.mod`), `pkg/storage/etcd3/metrics/metrics.go`:260-263 `func RecordEtcdBookmark(groupResource schema.GroupResource)`: `etcdBookmarkCounts` and `etcdBookmarkTotal` `.WithLabelValues(group, resource).Inc()`. Claim: `RecordEtcdBookmark.implOk`. -/
opaque RecordEtcdBookmark.impl [GooseExts] [GoGlobalContext] : val

/-- apiserver fork `upamanyus/kubernetes` `ef23adaea1b3` (the `replace` of `examples/k8s/etcd3/go.mod`), `pkg/storage/etcd3/metrics/metrics.go`:255-257 `func RecordEtcdEvent(groupResource schema.GroupResource)`: `etcdEventsReceivedCounts.WithLabelValues(group, resource).Inc()`. Claim: `RecordEtcdEvent.implOk`. -/
opaque RecordEtcdEvent.impl [GooseExts] [GoGlobalContext] : val

/-- apiserver fork `upamanyus/kubernetes` `ef23adaea1b3` (the `replace` of `examples/k8s/etcd3/go.mod`), `pkg/storage/etcd3/metrics/metrics.go`:217-223 `func RecordEtcdRequest(verb string, groupResource schema.GroupResource, err error, startTime time.Time)`: the latency observed and the request counted at `(verb, group, resource)`, and on a non-nil `err` the error counted with `errorReason(err)`. Claim: `RecordEtcdRequest.implOk`. -/
opaque RecordEtcdRequest.impl [GooseExts] [GoGlobalContext] : val

/-- apiserver fork `upamanyus/kubernetes` `ef23adaea1b3` (the `replace` of `examples/k8s/etcd3/go.mod`), `pkg/storage/etcd3/metrics/metrics.go`:246-252 `func RecordListLatency(groupResource schema.GroupResource, streamed bool, startTime time.Time)`: `listLatency.WithLabelValues(streamed, group, resource).Observe(sinceInSeconds(startTime))`. Claim: `RecordListLatency.implOk`. -/
opaque RecordListLatency.impl [GooseExts] [GoGlobalContext] : val

/-- apiserver fork `upamanyus/kubernetes` `ef23adaea1b3` (the `replace` of `examples/k8s/etcd3/go.mod`), `pkg/storage/etcd3/metrics/metrics.go`:297-299 `func RecordStorageListMetrics(groupResource schema.GroupResource, index string, numFetched, numEvald, numReturned int)`: `storagemetrics.RecordStorageListMetrics(groupResource, StorageBackendEtcd, index, ...)`. Claim: `RecordStorageListMetrics.implOk`. -/
opaque RecordStorageListMetrics.impl [GooseExts] [GoGlobalContext] : val

end code
end

end k8s_io.apiserver.pkg.storage.etcd3.metrics

end Perennial
