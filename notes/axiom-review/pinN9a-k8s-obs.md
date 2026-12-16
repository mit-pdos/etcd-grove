# #94 N9a: k8s observability packages pinned to `opaque` bodies (2026-12-15)

coordinator-E's rulings 7742304004 (class rules), 7742502006 (witnesses), 7742572960 (option (a)). Branch
`p2-pinN9a/2026-12-15`. Packages: `k8s.io/apiserver/pkg/storage/etcd3/metrics`, `k8s.io/klog/v2`,
`k8s.io/component-base/tracing`, `k8s.io/component-base/metrics`, `k8s.io/utils/trace` (project `k8s-apiserver`).
Go: apiserver the fork `upamanyus/kubernetes` `ef23adaea1b3` (the `replace` of `examples/k8s/etcd3/go.mod`),
component-base `cd2c1afd246a`, klog v2.140.0, k8s.io/utils `be93311217bd`, read from the module cache.

## What changed

- goose `trusted` (the five `Code/k8s_io/**.toml`): each function or method whose axiom named its table entry. The
  packages' `Assumptions` get `FuncUnfold X [] X.impl` / `MethodUnfold (ptr T) m T.m.impl` (`MethodUnfold Verbose`
  for klog's value receiver), `TrustedCode/k8s_io/...` gets `opaque X.impl : val` (three new TrustedCode files, with
  their empty `ManualProof` modules).
- `Proof/<pkg>/ImplOk.lean`: `X.implSpec impl` (the old spec with `impl` in place of the entry) and
  `axiom X.implOk : X.implSpec X.impl` (the old instance binders: `tracing.Start`'s `[context.Assumptions]`).
  The old `X.wp_proof : X.spec` are theorems from it. `ImplOkWitness.lean`: `X.implOk_witness`, `implSpec` of a model
  body, Lean's three axioms only, no hypotheses.
- No spec changed: every `X.spec` is as before, so no ledger entry and no caller edit. No returned type is pinned:
  `tracing.Start`'s `dyn` rows (the returned context's methods) are the dyn agent's (`p2-pindyn`), renamed
  `tracing.Start.wp_proof` -> `tracing.Start.implOk`; `etc/axiom-tok-allow.txt`'s `trunc` line renamed with it.
- Not in scope: `metrics.RecordDecodeError` (names-only, an axiom no result reaches: no pin row).

## Per axiom

| new axiom (old) | Go | witness model |
|---|---|---|
| `metrics.NewEtcdMetricsTracker.implOk` (`.wp_proof`) | etcd3/metrics/metrics.go:394-398 (370-378) | a fresh zero `EtcdMetricsTracker` (`Get` nil); the opaque `latencyTrackerOk` is a parameter `ok` of both tracker statements, read as `True` |
| `metrics.OperationLatencyTracker.Record.implOk` | metrics.go:380-386 | returns (`ok` as `True`) |
| `metrics.RecordEtcdBookmark.implOk` | metrics.go:260-263 | returns |
| `metrics.RecordEtcdEvent.implOk` | metrics.go:255-257 | returns |
| `metrics.RecordEtcdRequest.implOk` | metrics.go:217-223 | returns |
| `metrics.RecordListLatency.implOk` | metrics.go:246-252 | returns |
| `metrics.RecordStorageListMetrics.implOk` | metrics.go:297-299 | returns |
| `klog.Background.implOk` | contextual.go:177-185 | the zero `Logger` |
| `klog.Errorf.implOk` | klog.go:1641-1643 | returns, the slice and `argsOk` given back |
| `klog.Warningf.implOk` | klog.go:1605-1607 | as `Errorf` |
| `klog.Verbose.InfoS.implOk` | klog.go:1496-1500 | returns, the slice given back |
| `klog.Verbose.Infof.implOk` | klog.go:1480-1484 | as `Errorf` |
| `tracing.Start.implOk` | tracing/tracing.go:33-44 | the given context and a fresh zero `Span` (non-nil): the post's context facts are the pre's |
| `tracing.Span.AddEvent.implOk` | tracing.go:56-61 | returns |
| `tracing.Span.End.implOk` | tracing.go:64-69 | returns |
| `kmetrics.HistogramVec.WithContext.implOk` | metrics/histogram.go:264-269, 297-302, 277-294 | one axiom over three opaques: `WithContext`'s post `histCtxOk` names `(*HistogramVecWithContext).WithLabelValues` and `(*exemplarHistogramVec).Observe`, both trusted too; `implSpec wc wlv obs` states it with `histCtxOkOf wlv obs` (`histCtxOk_eq`: `histCtxOk` is `histCtxOkOf` of the two opaques under `MethodUnfold`). Models: `WithContext` returns its receiver, `WithLabelValues` nil, `Observe` returns |
| `trace.Trace.LogIfLong.implOk` | trace/trace.go:207-212 | returns |

Every witness produces the axiom's real post (no reading invented): the posts claim only termination, resources
given back, and (`Start`) the parent's context facts for the returned context, which a model returning the parent
has.

## Rows (expected; the lead regenerates the baselines on the integration branch)

pin rows removed: the 19 `unpinned` of the batch (7 etcd3 metrics, 5 klog, 3 tracing, 3 component-base metrics, 1
utils/trace); `dyn` rows renamed `.wp_proof` -> `.implOk` (klog `Errorf`, `Verbose.Infof`, `Warningf` `.Error`/`.String`:
`argsOk`'s `fmt` calls; `tracing.Start`'s 7, the dyn agent's). `etc/axiom-tok-allow.txt`: `trunc tracing.Start.wp_proof`
-> `.implOk`. 17 axioms renamed (`X.wp_proof` -> `X.implOk`), 19 new opaques, no spec changed.
