# pinA prom: shared interpretations of `vecLabels`, `histogramOk`, `latencyTrackerOk` (#94, 2026-12-16)

Batch A of the pin gate (option (a), coordinator-E #94 7761141087, 7763783123; rule G-6): the witnesses
of the prometheus and etcd3-metrics trust-boundary axioms read three sealed opaque `Prop`s as `True`,
which the val-only witness rule rejects (`pinS-gate2.md`, 11 rows). Each opaque now has a shared
interpretation `c.interp` (same binders and type as `c`), defined with its meaning and the Go it models,
and every axiom naming `c` has a witness under it (or keeping `c`). No axiom, spec or statement changed;
no new axiom or `sorry`; every witness rests on `propext`, `Classical.choice`, `Quot.sound` only
(`#print axioms`, checked on the VM).

## The interpretations

A pure `Prop` over a `Loc` can say nothing about the heap, so each is the strongest pure reading that the
real Go gives and that every producing axiom's model establishes.

| opaque (module) | `c.interp` (module) | meaning | Go |
|---|---|---|---|
| `prometheus.vecLabels (v : Loc) (ls : List GoString)` (`Proof/github_com/prometheus/client_golang/prometheus/Labels.lean`) | `prometheus.vecLabels.interp v ls := v ≠ null ∧ labelNamesOk ls` (`.../prometheus/ImplOkWitness.lean`) | the vector is not nil; its label names are valid and pairwise distinct | client_golang v1.24.1: `return &CounterVec{` `counter.go:214`, `&GaugeVec{` `gauge.go:169`, `&HistogramVec{` `histogram.go:1199`; `V2.NewDesc` `desc.go:104-160` (`checkLabelName` `labels.go:186-187`, duplicates `desc.go:156`) |
| `prometheus.metric.histogramOk (l : Loc)` (`.../prometheus/MetricRep.lean`) | `prometheus.metric.histogramOk.interp l := l ≠ null` (`.../prometheus/ImplOkWitness.lean`) | the histogram is not nil | `newHistogram`'s `h := &histogram{` `histogram.go:562`, `return h` `:614`; used by `NewHistogram` `:526-532` and the vector's `newMetric` `:1199-1203` |
| `metrics.latencyTrackerOk (lt : Loc)` (`Proof/k8s_io/apiserver/pkg/storage/etcd3/metrics/Tracker.lean`) | `metrics.latencyTrackerOk.interp lt := lt ≠ null` (`.../etcd3/metrics/ImplOkWitness.lean`) | the tracker is not nil | apiserver `9c4ec15b8038` `pkg/storage/etcd3/metrics/metrics.go:394-398` (`Get: NewOperationLatencyTracker(...)`), `:370-377` (`return &OperationLatencyTracker{`) |

Left out, on purpose: what is about the heap (the vector's `metricMap` holds a descriptor of the labels;
the histogram's sorted `upperBounds` and `len(upperBounds)+1` counts; the tracker's `latency`/`requests`
non-nil interfaces); and for `vecLabels` the label `le` excluded (`histogram.go:545`), which only
`NewHistogramVec` takes as a premise: one reading shared by the three kinds of vector claiming it would
make `NewCounterVec`'s and `NewGaugeVec`'s posts unprovable.

## Every axiom naming each opaque (syntactically, in its type as written)

Found by a scan of every `axiom` in the tree (all parts), confirmed by the Lean scan below, and checked against the run groups
(`etc/proof_roots.py lean_runs()`): the prometheus axioms are loaded in groups 14 (Net) and 23
(WalTester), the etcd3-metrics ones and etcdserver's `Init` in group 14 only; each witness module is in
the same groups (it is the axioms' module's importer that the groups already load).

`prometheus.vecLabels`:

| axiom | role | witness | reading |
|---|---|---|---|
| `prometheus.NewCounterVec.implOk` | post | `prometheus.NewCounterVec.implOk_witness` (model `newCounterVecImpl`) | `vecLabels.interp` (non-null from the allocation, `labelNamesOk` from the premise) |
| `prometheus.NewGaugeVec.implOk` | post | `prometheus.NewGaugeVec.implOk_witness` | `vecLabels.interp` |
| `prometheus.NewHistogramVec.implOk` | post | `prometheus.NewHistogramVec.implOk_witness` | `vecLabels.interp` |
| `prometheus.CounterVec.WithLabelValues.implOk` | premise | `prometheus.CounterVec.WithLabelValues.implOk_witness` | `vecLabels.interp` |
| `prometheus.GaugeVec.WithLabelValues.implOk` | premise | `prometheus.GaugeVec.WithLabelValues.implOk_witness` | `vecLabels.interp` |
| `prometheus.GaugeVec.With.implOk` | premise | `prometheus.GaugeVec.With.implOk_witness` | `vecLabels.interp` |
| `prometheus.HistogramVec.WithLabelValues.implOk` | premise | `prometheus.HistogramVec.WithLabelValues.implOk_witness` | `vecLabels.interp` (and `histogramOk.interp`) |
| `init_0_implOk` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/Init.lean`, generated) | premise | `init_0_implOk_witness` (same file) | keeps `vecLabels` (unchanged; fine under the unit rule) |

`prometheus.metric.histogramOk`:

| axiom | role | witness | reading |
|---|---|---|---|
| `prometheus.NewHistogram.implOk` | post | `prometheus.NewHistogram.implOk_witness` | `histogramOk.interp` |
| `prometheus.HistogramVec.WithLabelValues.implOk` | post | `prometheus.HistogramVec.WithLabelValues.implOk_witness` | `histogramOk.interp` |
| `prometheus.histogram.Observe.implOk` | premise | `prometheus.histogram.Observe.implOk_witness` | `histogramOk.interp` |

`metrics.latencyTrackerOk`:

| axiom | role | witness | reading |
|---|---|---|---|
| `metrics.NewEtcdMetricsTracker.implOk` | post | `metrics.NewEtcdMetricsTracker.implOk_witness` (new model `newEtcdMetricsTrackerImpl`: `mt.Get` points to a fresh zero tracker; the old model left `Get` nil) | `latencyTrackerOk.interp` |
| `metrics.OperationLatencyTracker.Record.implOk` | premise | `metrics.OperationLatencyTracker.Record.implOk_witness` | `latencyTrackerOk.interp` |

### Axioms reaching an opaque only through a definition

Checked on the VM: a Lean scan of every axiom in the environments of run groups 14 and 23 (all their
roots imported), DIRECT = the opaque is a constant of the axiom's type, VIADEF = reached only by
unfolding definitions/structures (`/shared/tmp/ps2/pinA/prom/PromScan14.lean`). The DIRECT list is
exactly the tables above (group 23: the nine prometheus axioms only). VIADEF, all `vecLabels` (none
reaches `histogramOk` or `latencyTrackerOk` through a definition), all in group 14:
`rafthttp.addPeerToProber.implOk` (its `implSpec` abbrev takes `vecLabels h [go!"To"]` as a premise;
its witness keeps `vecLabels`), `etcd_dist.Serve_dist.wp_proof`, `leasehttp.RenewHTTP.wp_proof`,
`bootstrap.wp_proofRestart`, `bootstrap.wp_proof_dist`, `bootstrap.wp_proofUnserved`,
`bootstrap.wp_proofOne`, `storage.NewBackendQuota.wp_proof`, `txn.WarnOfExpensiveRequest.implOk`,
`txn.WarnOfFailedRequest.implOk`, `v3rpc.logUnaryRequestStats.implOk`, `EtcdServer.rangeStream.implOk`,
`EtcdServer.monitorClusterVersions.implOk`, `EtcdServer.monitorStorageVersion.implOk`,
`EtcdServer.leaseTimeToLive.implOk`, `membership.RaftCluster.String.implOk` (through the package
initialization predicates `rafthttpInit`, `txnInit`, `applyInit`, `membershipInit`, `srv*Init`,
`interceptorVars`/`watchPkgVars`, which hold `vecLabels` of the package's vectors: premises).

Not this opaque: `cacher/metrics/Init.lean`'s `WatchCacheReadWait_init` (and component-base's
`kmetrics.HistogramVec.WithContext.implOk`) name `kmetrics.vecLabels`
(`Proof/k8s_io/component_base/metrics/Defs.lean`), a different opaque, outside this batch.

## Rows expected to clear

The 11 rejected witnesses of `pinS-gate2.md` (once the gate accepts `c.interp`, rule G-6), and the
baseline row `dyn-cb metrics.OperationLatencyTracker.Record.implOk .Error` (`etc/pin-baseline.txt`,
not edited here).

## Findings

No false axiom. One remark, not a finding against Go: `vecLabels` is one predicate for the three
kinds of vector, and `HistogramVec.WithLabelValues`'s no-panic claim relies on its label names
excluding `le` (`histogram.go:545`), which only `NewHistogramVec` checks; a Lean proof could pass a
`*CounterVec`'s `vecLabels v ["le"]` to `HistogramVec.WithLabelValues` at the same `Loc`, but no typed
Go program can (a `*CounterVec` is never a `*HistogramVec`), so the axiom is not refuted by a Go
program. Splitting it per kind would make the shared reading carry `le ∉ ls` for histogram vectors.

**Corrected 2026-12-28**: a typed Go program can. The vector types have one underlying struct, so `(*CounterVec)(hv)` is legal,
and the axioms were false for a converted vector. `vecLabels` now has the kind: [prom-vec-kind](prom-vec-kind.md).
