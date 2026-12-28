# prometheus's metric vectors: the pointer's type does not say which metrics the vector makes

2026-12-28, `zp3-vecfix/2026-12-28`. Found while reviewing the texts for go-grpc-prometheus. By the author of the fix.

**Verdict: five axioms were false of Go**: `prometheus.{CounterVec,GaugeVec,HistogramVec}.WithLabelValues.implOk` and
`prometheus.{CounterVec,GaugeVec}.With.implOk`. Their premise `prometheus.vecLabels v ls` said that `v` is a vector with the
labels `ls`, built by any of the three constructors. In client_golang v1.24.1 `CounterVec`, `GaugeVec` and `HistogramVec` are
each `struct { *MetricVec }`, so Go allows `(*prometheus.CounterVec)(hv)` for a histogram vector `hv`. The converted vector still
makes the metrics of its constructor, and the method asserts its own kind (`metric.(Counter)`).

**Evidence**

- `examples/axiomcx/promveckind/promveckind_test.go` (go1.27.3, client_golang v1.24.1). These panic: a histogram vector as a
  counter or gauge vector (`WithLabelValues`, `With`), a counter vector as a gauge or histogram vector, a gauge vector as a
  histogram vector (`WithLabelValues`). A gauge vector as a counter vector returns, but a `*gauge`, where the axiom says
  `*counter`.
- `examples/axiomcx/promveckind/Contradiction.lean`: `hv := NewHistogramVec(o, {"a"}); (*CounterVec)(hv).WithLabelValues("x")`
  has a triple, from `NewHistogramVec.implOk` and `CounterVec.WithLabelValues.implOk` and no other axiom of this repository.
  Checked with `lake env lean` at 0a6097cf698. The model converts the pointer as Go does
  (`convert_pointer_same_underlying`). The file is not built: the statements it uses are gone.

The earlier review [pinA-prom](pinA-prom.md) saw that one predicate served the three kinds and dismissed it, because "a
`*CounterVec` is never a `*HistogramVec`". That is wrong: the conversion is legal Go.

**Reach.** No program verified here converts a vector. Searched for `(*T)(..)` and `T(..)` with `T` a metric vector type:

- the pinned clones in `.lake/go-src` (etcd, k8s, raft, bbolt and the others there), `examples/` and `models/`: none;
- the module cache's `client_golang@v1.24.1`, `grpc-ecosystem`, `k8s.io`, `go.etcd.io`, `google.golang.org`, `go.uber.org`
  (every version there, pointer conversions only): none;
- the translations: no `Convert` between vector types.

By the statements' closures at 0a6097cf698, none of the etcd, k8s and WAL top-level statements reaches `prometheus.vecLabels`.
The axioms under the etcd and k8s ones do: the eight below and `etcdserver`'s `init_0_implOk`. The WAL's do not.

**Change.** `vecLabels` takes the kind of the constructor (`VecKind`: counter, gauge, histogram). `New<Kind>Vec.implOk` gives it
at its own kind, `WithLabelValues` and `With` ask for it at theirs. The five methods' axioms claim less, and so does
`init_0_implOk`, whose premise names its two gauge vectors' kind. The three constructors' claim more, which is what they do. No
axiom or opaque is added or removed. The witnesses' shared reading (`vecLabels.interp`) can now also say that a histogram vector
has no label `le`.

**Attacks on the new text**

- *Convert, then call*: refused, the kind is the constructor's.
- *Overwrite the struct* (`*cv = prometheus.CounterVec(*hv)`, or `cv.MetricVec = hv.MetricVec`): legal Go, and `cv` then makes
  histograms while `vecLabels .counter cv ls` still holds. Not provable: the store needs `cv`'s points-to, which no
  constructor's post gives. A later spec that gives it must not keep `vecLabels`.
- *A client's own type* `type T prometheus.CounterVec`: converting there and back is the same vector.

**The same shape elsewhere.** It needs one opaque predicate over a pointer that the specs of two or more Go types' methods take.
One pass by text search over `Proof/`, `Spec/` and the parts, for `opaque` predicates taking a `Loc`: `reqRestRaw`, `reqCtxRaw`,
`reqStreamRaw`, `srvHandedRaw` (`http.Request`), `transportOkRaw` (`http.Transport`), `muxOwn` (`http.ServeMux`),
`promSrvMetricsRaw` (`ServerMetrics`), `metric.histogramOk` (`histogram`, unexported), `snap.dirReadOk` (`Snapshotter`),
`metrics.latencyTrackerOk` (`OperationLatencyTracker`), `kmetrics.vecLabels` (component-base's `HistogramVec`), `StdLogger`
(`log.Logger`, in `Craq/`). Each describes one Go type. Types of one package with one underlying struct, in
client_golang, zap and component-base (v0.37.2, and its vectors in the pinned k8s clone): the prometheus vectors, and option structs passed by value
(`CounterOpts`/`GaugeOpts`/`UntypedOpts`). component-base's own vectors have different structs. Not looked at: opaque
predicates of Perennial, and defined (not opaque) predicates.
