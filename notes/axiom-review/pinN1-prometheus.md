# #94 N1: prometheus's constructors pinned to `opaque` bodies (2026-12-15)

coordinator-E's ruling 7742304004, the approved design 7728172161, N1's findings 7742502006 and 7742767198.
Branch `p2-pinN1/2026-12-15`. Go: client_golang v1.24.1 (etcd's `server/go.mod`), read from the module cache.

## What changed

- goose `trusted` (`Code/github_com/prometheus/client_golang/prometheus.toml`): `NewCounter`, `NewCounterVec`,
  `CounterVec.WithLabelValues`, `NewGauge`, `NewGaugeVec`, `GaugeVec.WithLabelValues`, `GaugeVec.With`, `NewGaugeFunc`,
  `NewHistogram`, `NewHistogramVec`, `HistogramVec.WithLabelValues`, `histogram.Observe`. The package's `Assumptions`
  get `FuncUnfold X [] X.impl` (functions) and `MethodUnfold (ptr T) m T.m.impl` (methods), and `TrustedCode/...` gets
  `opaque X.impl : val`.
- Translated (were names-only): the metrics' `Desc`, `selfCollector.Describe`, `MetricVec.Describe`,
  `metricMap.Describe`, and `counter.Inc`/`Add`/`Desc`. These are proved over their bodies (`counter__*.lean`, ...).
  `counter`'s struct translates because `google.golang.org/protobuf/types/known/timestamppb` is now translated types
  only. Its `init.0` is pinned (`init_0_implOk` + witness, `etc/gen-init.py` `opaque_initfn_cfg`).
- `Proof/.../prometheus/ImplOk.lean`: `prometheus.X.implSpec impl …` and `axiom prometheus.X.implOk : implSpec X.impl …`.
  The functions' `X.wp_proof : X.spec` are now theorems (`wp_start` unfolds the entry, then the axiom applies).
  `ImplOkWitness.lean`: `prometheus.X.implOk_witness`, `implSpec` of a model body, with `vecLabels`/`histogramOk`
  read as `True`. The witnesses take only the translated methods' specs as hypotheses.
- Posts pin the returned interface's dynamic type, either explicitly (`c.ty = ptr counter`) or through a rep
  (`isGauge`, `⟨ptr histogram, #l⟩`). The vectors' types were already pinned (`*CounterVec`, ...).
- `NewCounter.spec`'s pre: `True` becomes `isPkgInitSome` (ledger, 2026-12-15 #94 N1). The other specs are unchanged.

## Go check, one per axiom

| axiom | Go | why it returns, and what it returns |
|---|---|---|
| `NewCounter.implOk` | counter.go:87-102 | `V2.NewDesc` records errors and does not panic: the name is valid and there are no labels, so `err == nil`, and `id = xxhash(fqName ++ "\xff")` (`descId`). It returns `&counter{…}` with `init(result)`. `Inc`/`Add` are atomic (proved). |
| `NewCounterVec.implOk` | counter.go:195-219 | `NewDesc` with variable labels (valid, distinct). It returns `&CounterVec{MetricVec: NewMetricVec(desc, …)}`, and `Describe` sends `desc` (vec.go:124, 328). |
| `CounterVec.WithLabelValues.implOk` | counter.go:283-289 | `GetMetricWithLabelValues` errs only on the wrong count or invalid UTF-8 (premise `labelValuesOk`), so there is no panic. `newMetric` gives `&counter{…}`. |
| `CounterVec.With.implOk` (2026-12-22, #102 item 9) | counter.go:295-301 | as `GaugeVec.With`: `GetMetricWith` (vec.go:240-250) errs only when the keys are not exactly the labels or a value is invalid (labels.go:148-164, vec.go:275-302; premise `labelMapOk`), so there is no panic; `&counter{…}`, as `CounterVec.WithLabelValues`'s. Test: `examples/axiomcx/promwith` |
| `NewGauge.implOk` | gauge.go:78-94 | as `NewCounter`; `&gauge{…}` |
| `NewGaugeVec.implOk` | gauge.go:153-177 | as `NewCounterVec` |
| `GaugeVec.WithLabelValues.implOk` | gauge.go:237-243 | as `CounterVec`'s; `&gauge{…}` |
| `GaugeVec.With.implOk` | gauge.go:249-255 | `GetMetricWith` errs only when the keys are not exactly the labels or a value is invalid (premise `labelMapOk`); `&gauge{…}` |
| `NewGaugeFunc.implOk` | gauge.go:306-317, value.go:76-88 | `newValueFunc` returns `&valueFunc{…}`. The desc's error is nil iff the name is valid (the post's `nameOk →`). |
| `NewHistogram.implOk` | histogram.go:526-660 | `newHistogram` panics only on unsorted buckets (premise `bucketsOk`) or on an `le` label (there is none); returns `*histogram`. |
| `NewHistogramVec.implOk` | histogram.go:1183-1214 | as `NewCounterVec`; `le ∉ ls` is a premise |
| `HistogramVec.WithLabelValues.implOk` | histogram.go:1263-1269 | as `CounterVec`'s; `newHistogram`'s `*histogram` |
| `histogram.Observe.implOk` | histogram.go:770 (`h.observe(v, h.findBucket(v))`) | `findBucket` returns an index ≤ `len(upperBounds)`, which is less than `len(counts)`. `observe` uses atomics and a terminating CAS loop. It needs the constructor's invariants (`histogramOk`, opaque, E 7742767198). |
