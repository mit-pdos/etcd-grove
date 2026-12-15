/-
Trusted code for `k8s.io/component-base/metrics`, in namespace `k8s_io.component_base.metrics` like the generated package (`Code/k8s_io/component_base/metrics.toml`): its `init`
function, which the model skip: each docstring says why that is unobservable to the
translated code (etcd-grove#32).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace k8s_io.component_base.metrics

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `k8s.io/component-base/metrics`'s `init` (component-base `cd2c1afd246a`) at `http.go:31`: `processStartedAt = time.Now()`. It cannot panic. No translated code reads what it writes (the package translates two types and no function body). The model does nothing (etcd-grove#32; until 2026-11-22 the
trust-boundary axiom `initFuncsOk` said it returns). -/
def init.«0».impl : val :=
  λ: <>, #()

/-! ### The names-only functions and methods the axioms speak of (etcd-grove#94 N9a, 2026-12-15)

Each is goose `trusted`: an `opaque` body, the same in every semantics instance, to which the package's
`Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). **Not models**: an `opaque` body, not a
model; the claim made about each is its trust-boundary axiom `X.implOk` (`Proof/k8s_io/component_base/metrics/ImplOk.lean`). -/

/-- component-base `cd2c1afd246a` `metrics/histogram.go:264-269` `func (v *HistogramVec) WithContext(ctx context.Context) *HistogramVecWithContext`: `&HistogramVecWithContext{ctx: ctx, HistogramVec: v}`. Claim: `HistogramVec.WithContext.implOk`. -/
opaque HistogramVec.WithContext.impl [GooseExts] [GoGlobalContext] : val

/-- component-base `cd2c1afd246a` `metrics/histogram.go:297-302` `func (vc *HistogramVecWithContext) WithLabelValues(lvs ...string) *exemplarHistogramVec`: `&exemplarHistogramVec{HistogramVecWithContext: vc, observer: vc.HistogramVec.WithLabelValues(lvs...)}`. Claim: `HistogramVecWithContext.WithLabelValues.implOk`. -/
opaque HistogramVecWithContext.WithLabelValues.impl [GooseExts] [GoGlobalContext] : val

/-- component-base `cd2c1afd246a` `metrics/histogram.go:277-294` `func (h *exemplarHistogramVec) Observe(v float64)`: `withExemplar(v)`: an exemplar observation with the context's span's trace and span IDs if the observer is a `prometheus.ExemplarObserver` and the span context is valid and sampled, else `h.observer.Observe(v)`. Claim: `exemplarHistogramVec.Observe.implOk`. -/
opaque exemplarHistogramVec.Observe.impl [GooseExts] [GoGlobalContext] : val

end code
end

end k8s_io.component_base.metrics

end Perennial
