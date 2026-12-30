/-
**The trust boundary of prometheus's constructors** (etcd-grove#94 N1, 2026-12-15, coordinator-E
7742502006, 7742767198). Each constructor the proofs call but goose does not translate (their bodies
build descriptors, label maps and histogram buckets through code the translation leaves out) is
`trusted` in the goose configuration: its body is an `opaque` constant `X.impl`
(`TrustedCode/github_com/prometheus/client_golang/prometheus.lean`), the same in every semantics
instance, to which the package's `Assumptions` pin the function or method table (`FuncUnfold X [] X.impl`,
`MethodUnfold T m T.m.impl`). Its axiom `X.implOk` states what `X.impl` does, as `X.implSpec X.impl`;
until then names-only, the axioms were `X.wp_proof` over the table entry, which a semantics instance
could bind to another body (vasnesterov/etcd-grove `Audit/NoGoSemantics.lean`).

Each axiom pins the dynamic type of the interface value it returns (`*counter`, `*gauge`,
`*valueFunc`, `*histogram`): the methods of that type are translated (`Describe`, `Desc`, `Inc`,
`Add`, `Set`, ...) or trusted (`histogram.Observe`), and the `Assumptions` pin them, so a method claim
of the post is about the real method bodies ("the pattern for the produced side of dyn", E). Each has a
**witness**, `X.implOk_witness` (`ImplOkWitness.lean`): `X.implSpec` of a concrete model body,
proved in every instance (from the specs of the translated methods), so that interpreting the opaque
`X.impl` as the model turns the axiom into a theorem. The opaque `Prop`s the statements share
(`vecLabels`, `histogramOk`) are parameters of `X.implSpec`, which the witnesses read by their shared
interpretations `vecLabels.interp`, `histogramOk.interp` (`ImplOkWitness.lean`, #94 rule G-6).

The functions' proofs (`X.wp_proof : X.spec`, the files `<X>.lean`) unfold the table entry and
apply the axiom.
-/
module

public import Spec.github_com.prometheus.client_golang.prometheus.NewCounter
public import Spec.github_com.prometheus.client_golang.prometheus.NewCounterVec
public import Spec.github_com.prometheus.client_golang.prometheus.CounterVec__WithLabelValues
public import Spec.github_com.prometheus.client_golang.prometheus.CounterVec__With
public import Spec.github_com.prometheus.client_golang.prometheus.NewGauge
public import Spec.github_com.prometheus.client_golang.prometheus.NewGaugeVec
public import Spec.github_com.prometheus.client_golang.prometheus.GaugeVec__WithLabelValues
public import Spec.github_com.prometheus.client_golang.prometheus.GaugeVec__With
public import Spec.github_com.prometheus.client_golang.prometheus.NewGaugeFunc
public import Spec.github_com.prometheus.client_golang.prometheus.NewHistogram
public import Spec.github_com.prometheus.client_golang.prometheus.NewHistogramVec
public import Spec.github_com.prometheus.client_golang.prometheus.HistogramVec__WithLabelValues

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open github_com.prometheus.client_golang.prometheus

section stmts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.prometheus.client_golang.prometheus.Assumptions]

/-- What `NewCounter`'s body `impl` does (`counter.go:87-104`): `NewCounter(opts)` builds the
descriptor `V2.NewDesc(BuildFQName(ns, sub, name), help, nil, opts.ConstLabels, WithUnit(opts.Unit))`
(a valid name, no labels: no error recorded), allocates `&counter{desc, labelPairs, now: time.Now}`
(`now` defaulted), runs `result.init(result)` (the embedded `selfCollector`'s `self` is the counter) and
returns it as a `*counter`: `Inc` and `Add` (translated, `counter.go:123-160`) then return on its
atomically accessed value cells, and `Describe` (promoted from `selfCollector`, `collector.go:113`)
sends that one descriptor. The package's initializer must have run (`Inc`/`Add` use `sync/atomic`). -/
abbrev prometheus.NewCounter.implSpec (impl : val) : Prop :=
  ∀ (o : CounterOpts) (ns sub name help : GoString),
  prometheus.counterOpts o ns sub name help →
  prometheus.nameOk (prometheus.fqName ns sub name) →
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus }}
    (App (Val impl) (Val #o))
  {{ (c : GoInterfaceOk), RET #(GoInterface.ok c);
      ⌜c.ty = go.GoType.PointerType counter.ty⌝ ∗
      prometheus.metric.counterSpec c ∗
      prometheus.collectorName c (prometheus.fqName ns sub name) }}

/-- What `NewCounterVec`'s body does (`counter.go:195-219`, `V2.NewCounterVec`): the descriptor of
the name with the variable labels `ls` (valid, distinct: no error), and a `*CounterVec` embedding a
`*MetricVec` whose `metricMap` holds it; `Describe` (`vec.go:124`, `vec.go:328`) sends it. `vl`:
`vecLabels`. -/
abbrev prometheus.NewCounterVec.implSpec (impl : val) (vl : prometheus.VecKind → Loc → List GoString → Prop) : Prop :=
  ∀ (o : CounterOpts) (ns sub name help : GoString) (ls : List GoString) (s : GoSlice) (dq : DFrac),
  prometheus.counterOpts o ns sub name help →
  prometheus.nameOk (prometheus.fqName ns sub name) →
  prometheus.labelNamesOk ls →
  {{ (s ↦*{dq} ls : IProp GF) }}
    (App (App (Val impl) (Val #o)) (Val #s))
  {{ (v : Loc), RET #v; ⌜vl .counter v ls⌝ ∗
      prometheus.collectorName (interface.mk (go.GoType.PointerType CounterVec.ty) #v)
        (prometheus.fqName ns sub name) }}

/-- What `NewGauge`'s body does (`gauge.go:78-94`): as `NewCounter`'s, a `*gauge` (`isGauge`: its
value cell accessed atomically) whose `Describe` sends its descriptor. -/
abbrev prometheus.NewGauge.implSpec (impl : val) : Prop :=
  ∀ (o : GaugeOpts) (ns sub name help : GoString),
  prometheus.counterOpts o ns sub name help →
  prometheus.nameOk (prometheus.fqName ns sub name) →
  {{ (True : IProp GF) }}
    (App (Val impl) (Val #o))
  {{ (g : GoInterfaceOk), RET #(GoInterface.ok g);
      prometheus.metric.isGauge g ∗
      prometheus.collectorName g (prometheus.fqName ns sub name) }}

/-- What `NewGaugeVec`'s body does (`gauge.go:153-177`): as `NewCounterVec`'s, a `*GaugeVec`. -/
abbrev prometheus.NewGaugeVec.implSpec (impl : val) (vl : prometheus.VecKind → Loc → List GoString → Prop) : Prop :=
  ∀ (o : GaugeOpts) (ns sub name help : GoString) (ls : List GoString) (s : GoSlice) (dq : DFrac),
  prometheus.counterOpts o ns sub name help →
  prometheus.nameOk (prometheus.fqName ns sub name) →
  prometheus.labelNamesOk ls →
  {{ (s ↦*{dq} ls : IProp GF) }}
    (App (App (Val impl) (Val #o)) (Val #s))
  {{ (v : Loc), RET #v; ⌜vl .gauge v ls⌝ ∗
      prometheus.collectorName (interface.mk (go.GoType.PointerType GaugeVec.ty) #v)
        (prometheus.fqName ns sub name) }}

/-- What `GaugeVec.With`'s body does (`gauge.go:249-255`): `GetMetricWith(labels)` (the map's keys
exactly the labels, its values valid UTF-8: no error) finds or makes the vector's `*gauge`, whose `Set`
(translated, `gauge.go:107`) returns. -/
abbrev prometheus.GaugeVec.With.implSpec (impl : val) (vl : prometheus.VecKind → Loc → List GoString → Prop) : Prop :=
  ∀ (gv : Loc) (labels : Loc) (ls : List GoString) (M : GMap GoString GoString) (dq : DFrac),
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗
      ⌜vl .gauge gv ls ∧ prometheus.labelMapOk ls M⌝ ∗ labels ↦${dq} M }}
    (App (App (Val impl) (Val #gv)) (Val #labels))
  {{ (g : GoInterface), RET #g; ∃ gi : GoInterfaceOk,
      ⌜g = GoInterface.ok gi ∧ gi.ty = go.GoType.PointerType gauge.ty⌝ ∗
      prometheus.metric.gaugeSetSpec gi ∗ labels ↦${dq} M }}

/-- What `CounterVec.With`'s body does (`counter.go:295-301`): `GetMetricWith(labels)` (the map's keys
exactly the labels, its values valid UTF-8: no error, so no panic) finds or makes the vector's `*counter`,
whose `Inc` and `Add` (translated) return. -/
abbrev prometheus.CounterVec.With.implSpec (impl : val) (vl : prometheus.VecKind → Loc → List GoString → Prop) : Prop :=
  ∀ (cv : Loc) (labels : Loc) (ls : List GoString) (M : GMap GoString GoString) (dq : DFrac),
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗
      ⌜vl .counter cv ls ∧ prometheus.labelMapOk ls M⌝ ∗ labels ↦${dq} M }}
    (App (App (Val impl) (Val #cv)) (Val #labels))
  {{ (c : GoInterface), RET #c; ∃ ci : GoInterfaceOk,
      ⌜c = GoInterface.ok ci ∧ ci.ty = go.GoType.PointerType counter.ty⌝ ∗
      prometheus.counterSpec ci ∗ labels ↦${dq} M }}

/-- What `NewGaugeFunc`'s body does (`gauge.go:306-317`, `newValueFunc`): the descriptor of the name
(recording an error if the name is invalid) and a `*valueFunc` (`value.go:76-88`) whose `Describe`
(promoted from `selfCollector`) sends it. -/
abbrev prometheus.NewGaugeFunc.implSpec (impl : val) : Prop :=
  ∀ (o : GaugeOpts) (ns sub name help : GoString) (f : GoFunc),
  prometheus.counterOpts o ns sub name help →
  {{ (True : IProp GF) }}
    (App (App (Val impl) (Val #o)) (Val #f))
  {{ (g : GoInterfaceOk), RET #(GoInterface.ok g);
      ⌜g.ty = go.GoType.PointerType valueFunc.ty⌝ ∗
      (⌜prometheus.nameOk (prometheus.fqName ns sub name)⌝ →
        prometheus.collectorName g (prometheus.fqName ns sub name)) }}

/-- What `NewHistogram`'s body does (`histogram.go:526-532`, `newHistogram`, `histogram.go:534-660`):
the buckets (increasing, finite: no panic) copied with `+Inf` appended, the descriptor of the name, and
a `*histogram` the package built (`ok`: `histogramOk`), whose `Describe` sends the descriptor. -/
abbrev prometheus.NewHistogram.implSpec (impl : val) (ok : Loc → Prop) : Prop :=
  ∀ (o : HistogramOpts) (ns sub name help : GoString) (s : GoSlice) (bs : List w64) (dq : DFrac),
  prometheus.histOpts o ns sub name help s →
  prometheus.bucketsOk bs →
  prometheus.nameOk (prometheus.fqName ns sub name) →
  {{ (s ↦*{dq} bs : IProp GF) }}
    (App (Val impl) (Val #o))
  {{ (h : GoInterfaceOk), RET #(GoInterface.ok h); ∃ l : Loc,
      ⌜h = ⟨go.GoType.PointerType histogram.ty, #l⟩ ∧ ok l⌝ ∗
      prometheus.collectorName h (prometheus.fqName ns sub name) }}

/-- What `NewHistogramVec`'s body does (`histogram.go:1183-1214`): as `NewCounterVec`'s (the label
`le` is reserved), a `*HistogramVec`. -/
abbrev prometheus.NewHistogramVec.implSpec (impl : val) (vl : prometheus.VecKind → Loc → List GoString → Prop) : Prop :=
  ∀ (o : HistogramOpts) (ns sub name help : GoString) (bk : GoSlice) (bs : List w64)
    (ls : List GoString) (s : GoSlice) (dq dq' : DFrac),
  prometheus.histOpts o ns sub name help bk →
  prometheus.nameOk (prometheus.fqName ns sub name) →
  prometheus.labelNamesOk ls →
  prometheus.bucketsOk bs →
  go!"le" ∉ ls →
  {{ (s ↦*{dq} ls : IProp GF) ∗ bk ↦*{dq'} bs }}
    (App (App (Val impl) (Val #o)) (Val #s))
  {{ (v : Loc), RET #v; ⌜vl .histogram v ls⌝ ∗
      prometheus.collectorName (interface.mk (go.GoType.PointerType HistogramVec.ty) #v)
        (prometheus.fqName ns sub name) }}

end stmts

section stmtsG
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.prometheus.client_golang.prometheus.Assumptions]

/-- What `CounterVec.WithLabelValues`'s body does (`counter.go:283-289`): `GetMetricWithLabelValues`
finds or makes (`newMetric`: a `*counter` like `NewCounter`'s) the counter of the values (as many as
the labels, valid UTF-8: no error, so no panic) and returns it, a `*counter`. `vl`: `vecLabels`. -/
abbrev prometheus.CounterVec.WithLabelValues.implSpec (impl : val) (vl : prometheus.VecKind → Loc → List GoString → Prop) :
    Prop :=
  ∀ (cv : Loc) (lvs : GoSlice) (ls vs : List GoString) (dq : DFrac),
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗
      ⌜vl .counter cv ls ∧ prometheus.labelValuesOk ls vs⌝ ∗ lvs ↦*{dq} vs }}
    (App (App (Val impl) (Val #cv)) (Val #lvs))
  {{ (c : GoInterface), RET #c; ∃ ci : GoInterfaceOk,
      ⌜c = GoInterface.ok ci ∧ ci.ty = go.GoType.PointerType counter.ty⌝ ∗
      prometheus.counterSpec ci ∗ lvs ↦*{dq} vs }}

/-- What `GaugeVec.WithLabelValues`'s body does (`gauge.go:237-243`): as `CounterVec`'s, the vector's
`*gauge` (`isGauge`) of the values, whose `Inc`, `Dec` and `Add` (translated) return. -/
abbrev prometheus.GaugeVec.WithLabelValues.implSpec (impl : val) (vl : prometheus.VecKind → Loc → List GoString → Prop) :
    Prop :=
  ∀ (gv : Loc) (lvs : GoSlice) (ls vs : List GoString) (dq : DFrac),
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗
      ⌜vl .gauge gv ls ∧ prometheus.labelValuesOk ls vs⌝ ∗ lvs ↦*{dq} vs }}
    (App (App (Val impl) (Val #gv)) (Val #lvs))
  {{ (g : GoInterface), RET #g; ∃ gi : GoInterfaceOk, ⌜g = GoInterface.ok gi⌝ ∗
      prometheus.metric.gaugeSpec gi ∗ prometheus.metric.isGauge gi ∗ lvs ↦*{dq} vs }}

/-- What `HistogramVec.WithLabelValues`'s body does (`histogram.go:1263-1269`): as `CounterVec`'s, the
vector's `*histogram` of the values, one the package built (`ok`). -/
abbrev prometheus.HistogramVec.WithLabelValues.implSpec (impl : val)
    (vl : prometheus.VecKind → Loc → List GoString → Prop) (ok : Loc → Prop) : Prop :=
  ∀ (hv : Loc) (lvs : GoSlice) (ls vs : List GoString) (dq : DFrac),
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗
      ⌜vl .histogram hv ls ∧ prometheus.labelValuesOk ls vs⌝ ∗ lvs ↦*{dq} vs }}
    (App (App (Val impl) (Val #hv)) (Val #lvs))
  {{ (o : GoInterface), RET #o; ∃ l : Loc,
      ⌜o = GoInterface.ok ⟨go.GoType.PointerType histogram.ty, #l⟩ ∧ ok l⌝ ∗ lvs ↦*{dq} vs }}

/-- What `histogram.Observe`'s body does (`histogram.go:770-916`) on a histogram the package built
(`ok l`): it finds the bucket of `v` (a search of the sorted `upperBounds`, an index below
`len(counts)`), and updates the counts, sum and native-histogram state with atomic operations and a
compare-and-swap loop that terminates; it returns. -/
abbrev prometheus.histogram.Observe.implSpec (impl : val) (ok : Loc → Prop) : Prop :=
  ∀ (l : Loc) (x : w64), ok l →
  {{ (True : IProp GF) }}
    (App (App (Val impl) (Val #l)) (Val #x))
  {{ RET #(); True }}

end stmtsG

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.prometheus.client_golang.prometheus.Assumptions]

/-- **Trust boundary: `NewCounter`** (`prometheus.NewCounter.implSpec`, witness
`prometheus.NewCounter.implOk_witness`). -/
axiom prometheus.NewCounter.implOk [_root_.Perennial.github_com.prometheus.client_golang.prometheus.Assumptions] :
  prometheus.NewCounter.implSpec (GF := GF) (hG := hG) NewCounter.impl
/-- **Trust boundary: `NewCounterVec`** (witness `prometheus.NewCounterVec.implOk_witness`). -/
axiom prometheus.NewCounterVec.implOk [_root_.Perennial.github_com.prometheus.client_golang.prometheus.Assumptions] :
  prometheus.NewCounterVec.implSpec (GF := GF) (hG := hG) NewCounterVec.impl prometheus.vecLabels
/-- **Trust boundary: `NewGauge`** (witness `prometheus.NewGauge.implOk_witness`). -/
axiom prometheus.NewGauge.implOk [_root_.Perennial.github_com.prometheus.client_golang.prometheus.Assumptions] :
  prometheus.NewGauge.implSpec (GF := GF) (hG := hG) NewGauge.impl
/-- **Trust boundary: `NewGaugeVec`** (witness `prometheus.NewGaugeVec.implOk_witness`). -/
axiom prometheus.NewGaugeVec.implOk [_root_.Perennial.github_com.prometheus.client_golang.prometheus.Assumptions] :
  prometheus.NewGaugeVec.implSpec (GF := GF) (hG := hG) NewGaugeVec.impl prometheus.vecLabels
/-- **Trust boundary: `GaugeVec.With`** (witness `prometheus.GaugeVec.With.implOk_witness`). -/
axiom prometheus.GaugeVec.With.implOk [_root_.Perennial.github_com.prometheus.client_golang.prometheus.Assumptions] :
  prometheus.GaugeVec.With.implSpec (GF := GF) (hG := hG) GaugeVec.With.impl prometheus.vecLabels
/-- **Trust boundary: `CounterVec.With`** (witness `prometheus.CounterVec.With.implOk_witness`; Go test
`examples/axiomcx/promwith`). -/
axiom prometheus.CounterVec.With.implOk [_root_.Perennial.github_com.prometheus.client_golang.prometheus.Assumptions] :
  prometheus.CounterVec.With.implSpec (GF := GF) (hG := hG) CounterVec.With.impl prometheus.vecLabels
/-- **Trust boundary: `NewGaugeFunc`** (witness `prometheus.NewGaugeFunc.implOk_witness`). -/
axiom prometheus.NewGaugeFunc.implOk [_root_.Perennial.github_com.prometheus.client_golang.prometheus.Assumptions] :
  prometheus.NewGaugeFunc.implSpec (GF := GF) (hG := hG) NewGaugeFunc.impl
/-- **Trust boundary: `NewHistogram`** (witness `prometheus.NewHistogram.implOk_witness`). -/
axiom prometheus.NewHistogram.implOk [_root_.Perennial.github_com.prometheus.client_golang.prometheus.Assumptions] :
  prometheus.NewHistogram.implSpec (GF := GF) (hG := hG) NewHistogram.impl prometheus.metric.histogramOk
/-- **Trust boundary: `NewHistogramVec`** (witness `prometheus.NewHistogramVec.implOk_witness`). -/
axiom prometheus.NewHistogramVec.implOk [_root_.Perennial.github_com.prometheus.client_golang.prometheus.Assumptions] :
  prometheus.NewHistogramVec.implSpec (GF := GF) (hG := hG) NewHistogramVec.impl prometheus.vecLabels
end axioms

section axiomsG
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.prometheus.client_golang.prometheus.Assumptions]

/-- **Trust boundary: `CounterVec.WithLabelValues`** (witness
`prometheus.CounterVec.WithLabelValues.implOk_witness`). -/
axiom prometheus.CounterVec.WithLabelValues.implOk [_root_.Perennial.github_com.prometheus.client_golang.prometheus.Assumptions] :
  prometheus.CounterVec.WithLabelValues.implSpec (GF := GF) (hG := hG) CounterVec.WithLabelValues.impl
    prometheus.vecLabels
/-- **Trust boundary: `GaugeVec.WithLabelValues`** (witness
`prometheus.GaugeVec.WithLabelValues.implOk_witness`). -/
axiom prometheus.GaugeVec.WithLabelValues.implOk [_root_.Perennial.github_com.prometheus.client_golang.prometheus.Assumptions] :
  prometheus.GaugeVec.WithLabelValues.implSpec (GF := GF) (hG := hG) GaugeVec.WithLabelValues.impl
    prometheus.vecLabels
/-- **Trust boundary: `HistogramVec.WithLabelValues`** (witness
`prometheus.HistogramVec.WithLabelValues.implOk_witness`). -/
axiom prometheus.HistogramVec.WithLabelValues.implOk [_root_.Perennial.github_com.prometheus.client_golang.prometheus.Assumptions] :
  prometheus.HistogramVec.WithLabelValues.implSpec (GF := GF) (hG := hG)
    HistogramVec.WithLabelValues.impl prometheus.vecLabels prometheus.metric.histogramOk
/-- **Trust boundary: `histogram.Observe`** (`histogram.go:770-916`; witness
`prometheus.histogram.Observe.implOk_witness`): untranslated (native histograms, exemplars, a
`sync.Mutex` and atomics over a hot/cold counts pair), its premise `histogramOk l` the receiver's
invariants (sorted bounds, one more count than bounds), which only the package's constructors
establish (coordinator-E 7742767198). It takes `go.Semantics` and the package's `Assumptions`, as its
witness does (Lean drops an axiom's unused section instances, and `include` adds no binder to an
`axiom`: both are explicit binders; #94, coordinator-E 7752184518). -/
axiom prometheus.histogram.Observe.implOk [sem : go.Semantics]
    [_root_.Perennial.github_com.prometheus.client_golang.prometheus.Assumptions] :
  prometheus.histogram.Observe.implSpec (GF := GF) (hG := hG) histogram.Observe.impl
    prometheus.metric.histogramOk

end axiomsG

end EtcdGrove
end Perennial
