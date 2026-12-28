/-
What a prometheus gauge is in memory (client_golang v1.24.1, `gauge.go`): a `*gauge` whose value
cell is in an invariant, since every access to it is atomic (`sync/atomic`: `Set`, `Add`, `Write`).
The constructors' specs return it (`NewGauge`, and `GaugeVec.WithLabelValues` besides its
`metric.gaugeSpec`); the methods' specs are proved over the real bodies
(`Proof/.../prometheus/gauge__*.lean`). (prove-ps2-metrics, 2026-11-22; agreed with prom-registry on #15)

(#94 N1, 2026-12-15, coordinator-E 7742502006) What every constructor returns, as the trust-boundary
axioms over their `opaque` bodies state it (`ImplOk.lean`): the dynamic type of the returned interface
value (`*counter`, `*gauge`, `*histogram`, `*valueFunc`, `*CounterVec`, ...) and the struct facts its
translated methods read (`selfRep`: the embedded `selfCollector`'s `self` is the metric itself, its
`desc` a descriptor named `n`; `vecRep`: the vector's `metricMap`'s `desc`), so that the method claims
(`metric.counterSpec`, `collectorName`, ...) are theorems over the real method bodies (`RepLaws.lean`),
not claims about whatever method table an instance picks. `counter`'s struct translates since
`timestamppb` is translated types only (its `createdTs` field's package).
-/
module

public import Proof.github_com.prometheus.client_golang.prometheus.PkgInit

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace prometheus.metric

open Iris Iris.BI

/-- The invariant namespace of the metrics' value cells. -/
def metricN : Namespace := nroot.@"prometheus_metric"

section fields
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- `&g.valBits` of a `*gauge` -/
abbrev gaugeBits (l : Loc) : Loc :=
  structFieldRef github_com.prometheus.client_golang.prometheus.gauge go!"valBits" l

/-- `&c.valBits` of a `*counter` -/
abbrev counterBits (l : Loc) : Loc :=
  structFieldRef github_com.prometheus.client_golang.prometheus.counter go!"valBits" l

/-- `&c.valInt` of a `*counter` -/
abbrev counterInt (l : Loc) : Loc :=
  structFieldRef github_com.prometheus.client_golang.prometheus.counter go!"valInt" l

/-- `&m.selfCollector.self` of a metric of struct type `S` at `l` -/
abbrev selfRef (S : Type) (l : Loc) : Loc :=
  structFieldRef github_com.prometheus.client_golang.prometheus.selfCollector go!"self"
    (structFieldRef S go!"selfCollector" l)

/-- `&m.desc` of a metric of struct type `S` at `l` -/
abbrev descRef (S : Type) (l : Loc) : Loc := structFieldRef S go!"desc" l

/-- `&h.f` of a `*histogram` -/
abbrev histRef (f : GoString) (l : Loc) : Loc :=
  structFieldRef github_com.prometheus.client_golang.prometheus.histogram f l

/-- `&hc.f` of a `*histogramCounts` -/
abbrev histCountsRef (f : GoString) (c : Loc) : Loc :=
  structFieldRef github_com.prometheus.client_golang.prometheus.histogramCounts f c

end fields

section preds
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The gauge at `l`: its value's bits in an invariant (persistent). -/
def gaugeCell (l : Loc) : IProp GF :=
  iprop(inv metricN (∃ b : w64, gaugeBits l ↦ b))

/-- `g` is a `*gauge` (`gauge.go`) whose value cell is in an invariant. -/
def isGauge (g : GoInterfaceOk) : IProp GF :=
  iprop(∃ l : Loc, ⌜g =
      ⟨go.GoType.PointerType github_com.prometheus.client_golang.prometheus.gauge.ty, #l⟩⌝ ∗
    gaugeCell l)

/-- The counter at `l`: its two value cells (`valBits`, `valInt`) in invariants (persistent): every
access to them is atomic (`counter.go`: `Add`, `Inc`, `get`). -/
def counterCells (l : Loc) : IProp GF :=
  iprop(inv metricN (∃ b : w64, counterBits l ↦ b) ∗ inv metricN (∃ i : w64, counterInt l ↦ i))

/-- The descriptor at `p` (read-only), named `n`, its ID `descId n`, without an error: what
`V2.NewDesc` builds for a valid name without labels or const labels (`collectorName`'s). -/
def descAt (p : Loc) (n : GoString) : IProp GF :=
  iprop(∃ d : github_com.prometheus.client_golang.prometheus.Desc, p ↦□ d ∗
    ⌜d.fqName' = n ∧ d.id' = prometheus.descId n ∧ d.err' = (interface.nil : GoInterface)⌝)

/-- The interface value `si`'s `Desc()` returns `p` (persistent; a definition, so that the method
table entry stays folded until a proof unfolds it). -/
def descReturns (si : GoInterfaceOk) (p : Loc) : IProp GF :=
  iprop(□ ∀ Φ : val → IProp GF, Φ #p -∗
    WP (App (Val #(methods si.ty go!"Desc" si.v)) (Val #())) {{ Φ }})

/-- **A self-collecting metric** of struct type `S` (Go type `St`) at `l` (read-only facts): the
embedded `selfCollector`'s `self` is the metric itself as a `*S` (`selfCollector.init(result)`), and
its `desc` the descriptor named `n`. What `Describe` (`selfCollector.Describe`: `ch <- c.self.Desc()`)
and `Desc` (`return m.desc`) read. -/
def selfRep (S : Type) (St : go.GoType) (l : Loc) (n : GoString) : IProp GF :=
  iprop(selfRef S l ↦□ (interface.mkOk (go.GoType.PointerType St) #l : GoInterface) ∗
    ∃ p : Loc, descRef S l ↦□ p ∗ descAt p n)

/-- **A counter named `n`** (`NewCounter`'s result): a `*counter` with its cells in invariants and
its self-collector facts. -/
def isCounter (c : GoInterfaceOk) (n : GoString) : IProp GF :=
  iprop(∃ l : Loc, ⌜c =
      ⟨go.GoType.PointerType github_com.prometheus.client_golang.prometheus.counter.ty, #l⟩⌝ ∗
    counterCells l ∗
    selfRep github_com.prometheus.client_golang.prometheus.counter
      github_com.prometheus.client_golang.prometheus.counter.ty l n)

/-- **A vector's counter** (`CounterVec.WithLabelValues`'s result): a `*counter` with its cells in
invariants. -/
def isVecCounter (c : GoInterfaceOk) : IProp GF :=
  iprop(∃ l : Loc, ⌜c =
      ⟨go.GoType.PointerType github_com.prometheus.client_golang.prometheus.counter.ty, #l⟩⌝ ∗
    counterCells l)

/-- **A gauge named `n`** (`NewGauge`'s result): `isGauge` and its self-collector facts. -/
def isGaugeNamed (g : GoInterfaceOk) (n : GoString) : IProp GF :=
  iprop(∃ l : Loc, ⌜g =
      ⟨go.GoType.PointerType github_com.prometheus.client_golang.prometheus.gauge.ty, #l⟩⌝ ∗
    gaugeCell l ∗
    selfRep github_com.prometheus.client_golang.prometheus.gauge
      github_com.prometheus.client_golang.prometheus.gauge.ty l n)

/-- **One of a histogram's two sets of counts** (persistent; `histogram.go`'s `histogramCounts`): the
header of its `buckets` slice is read-only, and each bucket, `sumBits` and `count` is a cell in an
invariant, holding any value: every access to them is atomic (`histogramCounts.observe`, and `Write`'s
`addAndResetCounts`, which adds the cold counts to the hot ones and resets them). -/
def histCountsOk (c : Loc) : IProp GF :=
  iprop(∃ b : GoSlice, histCountsRef go!"buckets" c ↦□ b ∗
    □ (∀ i : Int, ⌜0 ≤ i ∧ i < sint.Z b.len⌝ → inv metricN (∃ n : w64, sliceIndexRef w64 i b ↦ n)) ∗
    inv metricN (∃ n : w64, histCountsRef go!"sumBits" c ↦ n) ∗
    inv metricN (∃ n : w64, histCountsRef go!"count" c ↦ n))

/-- **A histogram the package built** (persistent; #102, 2026-12-28: until then an opaque `Prop`), what
`Observe` reads and writes of its receiver (client_golang v1.24.1, `histogram.go`, `newHistogram`), for
one without native buckets (`HistogramOpts.NativeHistogramBucketFactor` zero, `histOpts`): the upper
bounds `bs`, read-only, fewer than 35 (from 35 on `findBucket` calls `sort.SearchFloat64s`, which
Perennial does not translate); `nativeHistogramSchema` is `math.MinInt32` ("no sparse buckets"),
read-only; the counter of observations `countAndHotIdx`, whose top bit selects the hot counts, in an
invariant (`Observe` adds 1, `Write` adds `1 << 63` to swap the two, both atomically), and both counts,
their pointers read-only (`histCountsOk`). It does not say how many buckets the counts have (`Observe`
checks the index), nor anything of the exemplars (which a nil exemplar does not touch) or of the fields
only `Write` uses. -/
def histogramOk (l : Loc) : IProp GF :=
  iprop(∃ (sl : GoSlice) (bs : List w64),
    histRef go!"upperBounds" l ↦□ sl ∗ sl ↦*□ bs ∗ ⌜bs.length < 35⌝ ∗
    histRef go!"nativeHistogramSchema" l ↦□ W32 (-2147483648) ∗
    inv metricN (∃ n : w64, histRef go!"countAndHotIdx" l ↦ n) ∗
    □ (∀ i : Int, ⌜0 ≤ i ∧ i < 2⌝ → ∃ c : Loc,
      arrayIndexRef Loc i (histRef go!"counts" l) ↦□ c ∗ histCountsOk c))

/-- **A histogram the package built** (`HistogramVec.WithLabelValues`'s result, an `Observer`). -/
def isVecHist (h : GoInterfaceOk) : IProp GF :=
  iprop(∃ l : Loc, ⌜h =
      ⟨go.GoType.PointerType github_com.prometheus.client_golang.prometheus.histogram.ty, #l⟩⌝ ∗
    histogramOk l)

/-- **A histogram named `n`** (`NewHistogram`'s result). -/
def isHist (h : GoInterfaceOk) (n : GoString) : IProp GF :=
  iprop(∃ l : Loc, ⌜h =
      ⟨go.GoType.PointerType github_com.prometheus.client_golang.prometheus.histogram.ty, #l⟩⌝ ∗
    histogramOk l ∗
    selfRep github_com.prometheus.client_golang.prometheus.histogram
      github_com.prometheus.client_golang.prometheus.histogram.ty l n)

/-- **A gauge function** (`NewGaugeFunc`'s result): a `*valueFunc`, whose self-collector facts name
`n` if `n` is valid (else `NewDesc` records an error in its descriptor). -/
def isGaugeFunc (g : GoInterfaceOk) (n : GoString) : IProp GF :=
  iprop(∃ l : Loc, ⌜g =
      ⟨go.GoType.PointerType github_com.prometheus.client_golang.prometheus.valueFunc.ty, #l⟩⌝ ∗
    (⌜prometheus.nameOk n⌝ →
      selfRep github_com.prometheus.client_golang.prometheus.valueFunc
        github_com.prometheus.client_golang.prometheus.valueFunc.ty l n))

/-- **A metric vector** of struct type `V` at `v` (`*CounterVec`, `*GaugeVec`, `*HistogramVec`: each
embeds a `*MetricVec`, which embeds a `*metricMap`), named `n` (read-only facts): what its `Describe`
(`MetricVec.Describe`: `m.metricMap.Describe(ch)`, `ch <- m.desc`) reads. -/
def vecRep (V : Type) (v : Loc) (n : GoString) : IProp GF :=
  iprop(∃ mv mm p : Loc, structFieldRef V go!"MetricVec" v ↦□ mv ∗
    structFieldRef github_com.prometheus.client_golang.prometheus.MetricVec go!"metricMap" mv ↦□ mm ∗
    structFieldRef github_com.prometheus.client_golang.prometheus.metricMap go!"desc" mm ↦□ p ∗
    descAt p n)

instance gaugeCell_persistent (l : Loc) : Persistent (gaugeCell (GF := GF) l) := by
  unfold gaugeCell; infer_instance
instance isGauge_persistent (g : GoInterfaceOk) : Persistent (isGauge (GF := GF) g) := by
  unfold isGauge; infer_instance


instance counterCells_persistent (l : Loc) : Persistent (counterCells (GF := GF) l) := by
  unfold counterCells; infer_instance
instance descReturns_persistent (si : GoInterfaceOk) (p : Loc) :
    Persistent (descReturns (GF := GF) si p) := by
  unfold descReturns; infer_instance
instance descAt_persistent (p : Loc) (n : GoString) : Persistent (descAt (GF := GF) p n) := by
  unfold descAt; infer_instance
instance selfRep_persistent (S : Type) (St : go.GoType) (l : Loc) (n : GoString) :
    Persistent (selfRep (GF := GF) S St l n) := by
  unfold selfRep; infer_instance
instance isCounter_persistent (c : GoInterfaceOk) (n : GoString) :
    Persistent (isCounter (GF := GF) c n) := by
  unfold isCounter; infer_instance
instance isVecCounter_persistent (c : GoInterfaceOk) : Persistent (isVecCounter (GF := GF) c) := by
  unfold isVecCounter; infer_instance
instance isGaugeNamed_persistent (g : GoInterfaceOk) (n : GoString) :
    Persistent (isGaugeNamed (GF := GF) g n) := by
  unfold isGaugeNamed; infer_instance
instance histCountsOk_persistent (c : Loc) : Persistent (histCountsOk (GF := GF) c) := by
  unfold histCountsOk; infer_instance
instance histogramOk_persistent (l : Loc) : Persistent (histogramOk (GF := GF) l) := by
  unfold histogramOk; infer_instance
instance isVecHist_persistent (h : GoInterfaceOk) : Persistent (isVecHist (GF := GF) h) := by
  unfold isVecHist; infer_instance
instance isHist_persistent (h : GoInterfaceOk) (n : GoString) :
    Persistent (isHist (GF := GF) h n) := by
  unfold isHist; infer_instance
instance isGaugeFunc_persistent (g : GoInterfaceOk) (n : GoString) :
    Persistent (isGaugeFunc (GF := GF) g n) := by
  unfold isGaugeFunc; infer_instance
instance vecRep_persistent (V : Type) (v : Loc) (n : GoString) :
    Persistent (vecRep (GF := GF) V v n) := by
  unfold vecRep; infer_instance

end preds

end prometheus.metric
end EtcdGrove
end Perennial
