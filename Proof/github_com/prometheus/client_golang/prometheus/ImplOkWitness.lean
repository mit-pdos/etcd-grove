/-
**The witnesses of prometheus's constructor axioms** (etcd-grove#94 N1, 2026-12-15). For each
trust-boundary axiom `X.implOk : X.implSpec X.impl …` of `ImplOk.lean` (over the `opaque` body
`X.impl` of a goose-`trusted` function), `X.implOk_witness` proves `X.implSpec` of a concrete
hand-written model body, with the sealed opaque `Prop`s the statements share read by their **shared
interpretations** (`prometheus.vecLabels.interp`, `prometheus.metric.histogramOk.interp`, defined
here: what the real Go gives of them that a pure fact about a pointer can say), in every instance:
interpreting `X.impl` as the model and each sealed opaque as its interpretation turns the axiom into a
theorem. The interpretations are shared by every axiom naming the opaque (etcd-grove#94 rule G-6, the
"unit rule": all of them are witnessed under one reading, so no axiom's model is chosen alone; until
2026-12-16 the witnesses read both as `True`, which the gate's val-only rule rejected). The models are models only (never trusted, never run): as simple as makes the
triple true. A witness takes as hypotheses only the specs of translated methods (proved over their
real bodies, the `Proof/…/prometheus/<T>__<M>.lean` files), never an axiom.
-/
module

public import Proof.github_com.prometheus.client_golang.prometheus.ImplOk
public import Proof.github_com.prometheus.client_golang.prometheus.MetricLaws
public import Spec.github_com.prometheus.client_golang.prometheus.counter__Inc
public import Spec.github_com.prometheus.client_golang.prometheus.counter__Add
public import Spec.github_com.prometheus.client_golang.prometheus.gauge__Inc
public import Spec.github_com.prometheus.client_golang.prometheus.gauge__Dec
public import Spec.github_com.prometheus.client_golang.prometheus.gauge__Add
public import Spec.github_com.prometheus.client_golang.prometheus.gauge__Set
public import Spec.github_com.prometheus.client_golang.prometheus.counter__Desc
public import Spec.github_com.prometheus.client_golang.prometheus.gauge__Desc
public import Spec.github_com.prometheus.client_golang.prometheus.histogram__Desc
public import Spec.github_com.prometheus.client_golang.prometheus.valueFunc__Desc
public import Spec.github_com.prometheus.client_golang.prometheus.selfCollector__Describe
public import Spec.github_com.prometheus.client_golang.prometheus.metricMap__Describe
public import Spec.github_com.prometheus.client_golang.prometheus.MetricVec__Describe
public import Proof.github_com.cespare.xxhash.v2.ModelImpl
public import Perennial.Golang.Theory.Float

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode
open github_com.prometheus.client_golang.prometheus

section models
variable [GooseExts] [GoGlobalContext]

/-- `a == b` on strings, as goose writes a comparison in a condition. -/
def strEqE (a b : Expr) : Expr :=
  App (Val (GoInstruction (Convert go.untypedBool go.bool)))
    (App (Val (GoInstruction (GoOp GoEquals go.string))) (Pair a b))

/-- `a + b` on strings. -/
def strPlusE (a b : Expr) : Expr :=
  App (Val (GoInstruction (GoOp GoPlus go.string))) (Pair a b)

/-- The model of `BuildFQName(ns, sub, name)` (`prometheus.fqName`). -/
def fqNameImpl : val :=
  (LamV "ns" (Lam "sub" (Lam "name"
    (If (strEqE (Var "name") (Val #([] : GoString)))
      (Val #([] : GoString))
      (strPlusE
        (strPlusE
          (If (strEqE (Var "ns") (Val #([] : GoString))) (Val #([] : GoString))
            (strPlusE (Var "ns") (Val #(go!"_"))))
          (If (strEqE (Var "sub") (Val #([] : GoString))) (Val #([] : GoString))
            (strPlusE (Var "sub") (Val #(go!"_")))))
        (Var "name"))))))

/-- The model of `NewDesc(n, ...)` for a valid name without labels: a fresh `Desc` with its name,
its ID (computed by `xxhash.descIdImpl`) and no error. -/
def descNewImpl : val :=
  (LamV "n"
    (Let "id" (App (Val xxhash.descIdImpl) (Var "n"))
      (App (Val (GoInstruction (GoAlloc Desc.ty)))
        (App (Val (GoInstruction (CompositeLiteral Desc.ty)))
          (LiteralValue [
            (KeyedElement (some (KeyField go!"fqName")) (ElementExpression go.string (Var "n"))),
            (KeyedElement (some (KeyField go!"id")) (ElementExpression go.uint64 (Var "id")))])))))

/-- The model of a self-collecting metric constructor's body, the options `o` (of underlying struct
type `ot`) in scope: `n := BuildFQName(o.Namespace, o.Subsystem, o.Name)`, a fresh descriptor of `n`
(`descNewImpl`), a fresh zero metric of struct type `St` whose `desc` is it and whose embedded
`selfCollector`'s `self` is the metric itself, returned as a `*St`. -/
def newMetricE (ot St : go.GoType) : Expr :=
  Let "n" (App (App (App (Val fqNameImpl)
      (App (Val (GoInstruction (StructFieldGet ot go!"Namespace"))) (Var "o")))
      (App (Val (GoInstruction (StructFieldGet ot go!"Subsystem"))) (Var "o")))
      (App (Val (GoInstruction (StructFieldGet ot go!"Name"))) (Var "o")))
  (Let "d" (App (Val descNewImpl) (Var "n"))
  (Let "m" (App (Val (GoInstruction (GoAlloc St)))
      (App (Val (GoInstruction (GoZeroVal St))) (Val #())))
  (Seq (App (Val (GoInstruction (GoStore (go.GoType.PointerType Desc.ty))))
      (Pair (App (Val (GoInstruction (StructFieldRef St go!"desc"))) (Var "m")) (Var "d")))
  (Seq (App (Val (GoInstruction (GoStore selfCollector.ty)))
      (Pair (App (Val (GoInstruction (StructFieldRef St go!"selfCollector"))) (Var "m"))
        (App (Val (GoInstruction (CompositeLiteral selfCollector.ty)))
          (LiteralValue [(KeyedElement (some (KeyField go!"self"))
            (ElementExpression Metric.ty
              (App (Val (GoInstruction (Convert (go.GoType.PointerType St) Metric.ty))) (Var "m"))))]))))
  (App (Val (GoInstruction (Convert (go.GoType.PointerType St) go.any))) (Var "m"))))))

/-- `NewCounter`'s model. -/
def newCounterImpl : val := LamV "o" (newMetricE Opts.underlying counter.ty)

/-- `NewGauge`'s model. -/
def newGaugeImpl : val := LamV "o" (newMetricE Opts.underlying gauge.ty)

/-- `NewGaugeFunc`'s model (the function unused). -/
def newGaugeFuncImpl : val := LamV "o" (Lam "f" (newMetricE Opts.underlying valueFunc.ty))

/-- What the histograms' models do to a fresh zero `histogram` `m`: `nativeHistogramSchema` set to
`math.MinInt32` and two fresh zero `histogramCounts` in `counts`, as `newHistogram`; no upper bounds. -/
def histFillImpl : val :=
  LamV "m"
    (Seq (App (Val (GoInstruction (GoStore go.int32)))
      (Pair (App (Val (GoInstruction (StructFieldRef histogram.ty go!"nativeHistogramSchema"))) (Var "m"))
        (Val #(W32 (-2147483648)))))
    (Let "c0" (App (Val (GoInstruction (GoAlloc histogramCounts.ty)))
        (App (Val (GoInstruction (GoZeroVal histogramCounts.ty))) (Val #())))
    (Seq (App (Val (GoInstruction (GoStore (go.GoType.PointerType histogramCounts.ty))))
      (Pair (App (Val (GoInstruction (IndexRef (go.GoType.ArrayType 2 (go.GoType.PointerType histogramCounts.ty)))))
          (Pair (App (Val (GoInstruction (StructFieldRef histogram.ty go!"counts"))) (Var "m")) (Val #(W64 0))))
        (Var "c0")))
    (Let "c1" (App (Val (GoInstruction (GoAlloc histogramCounts.ty)))
        (App (Val (GoInstruction (GoZeroVal histogramCounts.ty))) (Val #())))
    (App (Val (GoInstruction (GoStore (go.GoType.PointerType histogramCounts.ty))))
      (Pair (App (Val (GoInstruction (IndexRef (go.GoType.ArrayType 2 (go.GoType.PointerType histogramCounts.ty)))))
          (Pair (App (Val (GoInstruction (StructFieldRef histogram.ty go!"counts"))) (Var "m")) (Val #(W64 1))))
        (Var "c1")))))))

/-- `NewHistogram`'s model (the buckets unused): `newMetricE`'s, its histogram filled in (`histFillImpl`). -/
def newHistogramImpl : val := LamV "o"
  (Let "n" (App (App (App (Val fqNameImpl)
      (App (Val (GoInstruction (StructFieldGet HistogramOpts.underlying go!"Namespace"))) (Var "o")))
      (App (Val (GoInstruction (StructFieldGet HistogramOpts.underlying go!"Subsystem"))) (Var "o")))
      (App (Val (GoInstruction (StructFieldGet HistogramOpts.underlying go!"Name"))) (Var "o")))
  (Let "d" (App (Val descNewImpl) (Var "n"))
  (Let "m" (App (Val (GoInstruction (GoAlloc histogram.ty)))
      (App (Val (GoInstruction (GoZeroVal histogram.ty))) (Val #())))
  (Seq (App (Val histFillImpl) (Var "m"))
  (Seq (App (Val (GoInstruction (GoStore (go.GoType.PointerType Desc.ty))))
      (Pair (App (Val (GoInstruction (StructFieldRef histogram.ty go!"desc"))) (Var "m")) (Var "d")))
  (Seq (App (Val (GoInstruction (GoStore selfCollector.ty)))
      (Pair (App (Val (GoInstruction (StructFieldRef histogram.ty go!"selfCollector"))) (Var "m"))
        (App (Val (GoInstruction (CompositeLiteral selfCollector.ty)))
          (LiteralValue [(KeyedElement (some (KeyField go!"self"))
            (ElementExpression Metric.ty
              (App (Val (GoInstruction (Convert (go.GoType.PointerType histogram.ty) Metric.ty))) (Var "m"))))]))))
  (App (Val (GoInstruction (Convert (go.GoType.PointerType histogram.ty) go.any))) (Var "m"))))))))

/-- The model of a metric vector constructor's body, the options `o` (of underlying struct type
`ot`) in scope: the descriptor of the name (as `newMetricE`'s), a fresh zero `metricMap` holding it,
a fresh zero `MetricVec` embedding that, and a fresh zero vector of struct type `V` embedding that,
returned as a `*V`. -/
def newVecE (ot V : go.GoType) : Expr :=
  Let "n" (App (App (App (Val fqNameImpl)
      (App (Val (GoInstruction (StructFieldGet ot go!"Namespace"))) (Var "o")))
      (App (Val (GoInstruction (StructFieldGet ot go!"Subsystem"))) (Var "o")))
      (App (Val (GoInstruction (StructFieldGet ot go!"Name"))) (Var "o")))
  (Let "d" (App (Val descNewImpl) (Var "n"))
  (Let "mmap" (App (Val (GoInstruction (GoAlloc metricMap.ty)))
      (App (Val (GoInstruction (GoZeroVal metricMap.ty))) (Val #())))
  (Seq (App (Val (GoInstruction (GoStore (go.GoType.PointerType Desc.ty))))
      (Pair (App (Val (GoInstruction (StructFieldRef metricMap.ty go!"desc"))) (Var "mmap")) (Var "d")))
  (Let "mvec" (App (Val (GoInstruction (GoAlloc MetricVec.ty)))
      (App (Val (GoInstruction (GoZeroVal MetricVec.ty))) (Val #())))
  (Seq (App (Val (GoInstruction (GoStore (go.GoType.PointerType metricMap.ty))))
      (Pair (App (Val (GoInstruction (StructFieldRef MetricVec.ty go!"metricMap"))) (Var "mvec"))
        (Var "mmap")))
  (Let "vec" (App (Val (GoInstruction (GoAlloc V)))
      (App (Val (GoInstruction (GoZeroVal V))) (Val #())))
  (Seq (App (Val (GoInstruction (GoStore (go.GoType.PointerType MetricVec.ty))))
      (Pair (App (Val (GoInstruction (StructFieldRef V go!"MetricVec"))) (Var "vec")) (Var "mvec")))
  (Var "vec"))))))))

/-- `NewCounterVec`'s model. -/
def newCounterVecImpl : val := LamV "o" (Lam "ls" (newVecE Opts.underlying CounterVec.ty))

/-- `NewGaugeVec`'s model. -/
def newGaugeVecImpl : val := LamV "o" (Lam "ls" (newVecE Opts.underlying GaugeVec.ty))

/-- `NewHistogramVec`'s model. -/
def newHistogramVecImpl : val := LamV "o" (Lam "ls" (newVecE HistogramOpts.underlying HistogramVec.ty))

end models

/-! ### The shared interpretations (#94 G-6)

A sealed opaque `Prop` over a `Loc` can state only what is pure: no heap fact. Each interpretation is
the strongest pure reading that the real Go gives and that every axiom naming the opaque establishes
(the constructors' posts) under its model; the axioms that only take it (the methods' premises) hold
under any reading. The axioms naming `vecLabels`: `NewCounterVec`, `NewGaugeVec`, `NewHistogramVec`
(post), `CounterVec`/`GaugeVec`/`HistogramVec.WithLabelValues`, `GaugeVec.With` (premise), and
`etcdserver`'s `init_0_implOk` (premise; its witness keeps `vecLabels` itself). Naming `histogramOk`:
`NewHistogram`, `HistogramVec.WithLabelValues` (post), `histogram.Observe` (premise). -/

/-- **The shared interpretation of `prometheus.vecLabels k v ls`**: `v` is not nil, the label
names `ls` are valid and pairwise distinct (`labelNamesOk`), and a histogram vector has no label `le`
(`histogram.go:545`, `NewHistogramVec`'s premise). Go (client_golang v1.24.1): the vector
constructors return the address of a fresh composite literal, never nil (`counter.go:214`
`return &CounterVec{`, `gauge.go:169`, `histogram.go:1199`), and a vector's label names are the ones
its `V2.NewDesc` accepted without recording an error (`desc.go:104-160`: `checkLabelName`,
`labels.go:186-187`, and "duplicate label names", `desc.go:156`), which is the constructors'
premise `labelNamesOk`. What it leaves out of the opaque's documented meaning (`Labels.lean`) is not
pure (that `v`'s `metricMap` holds a descriptor of those labels, uncurried, and makes metrics of kind `k`). -/
def prometheus.vecLabels.interp (k : prometheus.VecKind) (v : Loc) (ls : List GoString) : Prop :=
  v ≠ null ∧ prometheus.labelNamesOk ls ∧ (k = .histogram → go!"le" ∉ ls)

section modelWps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.prometheus.client_golang.prometheus.Assumptions]

theorem wp_fqNameImpl (ns sub name : GoString) :
    {{ (True : IProp GF) }}
      (App (App (App (Val fqNameImpl) (Val #ns)) (Val #sub)) (Val #name))
    {{ RET #(prometheus.fqName ns sub name); True }} := by
  wp_start
  ihave HΦ' : Φ #(prometheus.fqName ns sub name) $$ [HΦ]
  · iapply HΦ; itrivial
  wp_if_destruct
  · iExactEq HΦ'; simp [prometheus.fqName, *]
  wp_if_destruct <;> wp_if_destruct <;> (iExactEq HΦ'; simp [prometheus.fqName, *])

theorem wp_descNewImpl (n : GoString) :
    {{ (True : IProp GF) }}
      (App (Val descNewImpl) (Val #n))
    {{ (p : Loc), RET #p; prometheus.metric.descAt p n }} := by
  wp_start
  wp_apply xxhash.wp_descIdImpl
  iapply wp_fupd
  wp_alloc p as Hp
  ipersist Hp
  imodintro
  iapply HΦ
  iunfold prometheus.metric.descAt
  iexists _
  iframe Hp
  ipureintro
  exact ⟨rfl, rfl, rfl⟩

/-- A fresh zero `histogramCounts` satisfies `histCountsOk`. -/
theorem prometheus.metric.histCountsOk_zero (c : Loc) :
    c ↦ (zeroValDef : histogramCounts) ⊢ (|={⊤}=> prometheus.metric.histCountsOk c : IProp GF) := by
  iintro H
  iStructNamed H
  ipersist buckets
  imod inv_alloc prometheus.metric.metricN ⊤ (∃ b : w64, prometheus.metric.histCountsRef go!"sumBits" c ↦ b)
    $$ [sumBits] with #Hs
  · inext; iexists _; iexact sumBits
  imod inv_alloc prometheus.metric.metricN ⊤ (∃ b : w64, prometheus.metric.histCountsRef go!"count" c ↦ b)
    $$ [count] with #Hc
  · inext; iexists _; iexact count
  imodintro
  iunfold prometheus.metric.histCountsOk
  iexists _
  iframe #
  imodintro
  iintro %i %Hi
  exfalso
  have h0 : sint.Z (zeroValDef : histogramCounts).buckets'.len = 0 := rfl
  rw [h0] at Hi
  omega

/-- `histFillImpl` on a fresh zero histogram's fields. -/
theorem wp_histFillImpl (m : Loc) :
    {{ prometheus.metric.histRef go!"nativeHistogramSchema" m ↦ (zeroValDef : w32) ∗
        prometheus.metric.histRef go!"counts" m ↦ (zeroValDef : GoArray Loc 2) ∗
        prometheus.metric.histRef go!"upperBounds" m ↦ (zeroValDef : GoSlice) ∗
        (prometheus.metric.histRef go!"countAndHotIdx" m ↦ (zeroValDef : w64) : IProp GF) }}
      (App (Val histFillImpl) (Val #m))
    {{ RET #(); prometheus.metric.histogramOk m }} := by
  wp_start as ⟨Hsch, Hcs, Hub, Hidx⟩
  iapply wp_fupd
  icases array_acc _ (sint.Z (W64 0)) _ _ _ (null : Loc) (by decide) rfl $$ Hcs with ⟨He, Hback⟩
  wp_auto
  ihave Hcs := Hback $$ He
  icases array_acc _ (sint.Z (W64 1)) _ _ _ (null : Loc) (by decide) rfl $$ Hcs with ⟨He, Hback⟩
  wp_auto
  ihave Hcs := Hback $$ He
  imod prometheus.metric.histCountsOk_zero c0_ptr $$ c0 with #Hk0
  imod prometheus.metric.histCountsOk_zero c1_ptr $$ c1 with #Hk1
  imod inv_alloc prometheus.metric.metricN ⊤ (∃ b : w64, prometheus.metric.histRef go!"countAndHotIdx" m ↦ b)
    $$ [Hidx] with #Hi
  · inext; iexists _; iexact Hidx
  ipersist Hsch
  ipersist Hub
  ipersist Hcs
  imodintro
  iapply HΦ
  iunfold prometheus.metric.histogramOk
  iexists slice.nil, []
  iframe Hub Hsch Hi
  isplitr
  · iapply ownSlice_nil
  isplitr
  · ipureintro; decide
  imodintro
  iintro %i %Hir
  have h01 : i = 0 ∨ i = 1 := by omega
  rcases h01 with rfl | rfl
  · iexists c0_ptr
    iframe Hk0
    icases array_acc _ 0 _ _ _ c0_ptr (by decide) rfl $$ Hcs with ⟨He, -⟩
    iexact He
  · iexists c1_ptr
    iframe Hk1
    icases array_acc _ 1 _ _ _ c1_ptr (by decide) rfl $$ Hcs with ⟨He, -⟩
    iexact He

end modelWps

section witnessesG
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.prometheus.client_golang.prometheus.Assumptions]

/-- `HistogramVec.WithLabelValues`'s model: a fresh `histogram` (`histFillImpl`), as a `*histogram`. -/
theorem prometheus.HistogramVec.WithLabelValues.implOk_witness :
    prometheus.HistogramVec.WithLabelValues.implSpec (GF := GF) (hG := hG)
      (λ: "hv", λ: "lvs",
        let: "h" := (GoAlloc histogram.ty) (GoZeroVal histogram.ty #()) in
        histFillImpl "h" ;;
        (Convert (go.GoType.PointerType histogram.ty) go.any) "h" : val)
      prometheus.vecLabels.interp := by
  intro hv lvs ls vs dq
  wp_start as ⟨_, Hs⟩
  wp_auto
  iStructNamed h
  wp_apply (wp_histFillImpl h_ptr) $$ [$nativeHistogramSchema $counts $upperBounds $countAndHotIdx] as #Hok
  try wp_auto
  iapply HΦ
  iexists h_ptr
  iframe Hs Hok
  ipureintro
  rfl

/-- `CounterVec.WithLabelValues`'s model: a fresh zero `counter`, as a `*counter`; its value cells
go into invariants (`counterCells`). -/
theorem prometheus.CounterVec.WithLabelValues.implOk_witness :
    prometheus.CounterVec.WithLabelValues.implSpec (GF := GF) (hG := hG)
      (λ: "cv", λ: "lvs",
        let: "c" := (GoAlloc counter.ty) (GoZeroVal counter.ty #()) in
        (Convert (go.GoType.PointerType counter.ty) go.any) "c" : val)
      prometheus.vecLabels.interp := by
  intro cv lvs ls vs dq
  wp_start as ⟨_, Hs⟩
  iapply wp_fupd
  wp_auto
  iStructNamed c
  imod inv_alloc prometheus.metric.metricN ⊤ (∃ b : w64, prometheus.metric.counterBits c_ptr ↦ b)
    $$ [valBits] with #Hb
  · inext; iexists _; iexact valBits
  imod inv_alloc prometheus.metric.metricN ⊤ (∃ i : w64, prometheus.metric.counterInt c_ptr ↦ i)
    $$ [valInt] with #Hi
  · inext; iexists _; iexact valInt
  imodintro
  iapply HΦ
  iexists ⟨go.GoType.PointerType counter.ty, #c_ptr⟩
  iframe Hs
  isplitr
  · ipureintro; rfl
  iunfold prometheus.metric.isVecCounter
  iexists c_ptr
  isplitr
  · ipureintro; rfl
  iunfold prometheus.metric.counterCells; isplitl; iexact Hb; iexact Hi

/-- `GaugeVec.WithLabelValues`'s model: a fresh zero `gauge`, as a `*gauge`; its value cell goes
into an invariant (`isGauge`), and `Inc`/`Dec`/`Add` (translated) return on it. -/
theorem prometheus.GaugeVec.WithLabelValues.implOk_witness
    (wp_Inc : prometheus.gauge.Inc.spec (GF := GF) (hG := hG))
    (wp_Dec : prometheus.gauge.Dec.spec (GF := GF) (hG := hG))
    (wp_Add : prometheus.gauge.Add.spec (GF := GF) (hG := hG)) :
    prometheus.GaugeVec.WithLabelValues.implSpec (GF := GF) (hG := hG)
      (λ: "gv", λ: "lvs",
        let: "g" := (GoAlloc gauge.ty) (GoZeroVal gauge.ty #()) in
        (Convert (go.GoType.PointerType gauge.ty) go.any) "g" : val)
      prometheus.vecLabels.interp := by
  intro gv lvs ls vs dq
  wp_start as ⟨_, Hs⟩
  iapply wp_fupd
  wp_auto
  iStructNamed g
  imod inv_alloc prometheus.metric.metricN ⊤ (∃ b : w64, prometheus.metric.gaugeBits g_ptr ↦ b)
    $$ [valBits] with #Hb
  · inext; iexists _; iexact valBits
  ihave #Hg : prometheus.metric.isGauge ⟨go.GoType.PointerType gauge.ty, #g_ptr⟩ $$ []
  · iunfold prometheus.metric.isGauge; iexists g_ptr; isplitr
    · ipureintro; rfl
    iunfold prometheus.metric.gaugeCell; iexact Hb
  imodintro
  iapply HΦ
  iexists ⟨go.GoType.PointerType gauge.ty, #g_ptr⟩
  isplitr
  · ipureintro; rfl
  iframe Hs
  isplitr
  · iapply prometheus.metric.gaugeSpec_of_isGauge wp_Inc wp_Dec wp_Add $$ [Hpkg] [Hg]
    · iexact Hpkg
    · iexact Hg
  iexact Hg

end witnessesG

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.prometheus.client_golang.prometheus.Assumptions]

/-- `CounterVec.With`'s model, as `CounterVec.WithLabelValues`'s: a fresh zero `counter`, as a `*counter`; its value cells
go into invariants (`counterCells`), and `Inc`/`Add` (translated) return on them. -/
theorem prometheus.CounterVec.With.implOk_witness
    (wp_Inc : prometheus.counter.Inc.spec (GF := GF) (hG := hG))
    (wp_Add : prometheus.counter.Add.spec (GF := GF) (hG := hG)) :
    prometheus.CounterVec.With.implSpec (GF := GF) (hG := hG)
      (λ: "cv", λ: "labels",
        let: "c" := (GoAlloc counter.ty) (GoZeroVal counter.ty #()) in
        (Convert (go.GoType.PointerType counter.ty) go.any) "c" : val)
      prometheus.vecLabels.interp := by
  intro cv labels ls M dq
  wp_start as ⟨_, Hs⟩
  iapply wp_fupd
  wp_auto
  iStructNamed c
  imod inv_alloc prometheus.metric.metricN ⊤ (∃ b : w64, prometheus.metric.counterBits c_ptr ↦ b)
    $$ [valBits] with #Hb
  · inext; iexists _; iexact valBits
  imod inv_alloc prometheus.metric.metricN ⊤ (∃ i : w64, prometheus.metric.counterInt c_ptr ↦ i)
    $$ [valInt] with #Hi
  · inext; iexists _; iexact valInt
  ihave #Hcells : prometheus.metric.counterCells c_ptr $$ []
  · iunfold prometheus.metric.counterCells; isplitl; iexact Hb; iexact Hi
  imodintro
  iapply HΦ
  iexists ⟨go.GoType.PointerType counter.ty, #c_ptr⟩
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hs
  iunfold prometheus.counterSpec
  isplitr
  · imodintro
    iintro %Φ'
    imodintro
    iintro _ HΦ'
    dsimp only
    wp_apply wp_Inc $$ [$Hcells]
    iapply HΦ'
    try itrivial
  · imodintro
    iintro %n %Hn %Φ'
    imodintro
    iintro _ HΦ'
    dsimp only
    wp_apply (wp_Add c_ptr _ (int64ToFloat64_sign_clear n Hn)) $$ [$Hcells]
    iapply HΦ'
    try itrivial

/-- `GaugeVec.With`'s model: as `GaugeVec.WithLabelValues`'s, whose `Set` (translated) returns. -/
theorem prometheus.GaugeVec.With.implOk_witness
    (wp_Set : prometheus.gauge.Set.spec (GF := GF) (hG := hG)) :
    prometheus.GaugeVec.With.implSpec (GF := GF) (hG := hG)
      (λ: "gv", λ: "labels",
        let: "g" := (GoAlloc gauge.ty) (GoZeroVal gauge.ty #()) in
        (Convert (go.GoType.PointerType gauge.ty) go.any) "g" : val)
      prometheus.vecLabels.interp := by
  intro gv labels ls M dq
  wp_start as ⟨_, Hm⟩
  iapply wp_fupd
  wp_auto
  iStructNamed g
  imod inv_alloc prometheus.metric.metricN ⊤ (∃ b : w64, prometheus.metric.gaugeBits g_ptr ↦ b)
    $$ [valBits] with #Hb
  · inext; iexists _; iexact valBits
  ihave #Hg : prometheus.metric.isGauge ⟨go.GoType.PointerType gauge.ty, #g_ptr⟩ $$ []
  · iunfold prometheus.metric.isGauge; iexists g_ptr; isplitr
    · ipureintro; rfl
    iunfold prometheus.metric.gaugeCell; iexact Hb
  imodintro
  iapply HΦ
  iexists ⟨go.GoType.PointerType gauge.ty, #g_ptr⟩
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hm
  iapply prometheus.metric.gaugeSetSpec_of_isGauge wp_Set $$ [Hpkg] [Hg]
  · iexact Hpkg
  · iexact Hg

/-- A `*counter` with its self-collector facts describes its descriptor. -/
theorem prometheus.counter.collectorName_of_selfRep
    (wp_Desc : prometheus.counter.Desc.spec (GF := GF) (hG := hG))
    (wp_Describe : prometheus.selfCollector.Describe.spec (GF := GF) (hG := hG))
    (l : Loc) (n : GoString) :
    prometheus.metric.selfRep (GF := GF) counter counter.ty l n -∗
      prometheus.collectorName ⟨go.GoType.PointerType counter.ty, #l⟩ n := by
  iintro #Hr
  iunfold prometheus.metric.selfRep at Hr
  icases Hr with ⟨#Hself, %p, #Hd, #Hp⟩
  iunfold prometheus.metric.descAt at Hp
  icases Hp with ⟨%d, #Hpd, %Hfacts⟩
  iunfold prometheus.collectorName
  iexists p, d
  isplitr
  · iexact Hpd
  isplitr
  · ipureintro; exact Hfacts
  iunfold prometheus.describes
  imodintro
  iintro %γ %ch %P %R %sent Hspsc HP Hprod
  dsimp only
  ihave HP1 := BigSepL.bigSepL_singleton $$ HP
  ihave #Hdr : prometheus.metric.descReturns ⟨go.GoType.PointerType counter.ty, #l⟩ p $$ []
  · iunfold prometheus.metric.descReturns
    imodintro
    iintro %Φ HΦ
    dsimp only
    wp_apply wp_Desc $$ [$Hd]
    iexact HΦ
  wp_method_call
  wp_call
  wp_apply wp_Describe $$ [$Hself $Hdr $Hspsc $Hprod HP1] as Hprod
  · iExactEq HP1; congr 1
  iframe Hprod
  ipureintro; rfl

/-- A `*gauge` with its self-collector facts describes its descriptor. -/
theorem prometheus.gauge.collectorName_of_selfRep
    (wp_Desc : prometheus.gauge.Desc.spec (GF := GF) (hG := hG))
    (wp_Describe : prometheus.selfCollector.Describe.spec (GF := GF) (hG := hG))
    (l : Loc) (n : GoString) :
    prometheus.metric.selfRep (GF := GF) gauge gauge.ty l n -∗
      prometheus.collectorName ⟨go.GoType.PointerType gauge.ty, #l⟩ n := by
  iintro #Hr
  iunfold prometheus.metric.selfRep at Hr
  icases Hr with ⟨#Hself, %p, #Hd, #Hp⟩
  iunfold prometheus.metric.descAt at Hp
  icases Hp with ⟨%d, #Hpd, %Hfacts⟩
  iunfold prometheus.collectorName
  iexists p, d
  isplitr
  · iexact Hpd
  isplitr
  · ipureintro; exact Hfacts
  iunfold prometheus.describes
  imodintro
  iintro %γ %ch %P %R %sent Hspsc HP Hprod
  dsimp only
  ihave HP1 := BigSepL.bigSepL_singleton $$ HP
  ihave #Hdr : prometheus.metric.descReturns ⟨go.GoType.PointerType gauge.ty, #l⟩ p $$ []
  · iunfold prometheus.metric.descReturns
    imodintro
    iintro %Φ HΦ
    dsimp only
    wp_apply wp_Desc $$ [$Hd]
    iexact HΦ
  wp_method_call
  wp_call
  wp_apply wp_Describe $$ [$Hself $Hdr $Hspsc $Hprod HP1] as Hprod
  · iExactEq HP1; congr 1
  iframe Hprod
  ipureintro; rfl

/-- A `*histogram` with its self-collector facts describes its descriptor. -/
theorem prometheus.histogram.collectorName_of_selfRep
    (wp_Desc : prometheus.histogram.Desc.spec (GF := GF) (hG := hG))
    (wp_Describe : prometheus.selfCollector.Describe.spec (GF := GF) (hG := hG))
    (l : Loc) (n : GoString) :
    prometheus.metric.selfRep (GF := GF) histogram histogram.ty l n -∗
      prometheus.collectorName ⟨go.GoType.PointerType histogram.ty, #l⟩ n := by
  iintro #Hr
  iunfold prometheus.metric.selfRep at Hr
  icases Hr with ⟨#Hself, %p, #Hd, #Hp⟩
  iunfold prometheus.metric.descAt at Hp
  icases Hp with ⟨%d, #Hpd, %Hfacts⟩
  iunfold prometheus.collectorName
  iexists p, d
  isplitr
  · iexact Hpd
  isplitr
  · ipureintro; exact Hfacts
  iunfold prometheus.describes
  imodintro
  iintro %γ %ch %P %R %sent Hspsc HP Hprod
  dsimp only
  ihave HP1 := BigSepL.bigSepL_singleton $$ HP
  ihave #Hdr : prometheus.metric.descReturns ⟨go.GoType.PointerType histogram.ty, #l⟩ p $$ []
  · iunfold prometheus.metric.descReturns
    imodintro
    iintro %Φ HΦ
    dsimp only
    wp_apply wp_Desc $$ [$Hd]
    iexact HΦ
  wp_method_call
  wp_call
  wp_apply wp_Describe $$ [$Hself $Hdr $Hspsc $Hprod HP1] as Hprod
  · iExactEq HP1; congr 1
  iframe Hprod
  ipureintro; rfl

/-- A `*valueFunc` with its self-collector facts describes its descriptor. -/
theorem prometheus.valueFunc.collectorName_of_selfRep
    (wp_Desc : prometheus.valueFunc.Desc.spec (GF := GF) (hG := hG))
    (wp_Describe : prometheus.selfCollector.Describe.spec (GF := GF) (hG := hG))
    (l : Loc) (n : GoString) :
    prometheus.metric.selfRep (GF := GF) valueFunc valueFunc.ty l n -∗
      prometheus.collectorName ⟨go.GoType.PointerType valueFunc.ty, #l⟩ n := by
  iintro #Hr
  iunfold prometheus.metric.selfRep at Hr
  icases Hr with ⟨#Hself, %p, #Hd, #Hp⟩
  iunfold prometheus.metric.descAt at Hp
  icases Hp with ⟨%d, #Hpd, %Hfacts⟩
  iunfold prometheus.collectorName
  iexists p, d
  isplitr
  · iexact Hpd
  isplitr
  · ipureintro; exact Hfacts
  iunfold prometheus.describes
  imodintro
  iintro %γ %ch %P %R %sent Hspsc HP Hprod
  dsimp only
  ihave HP1 := BigSepL.bigSepL_singleton $$ HP
  ihave #Hdr : prometheus.metric.descReturns ⟨go.GoType.PointerType valueFunc.ty, #l⟩ p $$ []
  · iunfold prometheus.metric.descReturns
    imodintro
    iintro %Φ HΦ
    dsimp only
    wp_apply wp_Desc $$ [$Hd]
    iexact HΦ
  wp_method_call
  wp_call
  wp_apply wp_Describe $$ [$Hself $Hdr $Hspsc $Hprod HP1] as Hprod
  · iExactEq HP1; congr 1
  iframe Hprod
  ipureintro; rfl

/-- A `*CounterVec` with its vector facts describes its descriptor. -/
theorem prometheus.CounterVec.collectorName_of_vecRep
    (wp_Describe : prometheus.MetricVec.Describe.spec (GF := GF) (hG := hG))
    (v : Loc) (n : GoString) :
    prometheus.metric.vecRep (GF := GF) CounterVec v n -∗
      prometheus.collectorName (interface.mk (go.GoType.PointerType CounterVec.ty) #v) n := by
  iintro #Hr
  iunfold prometheus.metric.vecRep at Hr
  icases Hr with ⟨%mv, %mm, %p, #Hmv, #Hmm, #Hd, #Hp⟩
  iunfold prometheus.metric.descAt at Hp
  icases Hp with ⟨%d, #Hpd, %Hfacts⟩
  iunfold prometheus.collectorName
  iexists p, d
  isplitr
  · iexact Hpd
  isplitr
  · ipureintro; exact Hfacts
  iunfold prometheus.describes
  imodintro
  iintro %γ %ch %P %R %sent Hspsc HP Hprod
  dsimp only
  ihave HP1 := BigSepL.bigSepL_singleton $$ HP
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_Describe $$ [$Hmm $Hd $Hspsc $Hprod HP1] as Hprod
  · iExactEq HP1; congr 1
  iframe Hprod
  ipureintro; rfl

/-- A `*GaugeVec` with its vector facts describes its descriptor. -/
theorem prometheus.GaugeVec.collectorName_of_vecRep
    (wp_Describe : prometheus.MetricVec.Describe.spec (GF := GF) (hG := hG))
    (v : Loc) (n : GoString) :
    prometheus.metric.vecRep (GF := GF) GaugeVec v n -∗
      prometheus.collectorName (interface.mk (go.GoType.PointerType GaugeVec.ty) #v) n := by
  iintro #Hr
  iunfold prometheus.metric.vecRep at Hr
  icases Hr with ⟨%mv, %mm, %p, #Hmv, #Hmm, #Hd, #Hp⟩
  iunfold prometheus.metric.descAt at Hp
  icases Hp with ⟨%d, #Hpd, %Hfacts⟩
  iunfold prometheus.collectorName
  iexists p, d
  isplitr
  · iexact Hpd
  isplitr
  · ipureintro; exact Hfacts
  iunfold prometheus.describes
  imodintro
  iintro %γ %ch %P %R %sent Hspsc HP Hprod
  dsimp only
  ihave HP1 := BigSepL.bigSepL_singleton $$ HP
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_Describe $$ [$Hmm $Hd $Hspsc $Hprod HP1] as Hprod
  · iExactEq HP1; congr 1
  iframe Hprod
  ipureintro; rfl

/-- A `*HistogramVec` with its vector facts describes its descriptor. -/
theorem prometheus.HistogramVec.collectorName_of_vecRep
    (wp_Describe : prometheus.MetricVec.Describe.spec (GF := GF) (hG := hG))
    (v : Loc) (n : GoString) :
    prometheus.metric.vecRep (GF := GF) HistogramVec v n -∗
      prometheus.collectorName (interface.mk (go.GoType.PointerType HistogramVec.ty) #v) n := by
  iintro #Hr
  iunfold prometheus.metric.vecRep at Hr
  icases Hr with ⟨%mv, %mm, %p, #Hmv, #Hmm, #Hd, #Hp⟩
  iunfold prometheus.metric.descAt at Hp
  icases Hp with ⟨%d, #Hpd, %Hfacts⟩
  iunfold prometheus.collectorName
  iexists p, d
  isplitr
  · iexact Hpd
  isplitr
  · ipureintro; exact Hfacts
  iunfold prometheus.describes
  imodintro
  iintro %γ %ch %P %R %sent Hspsc HP Hprod
  dsimp only
  ihave HP1 := BigSepL.bigSepL_singleton $$ HP
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_Describe $$ [$Hmm $Hd $Hspsc $Hprod HP1] as Hprod
  · iExactEq HP1; congr 1
  iframe Hprod
  ipureintro; rfl

/-- `NewCounter`'s model (`newCounterImpl`): a fresh `*counter` with its descriptor. -/
theorem prometheus.NewCounter.implOk_witness
    (wp_Inc : prometheus.counter.Inc.spec (GF := GF) (hG := hG))
    (wp_Add : prometheus.counter.Add.spec (GF := GF) (hG := hG))
    (wp_Desc : prometheus.counter.Desc.spec (GF := GF) (hG := hG))
    (wp_Describe : prometheus.selfCollector.Describe.spec (GF := GF) (hG := hG)) :
    prometheus.NewCounter.implSpec (GF := GF) (hG := hG) newCounterImpl := by
  intro o ns sub name help Ho _
  subst Ho
  wp_start
  iapply wp_fupd
  wp_apply wp_fqNameImpl
  wp_apply wp_descNewImpl as %p #Hp
  iStructNamed m
  iStructNamed selfCollector
  ipersist self
  ipersist desc
  imod inv_alloc prometheus.metric.metricN ⊤ (∃ b : w64, prometheus.metric.counterBits m_ptr ↦ b)
    $$ [valBits] with #Hb
  · inext; iexists _; iexact valBits
  imod inv_alloc prometheus.metric.metricN ⊤ (∃ i : w64, prometheus.metric.counterInt m_ptr ↦ i)
    $$ [valInt] with #Hi
  · inext; iexists _; iexact valInt
  ihave #Hcells : prometheus.metric.counterCells m_ptr $$ []
  · iunfold prometheus.metric.counterCells; isplitl; iexact Hb; iexact Hi
  ihave #Hrep : prometheus.metric.selfRep counter counter.ty m_ptr (prometheus.fqName ns sub name) $$ []
  · iunfold prometheus.metric.selfRep
    isplitr
    · iexact self
    iexists p
    isplitr
    · iexact desc
    iexact Hp
  imodintro
  iapply HΦ
  isplitr
  · ipureintro; rfl
  isplitr
  · iunfold prometheus.metric.counterSpec
    isplitr
    · imodintro
      iintro %Φ'
      imodintro
      iintro _ HΦ'
      dsimp only
      wp_apply wp_Inc $$ [$Hcells]
      iapply HΦ'
      try itrivial
    isplitr
    · imodintro
      iintro %n %Φ'
      imodintro
      iintro _ HΦ'
      dsimp only
      wp_apply (wp_Add m_ptr _ (uint64ToFloat64_sign_clear n)) $$ [$Hcells]
      iapply HΦ'
      try itrivial
    · imodintro
      iintro %n %Hn %Φ'
      imodintro
      iintro _ HΦ'
      dsimp only
      wp_apply (wp_Add m_ptr _ (int64ToFloat64_sign_clear n Hn)) $$ [$Hcells]
      iapply HΦ'
      try itrivial
  iapply prometheus.counter.collectorName_of_selfRep wp_Desc wp_Describe $$ [Hrep]
  iexact Hrep

/-- `NewGauge`'s model (`newGaugeImpl`): a fresh `*gauge` with its descriptor. -/
theorem prometheus.NewGauge.implOk_witness
    (wp_Desc : prometheus.gauge.Desc.spec (GF := GF) (hG := hG))
    (wp_Describe : prometheus.selfCollector.Describe.spec (GF := GF) (hG := hG)) :
    prometheus.NewGauge.implSpec (GF := GF) (hG := hG) newGaugeImpl := by
  intro o ns sub name help Ho _
  subst Ho
  wp_start
  iapply wp_fupd
  wp_apply wp_fqNameImpl
  wp_apply wp_descNewImpl as %p #Hp
  iStructNamed m
  iStructNamed selfCollector
  ipersist self
  ipersist desc
  imod inv_alloc prometheus.metric.metricN ⊤ (∃ b : w64, prometheus.metric.gaugeBits m_ptr ↦ b)
    $$ [valBits] with #Hb
  · inext; iexists _; iexact valBits
  ihave #Hrep : prometheus.metric.selfRep gauge gauge.ty m_ptr (prometheus.fqName ns sub name) $$ []
  · iunfold prometheus.metric.selfRep
    isplitr
    · iexact self
    iexists p
    isplitr
    · iexact desc
    iexact Hp
  imodintro
  iapply HΦ
  isplitr
  · iunfold prometheus.metric.isGauge
    iexists m_ptr
    isplitr
    · ipureintro; rfl
    iunfold prometheus.metric.gaugeCell; iexact Hb
  iapply prometheus.gauge.collectorName_of_selfRep wp_Desc wp_Describe $$ [Hrep]
  iexact Hrep

/-- `NewGaugeFunc`'s model (`newGaugeFuncImpl`): a fresh `*valueFunc` with its descriptor (valid
whatever the name). -/
theorem prometheus.NewGaugeFunc.implOk_witness
    (wp_Desc : prometheus.valueFunc.Desc.spec (GF := GF) (hG := hG))
    (wp_Describe : prometheus.selfCollector.Describe.spec (GF := GF) (hG := hG)) :
    prometheus.NewGaugeFunc.implSpec (GF := GF) (hG := hG) newGaugeFuncImpl := by
  intro o ns sub name help f Ho
  subst Ho
  wp_start
  iapply wp_fupd
  wp_apply wp_fqNameImpl
  wp_apply wp_descNewImpl as %p #Hp
  iStructNamed m
  iStructNamed selfCollector
  ipersist self
  ipersist desc
  ihave #Hrep : prometheus.metric.selfRep valueFunc valueFunc.ty m_ptr
      (prometheus.fqName ns sub name) $$ []
  · iunfold prometheus.metric.selfRep
    isplitr
    · iexact self
    iexists p
    isplitr
    · iexact desc
    iexact Hp
  imodintro
  iapply HΦ
  isplitr
  · ipureintro; rfl
  iintro _
  iapply prometheus.valueFunc.collectorName_of_selfRep wp_Desc wp_Describe $$ [Hrep]
  iexact Hrep

/-- `NewHistogram`'s model (`newHistogramImpl`): a fresh `*histogram` with its descriptor. -/
theorem prometheus.NewHistogram.implOk_witness
    (wp_Desc : prometheus.histogram.Desc.spec (GF := GF) (hG := hG))
    (wp_Describe : prometheus.selfCollector.Describe.spec (GF := GF) (hG := hG)) :
    prometheus.NewHistogram.implSpec (GF := GF) (hG := hG) newHistogramImpl := by
  intro o ns sub name help s bs dq Ho _ _
  subst Ho
  wp_start as _
  iapply wp_fupd
  wp_apply wp_fqNameImpl
  wp_apply wp_descNewImpl as %p #Hp
  iStructNamed m
  wp_apply (wp_histFillImpl m_ptr) $$ [$nativeHistogramSchema $counts $upperBounds $countAndHotIdx] as #Hok
  iStructNamed selfCollector
  ipersist self
  ipersist desc
  ihave #Hrep : prometheus.metric.selfRep histogram histogram.ty m_ptr
      (prometheus.fqName ns sub name) $$ []
  · iunfold prometheus.metric.selfRep
    isplitr
    · iexact self
    iexists p
    isplitr
    · iexact desc
    iexact Hp
  imodintro
  iapply HΦ
  iexists m_ptr
  iframe Hok
  isplitr
  · ipureintro; rfl
  iapply prometheus.histogram.collectorName_of_selfRep wp_Desc wp_Describe $$ [Hrep]
  iexact Hrep

/-- `NewCounterVec`'s model (`newCounterVecImpl`): a fresh `*CounterVec` with its descriptor. -/
theorem prometheus.NewCounterVec.implOk_witness
    (wp_Describe : prometheus.MetricVec.Describe.spec (GF := GF) (hG := hG)) :
    prometheus.NewCounterVec.implSpec (GF := GF) (hG := hG) newCounterVecImpl prometheus.vecLabels.interp := by
  intro o ns sub name help ls s dq Ho _ Hls
  subst Ho
  wp_start as _
  iapply wp_fupd
  wp_apply wp_fqNameImpl
  wp_apply wp_descNewImpl as %p #Hp
  iStructNamed mmap
  iStructNamed mvec
  icases typedPointsto_not_null_dup _ _ _ $$ vec with ⟨vec, %Hnn⟩
  iStructNamed vec
  ipersist desc
  ipersist metricMap
  ipersist MetricVec
  ihave #Hrep : prometheus.metric.vecRep CounterVec vec_ptr (prometheus.fqName ns sub name) $$ []
  · iunfold prometheus.metric.vecRep
    iexists mvec_ptr, mmap_ptr, p
    iframe MetricVec metricMap desc Hp
  imodintro
  iapply HΦ
  isplitr
  · ipureintro; exact ⟨Hnn, Hls, nofun⟩
  iapply prometheus.CounterVec.collectorName_of_vecRep wp_Describe $$ [Hrep]
  iexact Hrep

/-- `NewGaugeVec`'s model (`newGaugeVecImpl`): a fresh `*GaugeVec` with its descriptor. -/
theorem prometheus.NewGaugeVec.implOk_witness
    (wp_Describe : prometheus.MetricVec.Describe.spec (GF := GF) (hG := hG)) :
    prometheus.NewGaugeVec.implSpec (GF := GF) (hG := hG) newGaugeVecImpl prometheus.vecLabels.interp := by
  intro o ns sub name help ls s dq Ho _ Hls
  subst Ho
  wp_start as _
  iapply wp_fupd
  wp_apply wp_fqNameImpl
  wp_apply wp_descNewImpl as %p #Hp
  iStructNamed mmap
  iStructNamed mvec
  icases typedPointsto_not_null_dup _ _ _ $$ vec with ⟨vec, %Hnn⟩
  iStructNamed vec
  ipersist desc
  ipersist metricMap
  ipersist MetricVec
  ihave #Hrep : prometheus.metric.vecRep GaugeVec vec_ptr (prometheus.fqName ns sub name) $$ []
  · iunfold prometheus.metric.vecRep
    iexists mvec_ptr, mmap_ptr, p
    iframe MetricVec metricMap desc Hp
  imodintro
  iapply HΦ
  isplitr
  · ipureintro; exact ⟨Hnn, Hls, nofun⟩
  iapply prometheus.GaugeVec.collectorName_of_vecRep wp_Describe $$ [Hrep]
  iexact Hrep

/-- `NewHistogramVec`'s model (`newHistogramVecImpl`): a fresh `*HistogramVec` with its descriptor. -/
theorem prometheus.NewHistogramVec.implOk_witness
    (wp_Describe : prometheus.MetricVec.Describe.spec (GF := GF) (hG := hG)) :
    prometheus.NewHistogramVec.implSpec (GF := GF) (hG := hG) newHistogramVecImpl prometheus.vecLabels.interp := by
  intro o ns sub name help bk bs ls s dq dq' Ho _ Hls _ Hle
  subst Ho
  wp_start as _
  iapply wp_fupd
  wp_apply wp_fqNameImpl
  wp_apply wp_descNewImpl as %p #Hp
  iStructNamed mmap
  iStructNamed mvec
  icases typedPointsto_not_null_dup _ _ _ $$ vec with ⟨vec, %Hnn⟩
  iStructNamed vec
  ipersist desc
  ipersist metricMap
  ipersist MetricVec
  ihave #Hrep : prometheus.metric.vecRep HistogramVec vec_ptr (prometheus.fqName ns sub name) $$ []
  · iunfold prometheus.metric.vecRep
    iexists mvec_ptr, mmap_ptr, p
    iframe MetricVec metricMap desc Hp
  imodintro
  iapply HΦ
  isplitr
  · ipureintro; exact ⟨Hnn, Hls, fun _ => Hle⟩
  iapply prometheus.HistogramVec.collectorName_of_vecRep wp_Describe $$ [Hrep]
  iexact Hrep

end witnesses

end EtcdGrove
end Perennial
