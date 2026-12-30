/-
`prometheus.GaugeVec.WithLabelValues`: the trust boundary (`prometheus` is names-only). Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.prometheus.client_golang.prometheus.Metric
public import Proof.github_com.prometheus.client_golang.prometheus.MetricRep
public import Proof.github_com.prometheus.client_golang.prometheus.PkgInit
public import Proof.github_com.prometheus.client_golang.prometheus.Labels

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI 

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `gv.WithLabelValues(lvs...)` returns the vector's gauge for the labels (one per label: the
apply package's `alarms` has two, and passes two), whose `Inc`/`Dec`/`Add` return
(`metric.gaugeSpec`), and which is a `*gauge` with its value cell in an invariant (`metric.isGauge`:
the vector's `newMetric` makes `&gauge{...}`; prove-ps2-metrics, 2026-11-22, for `Set`, proved).
Go panics (the vector's `GetMetricWith...` error) on a wrong label count or a value that is not
valid UTF-8: the premise `labelValuesOk`, against the vector's label names (`vecLabels`, from its
initializer's fact; D19l (iii), 2026-10-18); the values are read at any fraction and kept. -/
abbrev prometheus.GaugeVec.WithLabelValues.spec : Prop :=
  ∀ (gv : Loc) (lvs : GoSlice) (ls vs : List GoString) (dq : DFrac),
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗
      ⌜prometheus.vecLabels .gauge gv ls ∧ prometheus.labelValuesOk ls vs⌝ ∗ lvs ↦*{dq} vs }}
    (App (Val (gv @!! go.GoType.PointerType github_com.prometheus.client_golang.prometheus.GaugeVec.ty @!! go!"WithLabelValues"))
      (Val #lvs))
  {{ (g : GoInterface), RET #g; ∃ gi : GoInterfaceOk, ⌜g = GoInterface.ok gi⌝ ∗
      prometheus.metric.gaugeSpec gi ∗ prometheus.metric.isGauge gi ∗ lvs ↦*{dq} vs }}

end spec

end EtcdGrove
end Perennial
