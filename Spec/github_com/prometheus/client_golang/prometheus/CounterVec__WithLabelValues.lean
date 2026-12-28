/-
`prometheus.CounterVec.WithLabelValues`: the trust boundary (`prometheus` is names-only; unit
P3b: the server's unary interceptor counts the client's requests by API version). Lean-first (no
Rocq counterpart).
-/
module

public import Proof.github_com.prometheus.client_golang.prometheus.MetricRep
public import Proof.github_com.prometheus.client_golang.prometheus.PkgInit
public import Proof.github_com.prometheus.client_golang.prometheus.Labels

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A prometheus `Counter`: `Inc()` returns, and (2026-10-23, rafthttp stage 4) `Add(x)` of a
non-negative integer converted to a float (persistent). -/
def prometheus.counterSpec (c : GoInterfaceOk) : IProp GF :=
  iprop(□ ({{ True }} (App (Val #(methods c.ty go!"Inc" c.v)) (Val #())) {{ RET #(); True }}) ∗
    □ (∀ n : w64, ⌜0 ≤ sint.Z n⌝ →
      {{ True }} (App (Val #(methods c.ty go!"Add" c.v)) (Val #(int64ToFloat64 n)))
      {{ RET #(); True }}))

instance prometheus.counterSpec_persistent (c : GoInterfaceOk) :
    Persistent (prometheus.counterSpec (GF := GF) c) := by
  unfold prometheus.counterSpec; infer_instance

/-- `cv.WithLabelValues(lvs...)`, saying which counter: the vector's `*counter`, its value cells reached only
atomically (`metric.isVecCounter`), so that a caller can use its concrete methods (grpc-prometheus's reporter
asserts it to an `ExemplarAdder`). `spec` below is what a caller that only counts needs. -/
abbrev prometheus.CounterVec.WithLabelValues.specCounter : Prop :=
  ∀ (cv : Loc) (lvs : GoSlice) (ls vs : List GoString) (dq : DFrac),
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗
      ⌜prometheus.vecLabels .counter cv ls ∧ prometheus.labelValuesOk ls vs⌝ ∗ lvs ↦*{dq} vs }}
    (App (Val (cv @!! go.GoType.PointerType github_com.prometheus.client_golang.prometheus.CounterVec.ty @!! go!"WithLabelValues"))
      (Val #lvs))
  {{ (c : GoInterface), RET #c; ∃ ci : GoInterfaceOk, ⌜c = GoInterface.ok ci⌝ ∗
      prometheus.metric.isVecCounter ci ∗ lvs ↦*{dq} vs }}

/-- `cv.WithLabelValues(lvs...)` returns the vector's counter for the labels (the interceptor's
`clientRequests` has two and is passed two), whose `Inc` returns (`counterSpec`).
Go panics (the vector's `GetMetricWith...` error) on a wrong label count or a value that is not
valid UTF-8: the premise `labelValuesOk`, against the vector's label names (`vecLabels`, from its
initializer's fact; D19l (iii), 2026-10-18); the values are read at any fraction and kept. -/
abbrev prometheus.CounterVec.WithLabelValues.spec : Prop :=
  ∀ (cv : Loc) (lvs : GoSlice) (ls vs : List GoString) (dq : DFrac),
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗
      ⌜prometheus.vecLabels .counter cv ls ∧ prometheus.labelValuesOk ls vs⌝ ∗ lvs ↦*{dq} vs }}
    (App (Val (cv @!! go.GoType.PointerType github_com.prometheus.client_golang.prometheus.CounterVec.ty @!! go!"WithLabelValues"))
      (Val #lvs))
  {{ (c : GoInterface), RET #c; ∃ ci : GoInterfaceOk, ⌜c = GoInterface.ok ci⌝ ∗
      prometheus.counterSpec ci ∗ lvs ↦*{dq} vs }}

end spec

end EtcdGrove
end Perennial
