/-
**component-base metrics' names-only methods over `opaque` bodies** (etcd-grove#94 N9a, 2026-12-15; coordinator-E
7742304004, 7742572960). `(*HistogramVec).WithContext`, whose axiom named its table entry, and the two methods its
post names (`histCtxOk`: `(*HistogramVecWithContext).WithLabelValues`, `(*exemplarHistogramVec).Observe`), are goose
`trusted` (`Code/k8s_io/component_base/metrics.toml`): each body an `opaque X.impl`
(`TrustedCode/k8s_io/component_base/metrics.lean`), to which the package's `Assumptions` pin the entries
(`MethodUnfold`). `implSpec wc wlv obs` is the spec with the three bodies in place of the entries (`histCtxOkOf`;
`histCtxOk_eq`), the axiom `implOk` is it of the three opaques, and `wp_proof` (`HistogramVec__WithContext.lean`) is
a theorem from it. Witness: `ImplOkWitness.lean`.
-/
module

public import Spec.k8s_io.component_base.metrics.HistogramVec__WithContext

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI k8s_io.component_base.metrics

section stmts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.component_base.metrics.Assumptions]

/-- `kmetrics.histCtxOk vc ls` with the bodies `wlv` (of `(*HistogramVecWithContext).WithLabelValues`) and `obs`
(of `(*exemplarHistogramVec).Observe`) in place of the table entries, as `MethodUnfold` writes them
(`kmetrics.histCtxOk_eq`). -/
def kmetrics.histCtxOkOf (wlv obs : val) (vc : Loc) (ls : List GoString) : IProp GF :=
  iprop(□ ∀ (sl : GoSlice) (vs : List GoString) (dq : DFrac),
    {{ ⌜prometheus.labelValuesOk ls vs⌝ ∗ sl ↦*{dq} vs }}
      (App (Val (λ: "arg1", wlv #vc "arg1" : val)) (Val #sl))
    {{ (o : Loc), RET #o; sl ↦*{dq} vs ∗
        □ ∀ x : w64, {{ True }}
          (App (Val (λ: "arg1", obs #o "arg1" : val)) (Val #x))
          {{ RET #(); True }} }})

/-- Under the package's `Assumptions`, `histCtxOk` is `histCtxOkOf` of the two trusted bodies. -/
theorem kmetrics.histCtxOk_eq (vc : Loc) (ls : List GoString) :
    kmetrics.histCtxOk (GF := GF) vc ls =
      kmetrics.histCtxOkOf HistogramVecWithContext.WithLabelValues.impl exemplarHistogramVec.Observe.impl vc ls := by
  simp only [kmetrics.histCtxOk, kmetrics.histCtxOkOf, method_unfold]

/-- `kmetrics.HistogramVec.WithContext.spec` of the body `wc` in place of the table entry, and of `wlv`, `obs` in
place of the entries its post (`histCtxOk`) names. -/
abbrev kmetrics.HistogramVec.WithContext.implSpec (wc wlv obs : val) : Prop :=
  ∀ (hv : Loc) (ls : List GoString) (ctx : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.component_base.metrics ∗ ⌜kmetrics.vecLabels hv ls⌝ ∗
      trace.spanValOkNil ctx }}
    (App (App (Val wc) (Val #hv)) (Val #ctx))
  {{ (vc : Loc), RET #vc; kmetrics.histCtxOkOf wlv obs vc ls }}

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.component_base.metrics.Assumptions]

include sem in
/-- The trust boundary of `(*HistogramVec).WithContext`, and of the `(*HistogramVecWithContext).WithLabelValues`
and `(*exemplarHistogramVec).Observe` its post speaks of (until etcd-grove#94 N9a the axiom
`kmetrics.HistogramVec.WithContext.wp_proof`, over the table entries); see its spec
(`Spec/k8s_io/component_base/metrics/HistogramVec__WithContext.lean`). -/
axiom kmetrics.HistogramVec.WithContext.implOk [_root_.Perennial.k8s_io.component_base.metrics.Assumptions] :
  kmetrics.HistogramVec.WithContext.implSpec (GF := GF) (hG := hG) HistogramVec.WithContext.impl
    HistogramVecWithContext.WithLabelValues.impl exemplarHistogramVec.Observe.impl

end axioms

end EtcdGrove
end Perennial
