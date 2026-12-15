/-
**Witness of component-base metrics' `implOk` axiom** (etcd-grove#94 N9a, 2026-12-15): `implSpec` of concrete model
bodies for the three trusted methods, proved in every semantics instance with Lean's three axioms only, so that
reading the opaques as the models turns the axiom into a theorem (coordinator-E 7742304004, 7742502006).
-/
module

public import Proof.k8s_io.component_base.metrics.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode k8s_io.component_base.metrics

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.component_base.metrics.Assumptions]

/-- The models: `WithContext` returns its receiver, `WithLabelValues` nil, `Observe` returns. -/
theorem kmetrics.HistogramVec.WithContext.implOk_witness :
    kmetrics.HistogramVec.WithContext.implSpec (GF := GF) (hG := hG)
      (λ: "hv", λ: "ctx", "hv" : val) (λ: "vc", λ: "sl", #(null : Loc) : val) (λ: "o", λ: "x", #() : val) := by
  intro hv ls ctx
  wp_start
  iapply HΦ
  iunfold kmetrics.histCtxOkOf
  imodintro
  iintro %sl %vs %dq
  wp_start as ⟨%_, Hs⟩
  iapply HΦ
  iframe Hs
  imodintro
  iintro %x
  wp_start
  iapply HΦ
  itrivial

end witnesses

end EtcdGrove
end Perennial
