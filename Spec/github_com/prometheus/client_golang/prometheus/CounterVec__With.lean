/-
`(*prometheus.CounterVec).With(labels)` (client_golang v1.23.2, `counter.go`: `GetMetricWith`, a panic on its error).
Lean-first (#102 item 9, 2026-12-22): not proved yet. `CounterVec` is one of prometheus's trusted models and has no
`With` (`Code/github_com/prometheus/client_golang/prometheus.toml`, `trusted`); a proof takes this spec as a
hypothesis.
-/
module

public import Proof.github_com.prometheus.client_golang.prometheus.PkgInit
public import Proof.github_com.prometheus.client_golang.prometheus.Labels
public import Spec.github_com.prometheus.client_golang.prometheus.CounterVec__WithLabelValues

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI 

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `cv.With(labels)` returns the vector's counter for the labels (`counterSpec`), as `GaugeVec.With.spec`: one entry
per label name of the vector, each value valid UTF-8 (`labelMapOk`, against the names `vecLabels`), or Go panics;
the map is read at any fraction and kept. -/
abbrev prometheus.CounterVec.With.spec : Prop :=
  ∀ (cv : Loc) (labels : Loc) (ls : List GoString) (M : GMap GoString GoString) (dq : DFrac),
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗
      ⌜prometheus.vecLabels cv ls ∧ prometheus.labelMapOk ls M⌝ ∗ labels ↦${dq} M }}
    (App (Val (cv @!! go.GoType.PointerType github_com.prometheus.client_golang.prometheus.CounterVec.ty @!! go!"With"))
      (Val #labels))
  {{ (c : GoInterface), RET #c; ∃ ci : GoInterfaceOk, ⌜c = GoInterface.ok ci⌝ ∗
      prometheus.counterSpec ci ∗ labels ↦${dq} M }}

end spec

end EtcdGrove
end Perennial
