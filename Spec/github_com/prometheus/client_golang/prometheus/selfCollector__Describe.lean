/-
`prometheus.selfCollector.Describe` (client_golang v1.24.1, `collector.go:113`: `ch <- c.self.Desc()`),
with its body (#94 N1, 2026-12-15).
-/
module

public import Proof.github_com.prometheus.client_golang.prometheus.MetricRep
public import Perennial.Golang.Theory.Chan.Idioms.Spsc

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.prometheus.client_golang.prometheus.Assumptions]

/-- `c.Describe(ch)` on an SPSC channel of descriptor pointers: it calls its `self`'s `Desc()` (any
metric whose `Desc` returns `p`) and sends `p`. -/
abbrev prometheus.selfCollector.Describe.spec : Prop :=
  ∀ (sc : Loc) (si : GoInterfaceOk) (p : Loc) (γ : SpscNames) (ch : Loc) (P : Int → Loc → IProp GF)
    (R : List Loc → IProp GF) (sent : List Loc),
  {{ structFieldRef github_com.prometheus.client_golang.prometheus.selfCollector go!"self" sc ↦□ GoInterface.ok si ∗
      prometheus.metric.descReturns si p ∗
      isSpsc γ ch P R ∗ spscProducer γ sent ∗ P sent.length p }}
    (App (Val (sc @!! go.GoType.PointerType github_com.prometheus.client_golang.prometheus.selfCollector.ty @!! go!"Describe")) (Val #ch))
  {{ RET #(); spscProducer γ (sent ++ [p]) }}

end spec

end EtcdGrove
end Perennial
