/-
`prometheus.counter.Add` (client_golang v1.24.1, `counter.go:127`), with its body (#94 N1, 2026-12-15:
until then names-only, claimed by `NewCounter`'s axiom).
-/
module

public import Proof.github_com.prometheus.client_golang.prometheus.MetricRep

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
variable [package_sem : github_com.prometheus.client_golang.prometheus.Assumptions]

/-- `c.Add(v)` of a `float64` `v` with a clear sign bit (`+0`, a positive number, `+∞` or a NaN with a
clear sign: `float64(n)` of an unsigned or non-negative integer, what the callers pass): the `v < 0`
test, whose `panic("counter cannot decrease in value")` this excludes, is false, then an atomic add
to `valInt` (an integral `v`) or a compare-and-swap loop on `valBits`; it returns. -/
abbrev prometheus.counter.Add.spec : Prop :=
  ∀ (l : Loc) (v : w64), 0 ≤ sint.Z v →
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗ prometheus.metric.counterCells l }}
    (App (Val (l @!! go.GoType.PointerType github_com.prometheus.client_golang.prometheus.counter.ty @!! go!"Add")) (Val #v))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
