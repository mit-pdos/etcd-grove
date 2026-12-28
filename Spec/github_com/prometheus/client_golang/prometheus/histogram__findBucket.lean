/-
client_golang v1.24.1's `histogram.findBucket` (`histogram.go`), with its body (#102, 2026-12-28).
-/
module

public import Proof.github_com.prometheus.client_golang.prometheus.MetricRep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI prometheus.metric

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.prometheus.client_golang.prometheus.Assumptions]

/-- `h.findBucket(v)`: the index of the first upper bound at least `v`, or their number. Said here: it
returns a non-negative number, all `observe` needs (it compares the index with the number of buckets). -/
abbrev prometheus.histogram.findBucket.spec : Prop :=
  ∀ (l : Loc) (v : w64),
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗ histogramOk l }}
    (App (Val (l @!! go.GoType.PointerType github_com.prometheus.client_golang.prometheus.histogram.ty @!! go!"findBucket")) (Val #v))
  {{ (i : w64), RET #i; ⌜0 ≤ sint.Z i⌝ }}

end spec

end EtcdGrove
end Perennial
