/-
The trust boundary: `promhttp.Handler`, an `opaque` body (`TrustedCode/`, goose `trusted`) to which the package's `Assumptions` pin the table entry. The axiom is
`promhttp.Handler.implOk`, of that body; `promhttp.Handler.wp_proof` is a theorem from it; `promhttp.Handler.implOk_witness` satisfies its statement.
Approved in shape, reviewed (#102 8088818225; real start-up, 2026-12-26).
-/
module

public import Spec.github_com.prometheus.client_golang.prometheus.promhttp.Handler

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.prometheus.client_golang.prometheus.promhttp.Assumptions]

/-- `promhttp.Handler.spec` of a body `impl` in place of the table entry. -/
abbrev promhttp.Handler.implSpec (impl : val) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus.promhttp ∗ embed.metricsRights }}
    (App (Val impl) (Val #()))
  {{ (h : GoInterface), RET #h; ⌜http.handlerRegOk h⌝ }}

/-- **Trust boundary** (approved in shape, reviewed (#102 8088818225)): `promhttp.Handler()` (client_golang v1.24.1) returns a handler that is not `nil`, given that no collector of the
default registry has the ID of one of its two metrics (`embed.metricsRights`). By reading: `InstrumentMetricHandler` returns
`InstrumentHandlerCounter(…)`, a func literal converted to `http.HandlerFunc` and then to `http.Handler`. Its panics are after `Register`: at an error but
`AlreadyRegisteredError`, and at `AlreadyRegisteredError` when the registered collector is not a `*CounterVec` (`http.go:445`) or not a `Gauge` (`:458`), as the
type assertion fails. The rights exclude both: no registered collector has either ID or name. `checkLabels` panics for a vector with a label other than `code` and
`method`; its vector has the one label `code`. -/
axiom promhttp.Handler.implOk : promhttp.Handler.implSpec (GF := GF) (hG := hG) github_com.prometheus.client_golang.prometheus.promhttp.Handler.impl

/-- `promhttp.Handler.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem promhttp.Handler.wp_proof : promhttp.Handler.spec (GF := GF) (hG := hG) := by
  unfold promhttp.Handler.spec
  simp only [func_unfold]
  exact promhttp.Handler.implOk

/-- A model of `promhttp.Handler()`: it registers nothing and returns a function that does nothing. -/
def promhttp.handlerModel [GooseExts] [GoGlobalContext] : val :=
  LamV BAnon (Val #(interface.mkOk _root_.Perennial.net.http.HandlerFunc.ty #(func.mk BAnon (BNamed "w") (Lam "r" (Val #())))))

omit package_sem in
/-- **The witness of `promhttp.Handler.implOk`**: the model satisfies its statement. -/
theorem promhttp.Handler.implOk_witness : promhttp.Handler.implSpec (GF := GF) (hG := hG) promhttp.handlerModel := by
  wp_start as -
  iapply HΦ
  ipureintro
  exact http.handlerRegOk_func _ (by intro h; cases h)

end proof

end EtcdGrove
end Perennial
