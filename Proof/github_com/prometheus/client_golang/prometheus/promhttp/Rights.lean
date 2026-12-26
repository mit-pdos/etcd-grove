/-
The right to register the two metrics of `promhttp.Handler()`. Lean-first (real start-up P9, 2026-12-25; until 2026-12-26 in `embed/ServeClientsLaws.lean`,
whose names it keeps).
-/
module

public import Proof.github_com.prometheus.client_golang.prometheus.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open github_com.prometheus.client_golang.prometheus (promInit)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The two metrics that `promhttp.Handler()` registers (client_golang v1.24.1, `promhttp/http.go`, `InstrumentMetricHandler`). -/
def embed.promhttpNames : List GoString :=
  [go!"promhttp_metric_handler_requests_total", go!"promhttp_metric_handler_requests_in_flight"]

/-- **The right to register `promhttp.Handler()`'s two metrics** (exclusive): `prometheus.DefaultRegisterer` is the default registry, and no collector
in it has the ID of one of the two. By the registry's invariant, then none has one of the two names either, with whatever labels.

Why `HandleMetrics` needs it: `promhttp.Handler()` calls `InstrumentMetricHandler(prometheus.DefaultRegisterer, …)`, which registers both and panics at
any error but `AlreadyRegisteredError`; a collector of another type or with other labels under one of the names gives another error. It panics at
`AlreadyRegisteredError` too, if the registered collector is not a `*CounterVec` or a `Gauge`. A program has it from
its start: the rights are allocated with the registry, one for each ID that prometheus's own `init` does not register.

A spec of `Unregister` must not give these rights back: the registry keeps the name (`dimHashesByName`), so that `Handler()` still panics after another collector
of the name is unregistered. -/
def embed.metricsRights : IProp GF :=
  iprop(∃ γ : GName, promInit γ ∗ prometheus.idToks γ (embed.promhttpNames.map prometheus.descId))

end defs

end EtcdGrove
end Perennial
