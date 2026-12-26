/-
`promhttp.Handler()` (client_golang v1.24.1, `prometheus/promhttp/http.go`): the handler of `/metrics` for the default registry. What `etcdhttp.HandleMetrics` needs of
it: it returns a handler that `ServeMux.Handle` accepts. Approved in shape, reviewed (#102 8088818225; real start-up, 2026-12-26; Lean-first).
-/
module

public import Proof.github_com.prometheus.client_golang.prometheus.promhttp.PkgInit
public import Proof.github_com.prometheus.client_golang.prometheus.promhttp.Rights
public import Proof.net.http.Boundary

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

/-- **`promhttp.Handler()` returns a handler**, not `nil`, for a caller with the right to register its two metrics, which it uses up. Nothing is said of what the
handler does, nor of the metrics registered. -/
abbrev promhttp.Handler.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus.promhttp ∗ embed.metricsRights }}
    (App (Val (@! github_com.prometheus.client_golang.prometheus.promhttp.Handler)) (Val #()))
  {{ (h : GoInterface), RET #h; ⌜http.handlerRegOk h⌝ }}

end spec

end EtcdGrove
end Perennial
