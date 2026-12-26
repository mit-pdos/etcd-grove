/-
Trusted code for `github.com/prometheus/client_golang/prometheus/promhttp`, in namespace `github_com.prometheus.client_golang.prometheus.promhttp` like the
generated package (`Code/github_com/prometheus/client_golang/prometheus/promhttp.toml`). Approved in shape, reviewed (#102 8088818225; real start-up, 2026-12-26).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.prometheus.client_golang.prometheus.promhttp

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `prometheus/promhttp/http.go` (client_golang v1.24.1) `func Handler() http.Handler`: `InstrumentMetricHandler(prometheus.DefaultRegisterer,
HandlerFor(prometheus.DefaultGatherer, HandlerOpts{}))`: it makes a counter vector and a gauge, registers both, and returns a function that wraps the handler.

**An `opaque` body, not a model.** Nothing here says what it does; the claim made about it is the trust-boundary axiom `promhttp.Handler.implOk`, which has a
model witness `promhttp.Handler.implOk_witness` (in the axiom's file). -/
opaque Handler.impl [GooseExts] [GoGlobalContext] : val

end code
end

end github_com.prometheus.client_golang.prometheus.promhttp

end Perennial
