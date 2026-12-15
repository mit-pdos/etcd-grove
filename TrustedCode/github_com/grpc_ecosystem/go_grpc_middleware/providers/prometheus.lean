/-
Trusted code for go-grpc-middleware's `providers/prometheus` v1.1.0
(`github.com/grpc-ecosystem/go-grpc-middleware/providers/prometheus`, etcd's `server/go.mod`), in namespace
`github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus` like the generated package
(`Code/github_com/grpc_ecosystem/go_grpc_middleware/providers/prometheus.toml`).

### The names-only functions and methods etcd's axioms speak of (etcd-grove#94 N5, 2026-12-15)

Each is goose `trusted`: an `opaque` body, the same in every semantics instance, to which the package's
`Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold (ptr ServerMetrics)`). **Not models**: an
`opaque` body, not a model of the Go code; the claim made about each is its trust-boundary axiom `X.implOk`
(`Proof/github_com/grpc_ecosystem/go_grpc_middleware/providers/prometheus/ImplOk.lean`).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `server_metrics.go:29-79` `func NewServerMetrics(opts ...ServerMetricsOption) *ServerMetrics`: applies
the options to a local `serverMetricsConfig`, makes the four counter vectors (`prometheus.NewCounterVec`)
and, if `config.enableHistogram`, the histogram vector (`prometheus.NewHistogramVec`, default buckets), and
returns `&ServerMetrics{…}`. Claim: `NewServerMetrics.implOk`. -/
opaque NewServerMetrics.impl [GooseExts] [GoGlobalContext] : val

/-- `server_metrics.go:111-118` `func (m *ServerMetrics) InitializeMetrics(server
reflection.ServiceInfoProvider)`: for each method of `server.GetServiceInfo()`, `preRegisterMethod`
(`:121-147`) creates the method's label values in each vector (`GetMetricWithLabelValues`, no increment).
Claim: `ServerMetrics.InitializeMetrics.implOk`. -/
opaque ServerMetrics.InitializeMetrics.impl [GooseExts] [GoGlobalContext] : val

/-- `server_metrics.go:150-155` `func (m *ServerMetrics) UnaryServerInterceptor(opts ...Option)
grpc.UnaryServerInterceptor`: `interceptors.UnaryServerInterceptor(&reportable{opts, m})` (go-grpc-middleware
v2.3.4 `interceptors/server.go`). Claim: `ServerMetrics.UnaryServerInterceptor.implOk`. -/
opaque ServerMetrics.UnaryServerInterceptor.impl [GooseExts] [GoGlobalContext] : val

/-- `server_metrics.go:158-163` `func (m *ServerMetrics) StreamServerInterceptor(opts ...Option)
grpc.StreamServerInterceptor`: `interceptors.StreamServerInterceptor(&reportable{opts, m})`
(go-grpc-middleware v2.3.4 `interceptors/server.go`). Claim: `ServerMetrics.StreamServerInterceptor.implOk`. -/
opaque ServerMetrics.StreamServerInterceptor.impl [GooseExts] [GoGlobalContext] : val

end code
end

end github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus

end Perennial
