# #94 N5: grpc-prometheus's server metrics pinned to `opaque` bodies (2026-12-15)

coordinator-E's rulings 7742304004 (class rules), 7742502006 (witnesses), 7742572960 (option (a)). Branch
`p2-pinN5/2026-12-15`. Go: go-grpc-middleware `providers/prometheus` v1.1.0 and `v2` v2.3.4 (etcd's `server/go.mod`),
client_golang v1.24.1, read from the module cache. Scope: the 4 `unpinned` rows only; the dyn rows (G3 interceptor
rows, the `grpc.ServerStream.*` rows of `InitializeMetrics`) are the dyn agent's (`p2-pindyn/2026-12-15`).

## What changed

- goose `trusted` (`Code/github_com/grpc_ecosystem/go_grpc_middleware/providers/prometheus.toml`): `NewServerMetrics`,
  `ServerMetrics.InitializeMetrics`, `ServerMetrics.UnaryServerInterceptor`, `ServerMetrics.StreamServerInterceptor`.
  The package's `Assumptions` get `FuncUnfold NewServerMetrics [] NewServerMetrics.impl` and `ServerMetrics.TypeAssumptions`
  `MethodUnfold (ptr ServerMetrics) M ServerMetrics.M.impl`; `TrustedCode/.../providers/prometheus.lean` (new) gets the four
  `opaque X.impl : val`; `ManualProof/.../providers/prometheus.lean` (new, empty) is the module the generated proof imports.
- `Proof/.../providers/prometheus/ImplOk.lean`: `grpc_prometheus.X.implSpec impl` (the old spec, `impl` in place of the
  entry) and `axiom grpc_prometheus.X.implOk : implSpec X.impl`, with the old axioms' instance binders. The four
  `X.wp_proof : X.spec` are theorems (now taking the package's `Assumptions`). No spec changed; no type pinned.
- `etc/axiom-tok-allow.txt`: the `entry`/`trunc` lines of `InitializeMetrics` and `StreamServerInterceptor` renamed with
  their axioms (`.wp_proof` -> `.implOk`).

## Go check, one per axiom

| axiom (new / old) | Go | witness or finding |
|---|---|---|
| `NewServerMetrics.implOk` / `NewServerMetrics.wp_proof` | server_metrics.go:29-79 | **finding**: the post's `promSrvMetrics m` is an `axiom` predicate (`Proof/google_golang_org/grpc/InvGrpcProm.lean:25`) no model can produce, and `prometheus.describes` of a `*ServerMetrics` needs `ServerMetrics.Describe` (server_metrics.go:84-92, names-only). Witness needs a shared model of `promSrvMetrics` (the struct's four `*CounterVec` and optional `*HistogramVec` with their vector reps, N1). With it and `Describe` translated, the body itself is provable over N1's `NewCounterVec`/`NewHistogramVec` (plus `config.apply`, `counterOptions.apply`, `histogramOptions.apply`, all small), which would retire the axiom rather than witness it. |
| `ServerMetrics.InitializeMetrics.implOk` / `.wp_proof` | server_metrics.go:111-147 | **witness** `implOk_witness`: the model returns; the post gives back `grpcSrvNew` as the real method does (`GetServiceInfo` reads the server under its mutex; `preRegisterMethod` touches only the vectors). |
| `ServerMetrics.StreamServerInterceptor.implOk` / `.wp_proof` | server_metrics.go:158-163; v2.3.4 interceptors/server.go:31-51 | **witness** `implOk_witness`: the model returns `func(srv, ss, info, handler) { return handler(srv, ss) }` (`streamIcModel`); it meets `srvStreamInterceptorOk ic True` through the handler branch with `st' = st`, `cd' = cd` (the real interceptor passes a `monitoredServerStream` whose `Context()` is `ss.Context()`). |
| `ServerMetrics.UnaryServerInterceptor.implOk` / `.wp_proof` | server_metrics.go:150-155; v2.3.4 interceptors/server.go:16-28 | **finding**: the post's `⌜promUnaryIc ic⌝` is an `opaque` `Prop` (`Proof/.../providers/prometheus/Defs.lean`, "made only by that method's trusted spec") that no model can produce. Witness needs a shared model of `promUnaryIc` (e.g. `ic` is the closure `interceptors.UnaryServerInterceptor(&reportable{nil, m})`, which needs go-grpc-middleware v2's `interceptors` translated). The other two conjuncts (`srvInterceptorOk`, `srvInterceptorNR`) hold of the pass-through model. |

`#print axioms` of the two witnesses: `propext`, `Classical.choice`, `Quot.sound`, plus the predicates the statements
themselves name, which are declared with `axiom` (data, not claims): `promSrvMetrics` (both;
`Proof/google_golang_org/grpc/InvGrpcProm.lean:25`) and `grpcProtoCodec` (`InitializeMetrics`, through `grpcSrvNew`;
`InvGrpcServer.lean:117`). Any statement over them depends on them; making them `opaque` would remove that dependency,
and that change belongs to grpc's owner, not this batch.

Pin rows (for the lead's regeneration): the 4 `unpinned grpc_prometheus.X.wp_proof <X itself>` rows go away; every other
row of these 4 axioms (`dyn` rows, `InitializeMetrics`' 3 `unpinned google.golang.org/grpc.ServerStream.*` rows) is
renamed `.wp_proof` -> `.implOk` (the dyn agent's).
