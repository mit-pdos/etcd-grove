/-
`etcdhttp.HandleMetrics(mux)` (`server/etcdserver/api/etcdhttp/metrics.go:29`): `mux.Handle("/metrics", promhttp.Handler())`.
Lean-first (real start-up, 2026-12-25; until 2026-12-26 in `embed/ServeClientsLaws.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.RegisterDefs
public import Proof.github_com.prometheus.client_golang.prometheus.promhttp.Rights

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

/-- `etcdhttp.HandleMetrics(mux)` (`etcdhttp/metrics.go`): `mux.Handle("/metrics", promhttp.Handler())`. -/
abbrev etcdhttp.HandleMetrics.law : Prop :=
  ∀ mux : Loc, etcdhttp.registers (GF := GF) (hG := hG) go!"/metrics" embed.metricsRights mux
    (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleMetrics)) (Val #mux))

end spec

end EtcdGrove
end Perennial
