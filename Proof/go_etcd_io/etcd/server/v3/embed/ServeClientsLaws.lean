/-
What `(e *Etcd).serveClients()` (`server/embed/etcd.go:759`) needs of its callees: the four functions that register the handlers of the client port's
HTTP side, and the option for keepalive. (real start-up P9, 2026-12-25; lean-first, no Rocq counterpart)

* `etcdhttp.HandleDebug.law`, `etcdhttp.HandleVersion.law`, `etcdhttp.HandleMetrics.law`: **not proved**. The three functions are translated by name
  only. Each law says what the call does to the mux: one more pattern, with a handler that `ServeMux` accepts. None says that serving the handler is
  safe, or what it answers. Nothing here needs it: `serve` gives this mux only to the HTTP/1 listener, which never gets a connection
  (`Proof/net/http/ServeNoConnProposal.lean`).
* `embed.metricsRights`: what the caller of `HandleMetrics` must have, as a panic is possible without it.
* `embed.clientHealth.law`: `etcdhttp.HandleHealth` is proved; this is what `serveClients` needs of it.
* `grpc.KeepaliveParams.lawDefaults`: `grpc.KeepaliveParams` is proved, but for a reader of a package variable that grpc's initialization facts do not
  give (`grpc.keepaliveMinIs`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.ServeParts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base
public import Proof.github_com.prometheus.client_golang.prometheus.PkgInit
public import Proof.net.http.Boundary

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net
open github_com.prometheus.client_golang.prometheus (promInit)

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **A mux gets one more pattern**, `pat`, with a handler that `ServeMux.Handle` accepts, from a call `f` that has `R`. -/
abbrev embed.registers (pat : GoString) (R : IProp GF) (mux : Loc) (f : Expr) : Prop :=
  ∀ regs : List (GoString × GoInterface), pat ∉ regs.map Prod.fst →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ R ∗ http.muxOwn mux regs }}
    f
  {{ RET #(); ∃ h : GoInterface, ⌜http.handlerRegOk h⌝ ∗ http.muxOwn mux (regs ++ [(pat, h)]) }}

/-- `etcdhttp.HandleDebug(mux)` (`etcdhttp/debug.go`): `mux.HandleFunc("/debug/vars", serveVars)`. An open obligation (see the file header). -/
abbrev etcdhttp.HandleDebug.law : Prop :=
  ∀ mux : Loc, embed.registers (GF := GF) (hG := hG) go!"/debug/vars" iprop(True) mux
    (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleDebug)) (Val #mux))

/-- `etcdhttp.HandleVersion(mux, server)` (`etcdhttp/version.go`): `mux.HandleFunc("/version", versionHandler(server, serveVersion))`. It calls nothing of
`server`; the handler would. An open obligation (see the file header). -/
abbrev etcdhttp.HandleVersion.law : Prop :=
  ∀ (mux : Loc) (server : GoInterface), embed.registers (GF := GF) (hG := hG) go!"/version" iprop(True) mux
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleVersion)) (Val #mux)) (Val #server))

/-- The two metrics that `promhttp.Handler()` registers (client_golang v1.24.1, `promhttp/http.go`, `InstrumentMetricHandler`). -/
def embed.promhttpNames : List GoString :=
  [go!"promhttp_metric_handler_requests_total", go!"promhttp_metric_handler_requests_in_flight"]

/-- **The right to register `promhttp.Handler()`'s two metrics** (exclusive): `prometheus.DefaultRegisterer` is the default registry, and no collector
in it has the ID of one of the two. By the registry's invariant, then none has one of the two names either, with whatever labels.

Why `HandleMetrics` needs it: `promhttp.Handler()` calls `InstrumentMetricHandler(prometheus.DefaultRegisterer, …)`, which registers both and panics at
any error but `AlreadyRegisteredError`; a collector of another type or with other labels under one of the names gives another error. A program has it from
its start: the rights are allocated with the registry, one for each ID that prometheus's own `init` does not register. -/
def embed.metricsRights : IProp GF :=
  iprop(∃ γ : GName, promInit γ ∗ prometheus.idToks γ (embed.promhttpNames.map prometheus.descId))

/-- `etcdhttp.HandleMetrics(mux)` (`etcdhttp/metrics.go`): `mux.Handle("/metrics", promhttp.Handler())`. An open obligation (see the file header). -/
abbrev etcdhttp.HandleMetrics.law : Prop :=
  ∀ mux : Loc, embed.registers (GF := GF) (hG := hG) go!"/metrics" embed.metricsRights mux
    (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleMetrics)) (Val #mux))

/-- **`etcdhttp.HandleHealth(lg, mux, s)`** of a server with `Hl`: it registers `/health`, `/livez`, `/readyz` and the paths of their checks. -/
abbrev embed.clientHealth.law (Hl : Loc → IProp GF) : Prop :=
  ∀ (lg mux s : Loc) (regs : List (GoString × GoInterface)),
  (∀ p ∈ regs.map Prod.fst, p ∈ [go!"/debug/vars", go!"/version", go!"/metrics"]) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ zapLoggerOk lg ∗ Hl s ∗ http.muxOwn mux regs }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleHealth)) (Val #lg)) (Val #mux))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty) #s)))
  {{ RET #(); True }}

/-- **`grpc.KeepaliveParams(kp)` at the flags' defaults**: an option that sets just these. An open obligation, by one fact:
`internal.KeepaliveMinServerPingTime`, below which a ping time is raised, is one second. Grpc's initializer sets it and nothing writes it, but the
initializer's proof drops the cell (`grpc.KeepaliveParams.spec` has it as a premise, `grpc.keepaliveMinIs`). -/
abbrev grpc.KeepaliveParams.lawDefaults : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (Val (@! google_golang_org.grpc.KeepaliveParams)) (Val #embed.keepaliveDefaults))
  {{ (o : GoInterface), RET #o; grpc.keepaliveOpt o embed.keepaliveDefaults }}

/-- `grpc.KeepaliveParams.lawDefaults` from its spec and the fact it lacks: the law is no more than that. -/
theorem grpc.KeepaliveParams.lawDefaults_of
    (h : ∀ (kp : google_golang_org.grpc.keepalive.ServerParameters) (v : _root_.Perennial.time.Duration),
      {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ grpc.keepaliveMinIs v }}
        (App (Val (@! google_golang_org.grpc.KeepaliveParams)) (Val #kp))
      {{ (o : GoInterface), RET #o; grpc.keepaliveOpt o (grpc.keepaliveSet v kp) }})
    (hmin : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ⊢ grpc.keepaliveMinIs (hG := hG) (W64 1000000000)) :
    grpc.KeepaliveParams.lawDefaults (GF := GF) (hG := hG) := by
  iintro %Φ #Hp HΦ
  ihave #Hm := hmin $$ Hp
  have hk : grpc.keepaliveSet (W64 1000000000) embed.keepaliveDefaults = embed.keepaliveDefaults := by
    unfold grpc.keepaliveSet
    rw [ite_eq_right (by simp only [embed.keepaliveDefaults]; word)]
  have h' := h embed.keepaliveDefaults (W64 1000000000)
  rw [hk] at h'
  iapply h' $$ [] HΦ
  iframe #

end laws

end EtcdGrove
end Perennial
