/-
What `(e *Etcd).serveClients()` (`server/embed/etcd.go:759`) needs of its callees: the four functions that register the handlers of the client port's
HTTP side, and the option for keepalive. (real start-up P9, 2026-12-25; lean-first, no Rocq counterpart)

* `etcdhttp.HandleDebug.law`, `etcdhttp.HandleVersion.law`, `etcdhttp.HandleMetrics.law` (their own `Spec` files): **proved**, the last over the axiom
  `promhttp.Handler.implOk`. Each law says what the call does to the mux: one more pattern, with a handler that `ServeMux` accepts. None says that serving the
  handler is safe, or what it answers. Nothing here needs it: `serve` gives this mux only to the HTTP/1 listener, which never gets a connection
  (`Proof/net/http/ServeNoConnProposal.lean`).
* `embed.metricsRights` (`promhttp/Rights.lean`): what the caller of `HandleMetrics` must have, as a panic is possible without it.
* `embed.clientHealth.law`: `etcdhttp.HandleHealth` is proved; this is what `serveClients` needs of it.
* `grpc.KeepaliveParams.lawDefaults`: what `serveClients` needs of `grpc.KeepaliveParams`. **Proved** (`grpc.KeepaliveParams.lawDefaults_holds`,
  `ServerOptsLinked.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.ServeParts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleDebug
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleMetrics
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleVersion
public import Proof.net.http.Boundary

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`etcdhttp.HandleHealth(lg, mux, s)`** of a server with `Hl`: it registers `/health`, `/livez`, `/readyz` and the paths of their checks. -/
abbrev embed.clientHealth.law (Hl : Loc → IProp GF) : Prop :=
  ∀ (lg mux s : Loc) (regs : List (GoString × GoInterface)),
  (∀ p ∈ regs.map Prod.fst, p ∈ [go!"/debug/vars", go!"/version", go!"/metrics"]) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ zapLoggerOk lg ∗ Hl s ∗ http.muxOwn mux regs }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleHealth)) (Val #lg)) (Val #mux))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty) #s)))
  {{ RET #(); True }}

/-- **`grpc.KeepaliveParams(kp)` at the flags' defaults**: an option that sets just these. A ping time below
`internal.KeepaliveMinServerPingTime` is raised to it; it is one second (`grpc.keepaliveMinIs_of_init`), so 2 hours stays. -/
abbrev grpc.KeepaliveParams.lawDefaults : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (Val (@! google_golang_org.grpc.KeepaliveParams)) (Val #embed.keepaliveDefaults))
  {{ (o : GoInterface), RET #o; grpc.keepaliveOpt o embed.keepaliveDefaults }}

/-- `grpc.KeepaliveParams.lawDefaults` from its spec and the value of the least ping time. -/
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
