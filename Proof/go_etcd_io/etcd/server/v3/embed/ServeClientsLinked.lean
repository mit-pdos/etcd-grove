/-
**`(e *Etcd).serveClients()` linked** (real start-up P9 to P11, 2026-12-25; Lean-first, no Rocq counterpart): the client port of a member with one
plain client address.

The hypotheses left, `embed.ServeClientsLaws`, none of them proved here:

* `serveStop` (`embed.grpcServeStop.law`): grpc's `Serve`, and its `Stop` after it. `Stop` has no spec;
* `preface` (`embed.grpcPreface.law`): grpc's clients write the HTTP/2 preface first. It is the statement of the axiom `grpcCliPI_first`, which is
  not used;
* `httpServe` (`http.ServerServe_noConnSpecOf`): `(*http.Server).Serve` over a listener that never delivers a connection. It is the statement of the
  axiom `http.ServerServe_noConn_implOk`, which is not used.

And three that a member gives (`examples/etcd/dist/crash/m1/MemberClientsLinked.lean`): `hV`, `law_Server` (`embed.clientServer.law`), `hHealth`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Etcd__serveClients
public import Proof.go_etcd_io.etcd.server.v3.embed.ServeLinked
public import Proof.go_etcd_io.etcd.server.v3.embed.ServerOptsLinked
public import Proof.go_etcd_io.etcd.server.v3.embed.Etcd__grpcGatewayDial
public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleDebug
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleMetrics
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleVersion
public import Proof.github_com.prometheus.client_golang.prometheus.promhttp.Handler
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.versionHandlerReg
public import Proof.net.http.Axioms

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net
open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.api

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **The Go laws that `serveClients` still rests on**, for clients that call `Svc` (see the file header). -/
structure embed.ServeClientsLaws (Svc : GrpcSvc GF) : Prop where
  serveStop : ∀ _σ : NetSlotGS, embed.grpcServeStop.law (GF := GF) (hG := hG)
  preface : embed.grpcPreface.law Svc
  httpServe : http.ServerServe_noConnSpecOf (GF := GF) _root_.Perennial.net.http.Server.Serve.impl

/-- **`(e *Etcd).serveClients()`** (see the file header). -/
theorem embed.Etcd.serveClients.wp_linked [ThreadBoundLe GF (2 ^ 30)] (la : GoString) (Svc : GrpcSvc GF) (U : Loc → v3rpc.GrpcCfg GF → IProp GF)
    (Hl : Loc → IProp GF) (X : IProp GF) (V W : Loc → IProp GF) (hbuq : apply.backendUnderQuota) (hfit : grpcRepliesFit)
    (hV : ∀ srv, isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗ V srv ∗ X ⊢ |={⊤}=>
      (∃ σ : NetSlotGS, grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) la Svc) ∗ levelTok 1 ∗ Hl srv ∗ embed.metricsRights ∗
        embed.clientMember U srv ∗ W srv)
    (law_Server : embed.clientServer.law (GF := GF) (hG := hG) Svc U)
    (hHealth : embed.clientHealth.law (GF := GF) (hG := hG) Hl)
    (hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") (laws : embed.ServeClientsLaws (GF := GF) (hG := hG) Svc) :
    embed.Etcd.serveClients.law (GF := GF) (hG := hG)
      (fun l => iprop(lisServe l (netAccepted la (fun _ => grpcCliPI Svc) (fun _ => grpcSrvPI Svc)) ∗ X)) V W :=
  embed.Etcd.serveClients.wp_proof la Svc U Hl X V W hbuq hfit hV
    (fun σ => embed.serveCtx.serve.wp_linked (σ := σ) la Svc U law_Server (laws.serveStop σ) laws.preface laws.httpServe)
    embed_config.embed.Etcd.wp_startHandler embed_config.embed.Etcd.wp_errHandler embed.Etcd.grpcGatewayDial.wp_proof transport.TLSInfo.wp_Empty
    http.NewServeMux_ok embed_config.grpc.wp_KeepaliveEnforcementPolicy grpc.KeepaliveParams.lawDefaults_holds (etcdhttp.HandleDebug.wp_proof http.HandleFunc_ok hmux)
    (etcdhttp.HandleVersion.wp_proof http.HandleFunc_ok hmux etcdhttp.versionHandler.wp_proofReg) (etcdhttp.HandleMetrics.wp_proof http.Handle_ok promhttp.Handler.wp_proof) hHealth

end linked

end EtcdGrove
end Perennial
