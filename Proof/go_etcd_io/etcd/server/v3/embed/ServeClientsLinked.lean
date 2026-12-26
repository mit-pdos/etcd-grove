/-
**`(e *Etcd).serveClients()` linked** (real start-up P9 to P11, 2026-12-25; Lean-first, no Rocq counterpart): the client port of a member with one
plain client address.

No Go law is a hypothesis. It rests on the axiom `http.ServerServe_noConn_implOk` (approved, #102), `(*http.Server).Serve` over a
listener that never delivers a connection (`ServeLinked.lean`), and, for `/metrics`, on `promhttp.Handler.implOk` (approved in shape only: it lands after an
independent review).

That grpc's clients write the HTTP/2 preface first is the axiom `grpcCliPI_first` (`ServeLinked.lean`).

grpc's `Serve` and one `Stop` after it are the axiom `grpc.Server.Serve.wp_proof` (`ServeLinked.lean`; approved, #102 8088818225).

The three hypotheses are what a member gives (`examples/etcd/dist/crash/m1/MemberClientsLinked.lean`): `hV`, `law_Server` (`embed.clientServer.law`), `hHealth`.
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
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`(e *Etcd).serveClients()`** (see the file header). -/
theorem embed.Etcd.serveClients.wp_linked [ThreadBoundLe GF (2 ^ 30)] (la : GoString) (Svc : GrpcSvc GF) (U : Loc → v3rpc.GrpcCfg GF → IProp GF)
    (Hl : Loc → IProp GF) (X : IProp GF) (V W : Loc → IProp GF) (hbuq : apply.backendUnderQuota) (hfit : grpcRepliesFit)
    (hV : ∀ srv, isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗ V srv ∗ X ⊢ |={⊤}=>
      (∃ σ : NetSlotGS, grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) la Svc) ∗ levelTok 1 ∗ Hl srv ∗ embed.metricsRights ∗
        embed.clientMember U srv ∗ W srv)
    (law_Server : embed.clientServer.law (GF := GF) (hG := hG) Svc U)
    (hHealth : embed.clientHealth.law (GF := GF) (hG := hG) Hl)
    (hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") :
    embed.Etcd.serveClients.law (GF := GF) (hG := hG)
      (fun l => iprop(lisServe l (netAccepted la (fun _ => grpcCliPI Svc) (fun _ => grpcSrvPI Svc)) ∗ X)) V W :=
  embed.Etcd.serveClients.wp_proof la Svc U Hl X V W hbuq hfit hV
    (fun σ => embed.serveCtx.serve.wp_linked (σ := σ) la Svc U law_Server)
    embed_config.embed.Etcd.wp_startHandler embed_config.embed.Etcd.wp_errHandler embed.Etcd.grpcGatewayDial.wp_proof transport.TLSInfo.wp_Empty
    http.NewServeMux_ok embed_config.grpc.wp_KeepaliveEnforcementPolicy grpc.KeepaliveParams.lawDefaults_holds (etcdhttp.HandleDebug.wp_proof http.HandleFunc_ok hmux)
    (etcdhttp.HandleVersion.wp_proof http.HandleFunc_ok hmux etcdhttp.versionHandler.wp_proofReg) (etcdhttp.HandleMetrics.wp_proof http.Handle_ok promhttp.Handler.wp_proof) hHealth

end linked

end EtcdGrove
end Perennial
