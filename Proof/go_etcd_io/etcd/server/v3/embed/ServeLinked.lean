/-
**`embed.serveCtx.serve` linked** (real start-up P11, 2026-12-25; Lean-first, no Rocq counterpart): the client port of a member, served.

The hypotheses left, none of them proved here:

* `law_Server` (`embed.clientServer.law`): `v3rpc.Server(s, nil, nil, gopts...)` of the member serves its table, with etcd's keepalive options. It
  comes from `v3rpc.Server`'s spec (`ServerOptsLinked.lean`) and from the member (`crash/m1/ClientServerLinked.lean`).
* `law_httpServe` (`http.ServerServe_noConnSpecOf` of `(*http.Server).Serve`): `Serve` over a listener that never delivers a connection. It is the
  statement of the approved axiom `http.ServerServe_noConn_implOk`, passed by `embed.ServeClientsLaws.holds` (`ServeClientsLinked.lean`).
* `law_preface` (`embed.grpcPreface.law`): grpc's clients write the HTTP/2 preface first. It is the statement of the axiom `grpcCliPI_first`, passed
  by `embed.ServeClientsLaws.holds`.

`embed.grpcServeStop.law`, grpc's `Serve` and one `Stop` after it, is the axiom `grpc.Server.Serve.wp_proof` in its form with `Stop`
(approved, #102 8088818225).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.serveCtx__serve
public import Proof.go_etcd_io.etcd.server.v3.embed.serveCtx__close
public import Proof.go_etcd_io.etcd.server.v3.embed.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__StoppingNotify
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadyPublished
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3client.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.NewElectionServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.NewLockServer
public import Proof.github_com.soheilhy.cmux.Link
public import Proof.github_com.soheilhy.cmux.HTTP1Linked
public import Perennial.Proof.log.Link
public import Perennial.Proof.sync.Link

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
variable [π : NetProtoGS] [σ : NetSlotGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`(sctx *serveCtx).serve(...)`** of one plain client address (see the file header). -/
theorem embed.serveCtx.serve.wp_linked (la : GoString) (Svc : GrpcSvc GF) (U : Loc → v3rpc.GrpcCfg GF → IProp GF)
    (law_Server : embed.clientServer.law (GF := GF) (hG := hG) Svc U)
    (law_preface : embed.grpcPreface.law Svc)
    (law_httpServe : http.ServerServe_noConnSpecOf (GF := GF) _root_.Perennial.net.http.Server.Serve.impl) :
    embed.serveCtx.serve.spec (GF := GF) (hG := hG) la Svc U :=
  embed.serveCtx.serve.wp_proof la Svc U law_Server grpc.Server.Serve.wp_proof law_preface law_httpServe
    (embed.serveCtx.close.wp_proofServed _root_.Perennial.sync.Once.wp_Do) embed_config.embed.serveCtx.wp_createMux
    embed_config.embed.serveCtx.wp_startHandler embed_config.embed.wp_createAccessController embed_config.embed.wp_configureHTTPServer
    EtcdServer.StoppingNotify.wp_proof EtcdServer.ReadyNotify.wp_proofAt v3client.wp_New v3election.NewElectionServer.wp_proof
    v3lock.NewLockServer.wp_proof v3client.v3electionpb.wp_RegisterElectionServer v3client.v3lockpb.wp_RegisterLockServer cmux_links.cmux.wp_New
    cmux_links.cmux.wp_HTTP1 cmux_links.cmux.wp_HTTP2 cmux_links.cmux.cMux.wp_Match cmux_links.cmux.cMux.wp_Serve _root_.Perennial.log.wp_New
    (zap.Logger.Info.wp_proof flags.zap.Logger.wp_check flags.zapcore.CheckedEntry.wp_Write) flags.zap.Logger.wp_Warn embed_config.zap.wp_Error
    flags.zap.wp_String _root_.Perennial.sync.WaitGroup.wp_Wait

end linked

end EtcdGrove
end Perennial
