/-
`v3rpc.Server` with the options that etcd's `serveClients` passes, and the option for keepalive at the flags' defaults
(`grpc.KeepaliveParams.lawDefaults_holds`). (real start-up P11, 2026-12-25; lean-first, no Rocq counterpart)
-/
module
public import Proof.go_etcd_io.etcd.server.v3.embed.ServeClientsLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Link
public import Proof.go_etcd_io.etcd.server.v3.embed.Link

@[expose] public section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- **`grpc.KeepaliveParams.lawDefaults`**: grpc's package fact has the least ping time (`grpc.keepaliveMinIs_of_init`). -/
theorem grpc.KeepaliveParams.lawDefaults_holds [HasExt Net.netExt] [go_etcd_io.etcd.server.v3.embed.Assumptions] :
    grpc.KeepaliveParams.lawDefaults (GF := GF) (hG := hG) := by
  refine grpc.KeepaliveParams.lawDefaults_of embed_config.grpc.wp_KeepaliveParams ?_
  iintro #Hp
  iapply grpc.keepaliveMinIs_of_init
  iPkgInit

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- An option `serveClients` passes adds no interceptor. -/
theorem embed.clientOptOk_quiet (v : GoInterface) :
    embed.clientOptOk (GF := GF) (hG := hG) v ⊢ ∃ k : SrvOptKind, ⌜k.unary = [] ∧ k.stream = []⌝ ∗ grpcSrvOpt v k := by
  unfold embed.clientOptOk
  iintro H
  icases H with (H | H)
  · iapply v3rpc.srvOpt_neutral $$ H
  · iexists .keepalive
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    have h : embed.keepaliveDefaults = srvKeepalive2h := rfl
    rw [h]
    iapply grpcSrvOpt_keepalive $$ H

/-- `v3rpc.Server`'s contract at the options of `serveClients`. -/
theorem embed.wp_Server_clientOpts [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt Net.netExt]
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (P : Loc → v3rpc.GrpcCfg GF → IProp GF) (R : Loc → v3rpc.GrpcCfg GF → Loc → IProp GF)
    (hNewM : v3rpc.Server.constructMaintenance P R) :
    v3rpc.Server.withMaintenanceOpts embed.clientOptOk P R :=
  v3rpc.wp_Server_withMaintenanceOpts _ embed.clientOptOk_quiet P R hNewM

end Perennial.EtcdGrove
end
