/-
`v3rpc.Server` with the options that etcd's `serveClients` passes. (real start-up P11, 2026-12-25; lean-first, no Rocq counterpart)
-/
module
public import Proof.go_etcd_io.etcd.server.v3.embed.ServeParts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Link
public import Proof.google_golang_org.grpc.KeepaliveParams

@[expose] public section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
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
theorem embed.wp_Server_clientOpts [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (P : Loc → v3rpc.GrpcCfg GF → IProp GF) (R : Loc → v3rpc.GrpcCfg GF → Loc → IProp GF)
    (hNewM : v3rpc.Server.constructMaintenance P R) :
    v3rpc.Server.withMaintenanceOpts embed.clientOptOk P R :=
  v3rpc.wp_Server_withMaintenanceOpts _ embed.clientOptOk_quiet P R hNewM

end Perennial.EtcdGrove
end
