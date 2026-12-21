/- (#101 item 10, design; NOT proved) What the moveLeader workload needs of the deployment beyond what it serves
today: every member's address at the Maintenance table (`etcdAddrAtMaintW`, auth off) also answers
`Maintenance.Status` at `maintSpecMd (etcdStatusSpecV P)` for the trivial `P` (the round reads `MemberId`,
`Leader` and `IsLearner` but needs no fact of them). The member registers the handler
(`_Maintenance_Status_Handler` on the `*authMaintenanceServer`, `InvGrpcStart.maintRegs`); codex-1's
`MaintStatusDispatchLinked.statusServed_of_run` reduces serving it to the handler contract of
`authMaintenanceServer.Status`, whose server-side proof (`requireAuthInfo`, `maintenanceServer.Status`,
`EtcdServer`'s reads) is #101 item 4's and still open. Until it is proved this is a law the moveLeader
dispatch takes (`dist/client/DispatchLinked.lean`), with Status's two registrations, so no top-level
result reaches it: `etcd_robust` is not re-linked over moveLeader until then.

Plan once the server's Status is proved: add the entry `/etcdserverpb.Maintenance/Status` to `etcdMaintSvc`
(as #101 item 10's MoveLeader entry, `MaintMoveLeaderDispatchLinked.moveLeader_served_at`), serve it in
`maintenance_served_at`, and prove `moveLeaderStatusServe.law` as `moveLeaderService_of_addr` is proved. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintService
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintMoveLeaderCall

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Net

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [clientSem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **A member's address answers `Status`** (auth off), at the trivial fact of the answer. -/
abbrev moveLeaderStatusServe.law : Prop :=
  ∀ [π : NetProtoGS] (a : GoString) (Γ : DistView) (wl : Option KVWl) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF), Γ.auth = false →
    etcdAddrAtMaintW (π := π) (Gg := hG.goose_globalGS) a Γ wl mid H ⊢
      isGrpcRpcsMd (Req := pbStatusRequest) (Rep := pbStatusResponse)
        [a] go!"/etcdserverpb.Maintenance/Status"
        (maintSpecMd (etcd_dist_client.etcdStatusSpecV (fun _ => iprop(True))))

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext] {GF : BundledGFunctors}

/-- **The moveLeader workload's open premise, at every heap** (a premise only, never an axiom: #101 item 10; it is
proved once the server's Status is, with Status's two registrations, which codex-1 keeps premises): the members answer
Status (`moveLeaderStatusServe.law`) and Status's request and response models are the registered ones. The orchestrator
boot (`AdequacyClient.orchBoot`) takes it, since its heap is built inside. -/
abbrev moveLeaderStatus.law : Prop :=
  ∀ [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] [clientSem : go_etcd_io.etcd.client.v3.Assumptions],
    moveLeaderStatusServe.law (GF := GF) (hG := hG) ∧
    grpcReqModelOf GF go_etcd_io.etcd.api.v3.etcdserverpb.StatusRequest.ty =
      some (pbStatusRequestT (GF := GF) (hG := hG)) ∧
    grpcRepModelOf GF go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse.ty =
      some (pbStatusResponseT (GF := GF) (hG := hG))

end

/-- `moveLeaderStatus.law` in every Goose context (for the deployment-level boot predicates, which bind their
contexts inside). A premise only, never an axiom. -/
abbrev moveLeaderStatusAll.law : Prop :=
  ∀ [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext] {GF : BundledGFunctors},
    moveLeaderStatus.law (GF := GF)

end Perennial.EtcdGrove.etcd_dist
end
