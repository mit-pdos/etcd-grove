/- (#101 items 4 and 10, d4-status-srv, 2026-12-21) **A member's address answers `Status`** (auth off): the
Maintenance table (`etcdMaintSvc`) holds the entry `/etcdserverpb.Maintenance/Status` at the fact that the
answer says no downgrade is enabled (#102 item 10; until 2026-12-22 the trivial fact), so every client of the member's address (`etcdAddrAtMaintW`) may call it. That the member serves
it is the server's side of the same table (`CorruptionCheck.maintenance_served_at`, through
`status_served_at`). This is `moveLeaderStatusServe.law` (#101 item 10, `dist/MoveLeaderStatusServe.lean`),
proved. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintService
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InvStatusMsg

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProofMode Net

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [clientSem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **A member's address answers `Status`** (auth off), and the answer says no downgrade is enabled. -/
theorem statusRpcs_of_addr [π : NetProtoGS] (a : GoString) (Γ : DistView) (wl : Option KVWl) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF) (fl : Nat → IProp GF) (ha : Γ.auth = false) :
    etcdAddrAtMaintW (π := π) (Gg := hG.goose_globalGS) a Γ wl mid H fl ⊢
      isGrpcRpcsMd (Req := pbStatusRequest) (Rep := pbStatusResponse)
        [a] go!"/etcdserverpb.Maintenance/Status"
        (maintSpecMd (etcd_dist_client.etcdStatusSpecV (fun a => iprop(⌜statusNoDowngrade a⌝)))) := by
  iintro #Haddr
  iunfold etcdAddrAtMaintW at Haddr
  icases Haddr with ⟨%σ, #Ha⟩
  simp only [isGrpcRpcsMd]
  iapply (isGrpcRpcMd_of_addr (Req := pbStatusRequest) (Rep := pbStatusResponse)
    a _ (etcdSvcMaintW Γ wl mid H fl)
    (maintSpecMd (etcd_dist_client.etcdStatusSpecV (fun a => iprop(⌜statusNoDowngrade a⌝)))) false
    (etcdSvcMaintW_entry Γ wl mid H fl ha go!"/etcdserverpb.Maintenance/Status" _ rfl)) $$ Ha

end Perennial.EtcdGrove.etcd_dist

end
