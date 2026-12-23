/- Link each entry of the authenticated service to the corresponding
registered handler. This part uses only the run contracts at the stable
client view. The member-specific conversions stay with each handler. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOffLinked
public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuth
public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuthAdmin
@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section served
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]


open go_etcd_io.etcd.api.v3 authon
set_option maxHeartbeats 2200000

private theorem registeredRun (ics sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (name : GoString) (mh : GoFunc) (srv : GoInterface) (Req Rep : ProtoMsgT GF)
    (Rq Rp : ProtoMsg GF) (hq : Req.toProtoMsg = Rq) (hp : Rep.toProtoMsg = Rp)
    (S : GrpcSpecMd Rq Rp)
    (hReq : grpcReqModelOf GF Req.ty = some Req) (hRep : grpcRepModelOf GF Rep.ty = some Rep)
    (hmem : (name, mh, srv) ∈ regs) (hnd : ((regs ++ sregs).map Prod.fst).Nodup) :
    grpcRunOkMd #mh srv ics S ⊢
      grpcServesEnt ics sics regs sregs name (.unary ⟨Rq.wire, Rp.wire, S, false⟩) := by
  refine .trans ?_ (leaseEnt_served ics sics regs sregs name mh srv Req Rep Rq Rp hq hp
    iprop(True) S S (by intros; iintro ⟨-, H⟩; iexact H) hReq hRep hmem hnd)
  iintro H; iframe H

abbrev authKVRuns (Γ : DistView) (mid : w64) (q : Loc) (ics : List GoFunc) : IProp GF :=
  iprop(grpcRunOkMd (Req := pbPutRequestU) (Rep := pbPutResponse)
      (@! etcdserverpb._KV_Put_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
      ics (etcdPutSpecVOn Γ) ∗
    grpcRunOkMd (Req := pbRangeRequest) (Rep := pbRangeResponse)
      (@! etcdserverpb._KV_Range_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
      ics (etcdRangeSpecVOn Γ mid) ∗
    grpcRunOkMd (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse)
      (@! etcdserverpb._KV_DeleteRange_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
      ics (etcdDeleteSpecVOn Γ) ∗
    grpcRunOkMd (Req := pbTxnRequestU) (Rep := pbTxnResponse)
      (@! etcdserverpb._KV_Txn_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
      ics (etcdTxnSpecVOn Γ mid))

abbrev authLeaseRuns (Γ : DistView) (mid : w64) (ql : Loc) (ics : List GoFunc) : IProp GF :=
  iprop(grpcRunOkMd (Req := pbLeaseGrantRequestU) (Rep := pbLeaseGrantResponse)
      (@! etcdserverpb._Lease_LeaseGrant_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql)
      ics (etcdLeaseGrantSpecVOn Γ mid) ∗
    grpcRunOkMd (Req := pbLeaseRevokeRequestU) (Rep := pbLeaseRevokeResponse)
      (@! etcdserverpb._Lease_LeaseRevoke_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql)
      ics (etcdLeaseRevokeSpecVOn Γ mid) ∗
    grpcRunOkMd (Req := pbLeaseLeasesRequest) (Rep := pbLeaseLeasesResponse)
      (@! etcdserverpb._Lease_LeaseLeases_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql)
      ics (etcdLeaseLeasesSpecVOn Γ mid) ∗
    grpcRunOkMd (Req := pbLeaseTimeToLiveRequest) (Rep := pbLeaseTimeToLiveResponse)
      (@! etcdserverpb._Lease_LeaseTimeToLive_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql)
      ics (etcdLeaseTTLSpecVOn Γ mid))

abbrev authAdminRuns (Γ : DistView) (mid : w64) (pa : Loc) (ics : List GoFunc) : IProp GF :=
  iprop(grpcRunOkMd (Req := pbAuthenticateRequest) (Rep := pbAuthenticateResponse)
      (@! etcdserverpb._Auth_Authenticate_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      ics (etcdAuthenticateSpecV Γ mid) ∗
    grpcRunOkMd (Req := pbAuthUserAddRequestU) (Rep := pbAuthUserAddResponse)
      (@! etcdserverpb._Auth_UserAdd_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      ics (etcdUserAddSpecV Γ) ∗
    grpcRunOkMd (Req := pbAuthUserGrantRoleRequestU) (Rep := pbAuthUserGrantRoleResponse)
      (@! etcdserverpb._Auth_UserGrantRole_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      ics (etcdUserGrantRoleSpecV Γ) ∗
    grpcRunOkMd (Req := pbAuthRoleAddRequestU) (Rep := pbAuthRoleAddResponse)
      (@! etcdserverpb._Auth_RoleAdd_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      ics (etcdRoleAddSpecV Γ) ∗
    grpcRunOkMd (Req := pbAuthRoleGrantPermissionRequestU) (Rep := pbAuthRoleGrantPermissionResponse)
      (@! etcdserverpb._Auth_RoleGrantPermission_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      ics (etcdRoleGrantPermissionSpecV Γ) ∗
    grpcRunOkMd (Req := pbAuthEnableRequestU) (Rep := pbAuthEnableResponse)
      (@! etcdserverpb._Auth_AuthEnable_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      ics (etcdAuthEnableSpecV Γ) ∗
    grpcRunOkMd (Req := pbAuthDisableRequest) (Rep := pbAuthDisableResponse)
      (@! etcdserverpb._Auth_AuthDisable_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      ics (etcdAuthDisableSpecV Γ) ∗
    grpcRunOkMd (Req := pbAuthUserDeleteRequest) (Rep := pbAuthUserDeleteResponse)
      (@! etcdserverpb._Auth_UserDelete_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      ics (etcdUserDeleteSpecV Γ) ∗
    grpcRunOkMd (Req := pbAuthUserRevokeRoleRequest) (Rep := pbAuthUserRevokeRoleResponse)
      (@! etcdserverpb._Auth_UserRevokeRole_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      ics (etcdUserRevokeRoleSpecV Γ) ∗
    grpcRunOkMd (Req := pbAuthRoleRevokePermissionRequest) (Rep := pbAuthRoleRevokePermissionResponse)
      (@! etcdserverpb._Auth_RoleRevokePermission_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      ics (etcdRoleRevokePermissionSpecV Γ) ∗
    grpcRunOkMd (Req := pbAuthRoleDeleteRequest) (Rep := pbAuthRoleDeleteResponse)
      (@! etcdserverpb._Auth_RoleDelete_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      ics (etcdRoleDeleteSpecV Γ) ∗
    grpcRunOkMd (Req := pbAuthUserChangePasswordRequest) (Rep := pbAuthUserChangePasswordResponse)
      (@! etcdserverpb._Auth_UserChangePassword_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      ics (etcdUserChangePasswordSpecV Γ) ∗
    grpcRunOkMd (Req := pbAuthUserGetRequest) (Rep := pbAuthUserGetResponse)
      (@! etcdserverpb._Auth_UserGet_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      ics (etcdAuthQuerySpecV authQUserGet Γ) ∗
    grpcRunOkMd (Req := pbAuthUserListRequest) (Rep := pbAuthUserListResponse)
      (@! etcdserverpb._Auth_UserList_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      ics (etcdAuthQuerySpecV authQUserList Γ) ∗
    grpcRunOkMd (Req := pbAuthRoleGetRequest) (Rep := pbAuthRoleGetResponse)
      (@! etcdserverpb._Auth_RoleGet_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      ics (etcdAuthQuerySpecV authQRoleGet Γ) ∗
    grpcRunOkMd (Req := pbAuthRoleListRequest) (Rep := pbAuthRoleListResponse)
      (@! etcdserverpb._Auth_RoleList_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      ics (etcdAuthQuerySpecV authQRoleList Γ) ∗
    grpcRunOkMd (Req := pbAuthStatusRequest) (Rep := pbAuthStatusResponse)
      (@! etcdserverpb._Auth_AuthStatus_Handler)
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      ics (etcdAuthQuerySpecV authQAuthStatus Γ))

theorem authTable_served (Γ : DistView) (mid : w64) (q ql pa : Loc) (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (Hkv : ∀ x ∈ v3rpc.kvRegs q, x ∈ regs)
    (Hlease : ∀ x ∈ v3rpc.leaseRegs ql, x ∈ regs)
    (Hauth : ∀ x ∈ v3rpc.authRegs pa, x ∈ regs)
    (hnd : ((regs ++ sregs).map Prod.fst).Nodup) :
    □ authKVRuns Γ mid q ics ∗ □ (⌜Γ.kv.lm = .revocable⌝ -∗ authLeaseRuns Γ mid ql ics) ∗ □ authAdminRuns Γ mid pa ics ∗
      □ grpcServesEnt ics sics regs sregs go!"/etcdserverpb.Watch/Watch"
        (.stream ⟨watchReqWire, watchRespWire, watchUpVOn Γ mid, etcdWatchDnVOn Γ mid, etcdWatchSpecVOn Γ mid⟩) ⊢
      grpcServes (etcdSvcOn (GF := GF) Γ mid) ics sics regs sregs := by
  iintro ⟨#⟨HPut, HRange, HDeleteRange, HTxn⟩, #HleaseRuns,
    #⟨HAuthenticate, HUserAdd, HUserGrantRole, HRoleAdd, HRoleGrantPermission, HAuthEnable,
      HAuthDisable, HUserDelete, HUserRevokeRole, HRoleRevokePermission, HRoleDelete, HUserChangePassword,
      HUserGet, HUserList, HRoleGet, HRoleList, HAuthStatus⟩, #Hw⟩
  iunfold grpcServes
  iintro !> %name %ent %he
  unfold etcdSvcOn at he
  by_cases hn : name = go!"/etcdserverpb.KV/Put"
  · rw [ite_eq_left hn] at he
    subst name; cases he
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.KV/Put" (functions etcdserverpb._KV_Put_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
      pbPutRequestT pbPutResponseT pbPutRequestU pbPutResponse rfl rfl
      (etcdPutSpecVOn Γ) pbPutRequestT_reg pbPutResponseT_reg
      (Hkv _ (by simp [v3rpc.kvRegs])) hnd) $$ HPut
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.KV/Range"
  · rw [ite_eq_left hn] at he
    subst name; cases he
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.KV/Range" (functions etcdserverpb._KV_Range_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
      pbRangeRequestT pbRangeResponseT pbRangeRequest pbRangeResponse rfl rfl
      (etcdRangeSpecVOn Γ mid) pbRangeRequestT_reg pbRangeResponseT_reg
      (Hkv _ (by simp [v3rpc.kvRegs])) hnd) $$ HRange
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.KV/DeleteRange"
  · rw [ite_eq_left hn] at he
    subst name; cases he
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.KV/DeleteRange" (functions etcdserverpb._KV_DeleteRange_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
      pbDeleteRangeRequestT pbDeleteRangeResponseT pbDeleteRangeRequestU pbDeleteRangeResponse rfl rfl
      (etcdDeleteSpecVOn Γ) pbDeleteRangeRequestT_reg pbDeleteRangeResponseT_reg
      (Hkv _ (by simp [v3rpc.kvRegs])) hnd) $$ HDeleteRange
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.KV/Txn"
  · rw [ite_eq_left hn] at he
    subst name; cases he
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.KV/Txn" (functions etcdserverpb._KV_Txn_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
      pbTxnRequestT pbTxnResponseT pbTxnRequestU pbTxnResponse rfl rfl
      (etcdTxnSpecVOn Γ mid) pbTxnRequestT_reg pbTxnResponseT_reg
      (Hkv _ (by simp [v3rpc.kvRegs])) hnd) $$ HTxn
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Lease/LeaseGrant"
  · rw [ite_eq_left hn] at he
    split at he
    case isFalse => cases he
    rename_i hm
    subst name; cases he
    ihave ⟨HLeaseGrant, HLeaseRevoke, HLeaseLeases, HLeaseTimeToLive⟩ := HleaseRuns $$ %hm
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.Lease/LeaseGrant" (functions etcdserverpb._Lease_LeaseGrant_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql)
      pbLeaseGrantRequestT pbLeaseGrantResponseT pbLeaseGrantRequestU pbLeaseGrantResponse rfl rfl
      (etcdLeaseGrantSpecVOn Γ mid) pbLeaseGrantRequestT_reg pbLeaseGrantResponseT_reg
      (Hlease _ (by simp [v3rpc.leaseRegs])) hnd) $$ HLeaseGrant
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Lease/LeaseRevoke"
  · rw [ite_eq_left hn] at he
    split at he
    case isFalse => cases he
    rename_i hm
    subst name; cases he
    ihave ⟨HLeaseGrant, HLeaseRevoke, HLeaseLeases, HLeaseTimeToLive⟩ := HleaseRuns $$ %hm
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.Lease/LeaseRevoke" (functions etcdserverpb._Lease_LeaseRevoke_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql)
      pbLeaseRevokeRequestT pbLeaseRevokeResponseT pbLeaseRevokeRequestU pbLeaseRevokeResponse rfl rfl
      (etcdLeaseRevokeSpecVOn Γ mid) pbLeaseRevokeRequestT_reg pbLeaseRevokeResponseT_reg
      (Hlease _ (by simp [v3rpc.leaseRegs])) hnd) $$ HLeaseRevoke
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Lease/LeaseLeases"
  · rw [ite_eq_left hn] at he
    split at he
    case isFalse => cases he
    rename_i hm
    subst name; cases he
    ihave ⟨HLeaseGrant, HLeaseRevoke, HLeaseLeases, HLeaseTimeToLive⟩ := HleaseRuns $$ %hm
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.Lease/LeaseLeases" (functions etcdserverpb._Lease_LeaseLeases_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql)
      pbLeaseLeasesRequestT pbLeaseLeasesResponseT pbLeaseLeasesRequest pbLeaseLeasesResponse rfl rfl
      (etcdLeaseLeasesSpecVOn Γ mid) pbLeaseLeasesRequestT_reg pbLeaseLeasesResponseT_reg
      (Hlease _ (by simp [v3rpc.leaseRegs])) hnd) $$ HLeaseLeases
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Lease/LeaseTimeToLive"
  · rw [ite_eq_left hn] at he
    split at he
    case isFalse => cases he
    rename_i hm
    subst name; cases he
    ihave ⟨HLeaseGrant, HLeaseRevoke, HLeaseLeases, HLeaseTimeToLive⟩ := HleaseRuns $$ %hm
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.Lease/LeaseTimeToLive" (functions etcdserverpb._Lease_LeaseTimeToLive_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql)
      pbLeaseTimeToLiveRequestT pbLeaseTimeToLiveResponseT pbLeaseTimeToLiveRequest pbLeaseTimeToLiveResponse rfl rfl
      (etcdLeaseTTLSpecVOn Γ mid) pbLeaseTimeToLiveRequestT_reg pbLeaseTimeToLiveResponseT_reg
      (Hlease _ (by simp [v3rpc.leaseRegs])) hnd) $$ HLeaseTimeToLive
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Watch/Watch"
  · rw [ite_eq_left hn] at he
    subst name
    simp only [etcdWatchSvcOn, ↓reduceIte, Option.some.injEq] at he
    subst ent; iexact Hw
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Auth/Authenticate"
  · rw [ite_eq_left hn] at he
    subst name; cases he
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.Auth/Authenticate" (functions etcdserverpb._Auth_Authenticate_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      pbAuthenticateRequestT pbAuthenticateResponseT pbAuthenticateRequest pbAuthenticateResponse rfl rfl
      (etcdAuthenticateSpecV Γ mid) pbAuthenticateRequestT_reg pbAuthenticateResponseT_reg
      (Hauth _ (by simp [v3rpc.authRegs])) hnd) $$ HAuthenticate
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Auth/UserAdd"
  · rw [ite_eq_left hn] at he
    subst name; cases he
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.Auth/UserAdd" (functions etcdserverpb._Auth_UserAdd_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      pbAuthUserAddRequestT pbAuthUserAddResponseT pbAuthUserAddRequestU pbAuthUserAddResponse rfl rfl
      (etcdUserAddSpecV Γ) pbAuthUserAddRequestT_reg pbAuthUserAddResponseT_reg
      (Hauth _ (by simp [v3rpc.authRegs])) hnd) $$ HUserAdd
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Auth/UserGrantRole"
  · rw [ite_eq_left hn] at he
    subst name; cases he
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.Auth/UserGrantRole" (functions etcdserverpb._Auth_UserGrantRole_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      pbAuthUserGrantRoleRequestT pbAuthUserGrantRoleResponseT pbAuthUserGrantRoleRequestU pbAuthUserGrantRoleResponse rfl rfl
      (etcdUserGrantRoleSpecV Γ) pbAuthUserGrantRoleRequestT_reg pbAuthUserGrantRoleResponseT_reg
      (Hauth _ (by simp [v3rpc.authRegs])) hnd) $$ HUserGrantRole
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Auth/RoleAdd"
  · rw [ite_eq_left hn] at he
    subst name; cases he
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.Auth/RoleAdd" (functions etcdserverpb._Auth_RoleAdd_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      pbAuthRoleAddRequestT pbAuthRoleAddResponseT pbAuthRoleAddRequestU pbAuthRoleAddResponse rfl rfl
      (etcdRoleAddSpecV Γ) pbAuthRoleAddRequestT_reg pbAuthRoleAddResponseT_reg
      (Hauth _ (by simp [v3rpc.authRegs])) hnd) $$ HRoleAdd
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Auth/RoleGrantPermission"
  · rw [ite_eq_left hn] at he
    subst name; cases he
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.Auth/RoleGrantPermission" (functions etcdserverpb._Auth_RoleGrantPermission_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      pbAuthRoleGrantPermissionRequestT pbAuthRoleGrantPermissionResponseT pbAuthRoleGrantPermissionRequestU pbAuthRoleGrantPermissionResponse rfl rfl
      (etcdRoleGrantPermissionSpecV Γ) pbAuthRoleGrantPermissionRequestT_reg pbAuthRoleGrantPermissionResponseT_reg
      (Hauth _ (by simp [v3rpc.authRegs])) hnd) $$ HRoleGrantPermission
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Auth/AuthEnable"
  · rw [ite_eq_left hn] at he
    subst name; cases he
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.Auth/AuthEnable" (functions etcdserverpb._Auth_AuthEnable_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      pbAuthEnableRequestT pbAuthEnableResponseT pbAuthEnableRequestU pbAuthEnableResponse rfl rfl
      (etcdAuthEnableSpecV Γ) pbAuthEnableRequestT_reg pbAuthEnableResponseT_reg
      (Hauth _ (by simp [v3rpc.authRegs])) hnd) $$ HAuthEnable
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Auth/AuthDisable"
  · rw [ite_eq_left hn] at he
    subst name; cases he
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.Auth/AuthDisable" (functions etcdserverpb._Auth_AuthDisable_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      pbAuthDisableRequestT pbAuthDisableResponseT pbAuthDisableRequest pbAuthDisableResponse rfl rfl
      (etcdAuthDisableSpecV Γ) pbAuthDisableRequestT_reg pbAuthDisableResponseT_reg
      (Hauth _ (by simp [v3rpc.authRegs])) hnd) $$ HAuthDisable
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Auth/UserDelete"
  · rw [ite_eq_left hn] at he
    subst name; cases he
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.Auth/UserDelete" (functions etcdserverpb._Auth_UserDelete_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      pbAuthUserDeleteRequestT pbAuthUserDeleteResponseT pbAuthUserDeleteRequest pbAuthUserDeleteResponse rfl rfl
      (etcdUserDeleteSpecV Γ) pbAuthUserDeleteRequestT_reg pbAuthUserDeleteResponseT_reg
      (Hauth _ (by simp [v3rpc.authRegs])) hnd) $$ HUserDelete
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Auth/UserRevokeRole"
  · rw [ite_eq_left hn] at he
    subst name; cases he
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.Auth/UserRevokeRole" (functions etcdserverpb._Auth_UserRevokeRole_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      pbAuthUserRevokeRoleRequestT pbAuthUserRevokeRoleResponseT pbAuthUserRevokeRoleRequest pbAuthUserRevokeRoleResponse rfl rfl
      (etcdUserRevokeRoleSpecV Γ) pbAuthUserRevokeRoleRequestT_reg pbAuthUserRevokeRoleResponseT_reg
      (Hauth _ (by simp [v3rpc.authRegs])) hnd) $$ HUserRevokeRole
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Auth/RoleRevokePermission"
  · rw [ite_eq_left hn] at he
    subst name; cases he
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.Auth/RoleRevokePermission" (functions etcdserverpb._Auth_RoleRevokePermission_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      pbAuthRoleRevokePermissionRequestT pbAuthRoleRevokePermissionResponseT pbAuthRoleRevokePermissionRequest pbAuthRoleRevokePermissionResponse rfl rfl
      (etcdRoleRevokePermissionSpecV Γ) pbAuthRoleRevokePermissionRequestT_reg pbAuthRoleRevokePermissionResponseT_reg
      (Hauth _ (by simp [v3rpc.authRegs])) hnd) $$ HRoleRevokePermission
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Auth/RoleDelete"
  · rw [ite_eq_left hn] at he
    subst name; cases he
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.Auth/RoleDelete" (functions etcdserverpb._Auth_RoleDelete_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      pbAuthRoleDeleteRequestT pbAuthRoleDeleteResponseT pbAuthRoleDeleteRequest pbAuthRoleDeleteResponse rfl rfl
      (etcdRoleDeleteSpecV Γ) pbAuthRoleDeleteRequestT_reg pbAuthRoleDeleteResponseT_reg
      (Hauth _ (by simp [v3rpc.authRegs])) hnd) $$ HRoleDelete
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Auth/UserChangePassword"
  · rw [ite_eq_left hn] at he
    subst name; cases he
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.Auth/UserChangePassword" (functions etcdserverpb._Auth_UserChangePassword_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      pbAuthUserChangePasswordRequestT pbAuthUserChangePasswordResponseT pbAuthUserChangePasswordRequest pbAuthUserChangePasswordResponse rfl rfl
      (etcdUserChangePasswordSpecV Γ) pbAuthUserChangePasswordRequestT_reg pbAuthUserChangePasswordResponseT_reg
      (Hauth _ (by simp [v3rpc.authRegs])) hnd) $$ HUserChangePassword
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Auth/UserGet"
  · rw [ite_eq_left hn] at he
    subst name; cases he
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.Auth/UserGet" (functions etcdserverpb._Auth_UserGet_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      pbAuthUserGetRequestT pbAuthUserGetResponseT pbAuthUserGetRequest pbAuthUserGetResponse rfl rfl
      (etcdAuthQuerySpecV authQUserGet Γ) pbAuthUserGetRequestT_reg pbAuthUserGetResponseT_reg
      (Hauth _ (by simp [v3rpc.authRegs])) hnd) $$ HUserGet
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Auth/UserList"
  · rw [ite_eq_left hn] at he
    subst name; cases he
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.Auth/UserList" (functions etcdserverpb._Auth_UserList_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      pbAuthUserListRequestT pbAuthUserListResponseT pbAuthUserListRequest pbAuthUserListResponse rfl rfl
      (etcdAuthQuerySpecV authQUserList Γ) pbAuthUserListRequestT_reg pbAuthUserListResponseT_reg
      (Hauth _ (by simp [v3rpc.authRegs])) hnd) $$ HUserList
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Auth/RoleGet"
  · rw [ite_eq_left hn] at he
    subst name; cases he
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.Auth/RoleGet" (functions etcdserverpb._Auth_RoleGet_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      pbAuthRoleGetRequestT pbAuthRoleGetResponseT pbAuthRoleGetRequest pbAuthRoleGetResponse rfl rfl
      (etcdAuthQuerySpecV authQRoleGet Γ) pbAuthRoleGetRequestT_reg pbAuthRoleGetResponseT_reg
      (Hauth _ (by simp [v3rpc.authRegs])) hnd) $$ HRoleGet
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Auth/RoleList"
  · rw [ite_eq_left hn] at he
    subst name; cases he
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.Auth/RoleList" (functions etcdserverpb._Auth_RoleList_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      pbAuthRoleListRequestT pbAuthRoleListResponseT pbAuthRoleListRequest pbAuthRoleListResponse rfl rfl
      (etcdAuthQuerySpecV authQRoleList Γ) pbAuthRoleListRequestT_reg pbAuthRoleListResponseT_reg
      (Hauth _ (by simp [v3rpc.authRegs])) hnd) $$ HRoleList
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  by_cases hn : name = go!"/etcdserverpb.Auth/AuthStatus"
  · rw [ite_eq_left hn] at he
    subst name; cases he
    ihave Hent := (registeredRun (GF := GF) ics sics regs sregs go!"/etcdserverpb.Auth/AuthStatus" (functions etcdserverpb._Auth_AuthStatus_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty) #pa)
      pbAuthStatusRequestT pbAuthStatusResponseT pbAuthStatusRequest pbAuthStatusResponse rfl rfl
      (etcdAuthQuerySpecV authQAuthStatus Γ) pbAuthStatusRequestT_reg pbAuthStatusResponseT_reg
      (Hauth _ (by simp [v3rpc.authRegs])) hnd) $$ HAuthStatus
    iExactEq Hent; rfl
  rw [ite_eq_right hn] at he
  cases he

end served
end etcd_dist
end EtcdGrove
end Perennial
