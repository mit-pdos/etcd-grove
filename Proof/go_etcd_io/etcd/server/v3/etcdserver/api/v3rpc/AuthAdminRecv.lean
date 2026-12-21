/-
**What the Auth service's handlers have of the six further admin requests** (#101 item 6, 2026-12-21, the
`authAdmin` workload): the decoded request's model (`client/v3/InvAuthAdmin.lean`: the instance's frozen view,
`EtcdPb.auth<X>ReqRoC`, or for `UserChangePassword` the owned `authUserChangePasswordReqOwnC`) gives what the
server's entry points take (`EtcdServer.<X>.spec`'s request predicate, `apply.auth<X>Is`, and its unknown fields
read-only, `apply.ufRoIs`; `UserChangePassword`'s name read-only and its passwords owned). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvAuthAdmin
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.IrrDecoded

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

theorem authDisableReq_recv (r : Loc) (m : AuthDisableReqC) :
    authDisableReqRoC (GF := GF) r m ⊢
      ⌜r ≠ null⌝ ∗ apply.ufRoIs etcdserverpb.AuthDisableRequest r := by
  iintro #H
  ihave #Hu := authDisableReqRoC_ufRo r m $$ H
  iunfold authDisableReqRoC at H
  icases H with ⟨%Hr, -⟩
  isplitr
  · ipureintro; exact Hr
  iunfold apply.ufRoIs; iexists m.uf; iexact Hu

theorem userDeleteReq_recv (r : Loc) (m : AuthUserDeleteReqC) :
    authUserDeleteReqRoC (GF := GF) r m ⊢
      apply.authUserDeleteIs r m.name ∗ apply.ufRoIs etcdserverpb.AuthUserDeleteRequest r := by
  iintro #H
  ihave #Hu := authUserDeleteReqRoC_ufRo r m $$ H
  ihave #Hq := apply.userDelete_ro r m $$ H
  iframe Hq
  iunfold apply.ufRoIs; iexists m.uf; iexact Hu

theorem userRevokeRoleReq_recv (r : Loc) (m : AuthUserRevokeRoleReqC) :
    authUserRevokeRoleReqRoC (GF := GF) r m ⊢
      apply.authUserRevokeRoleIs r (m.name, m.role) ∗
        apply.ufRoIs etcdserverpb.AuthUserRevokeRoleRequest r := by
  iintro #H
  ihave #Hu := authUserRevokeRoleReqRoC_ufRo r m $$ H
  ihave #Hq := apply.revokeRole_ro r m $$ H
  iframe Hq
  iunfold apply.ufRoIs; iexists m.uf; iexact Hu

theorem roleRevokePermissionReq_recv (r : Loc) (m : AuthRoleRevokePermissionReqC) :
    authRoleRevokePermissionReqRoC (GF := GF) r m ⊢
      apply.authRoleRevokePermissionIs r (m.role, m.key, m.rangeEnd) ∗
        apply.ufRoIs etcdserverpb.AuthRoleRevokePermissionRequest r := by
  iintro #H
  ihave #Hu := authRoleRevokePermissionReqRoC_ufRo r m $$ H
  ihave #Hq := apply.revokePerm_ro r m $$ H
  iframe Hq
  iunfold apply.ufRoIs; iexists m.uf; iexact Hu

theorem roleDeleteReq_recv (r : Loc) (m : AuthRoleDeleteReqC) :
    authRoleDeleteReqRoC (GF := GF) r m ⊢
      apply.authRoleDeleteIs r m.role ∗ apply.ufRoIs etcdserverpb.AuthRoleDeleteRequest r := by
  iintro #H
  ihave #Hu := authRoleDeleteReqRoC_ufRo r m $$ H
  ihave #Hq := apply.roleDelete_ro r m $$ H
  iframe Hq
  iunfold apply.ufRoIs; iexists m.uf; iexact Hu

/-- **A decoded `*AuthUserChangePasswordRequest`, owned**, gives what `EtcdServer.UserChangePassword` takes (after an
update: the `Name` cell and the unknown fields persisted): its name read-only, its unknown fields read-only, its
passwords owned. -/
theorem userChangePasswordReq_recvOwn (r : Loc) (m : AuthUserChangePasswordReqC) :
    authUserChangePasswordReqOwnC (GF := GF) r m ⊢
      |={⊤}=> structFieldRef etcdserverpb.AuthUserChangePasswordRequest go!"Name" r ↦□ m.name ∗
        apply.ufRoIs etcdserverpb.AuthUserChangePasswordRequest r ∗
        structFieldRef etcdserverpb.AuthUserChangePasswordRequest go!"Password" r ↦ m.password ∗
        structFieldRef etcdserverpb.AuthUserChangePasswordRequest go!"HashedPassword" r ↦ m.hashedPassword := by
  unfold authUserChangePasswordReqOwnC authUserChangePasswordReqOwnAt authUserChangePasswordReqOwnV
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, Hus⟩, %Hv⟩, -⟩
  obtain ⟨h1, h2, h3, -⟩ := Hv
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨-, HN, HP, HH, HU, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ v.Name').dfractional_persist _ $$ HN with #HN
  imod (typedPointsto_dfractional (GF := GF) _ v.unknownFields').dfractional_persist _ $$ HU with #HU
  imod (ownSlice_persist _ _ _) $$ Hus with #Hus
  imodintro
  rw [← h1, ← h2, ← h3]
  iframe HN HP HH
  iunfold apply.ufRoIs
  iexists m.uf
  iunfold pbUfRo
  iexists v.unknownFields'
  iframe HU Hus

end laws

end v3rpc
end EtcdGrove
end Perennial
