/- Lean-first (no Rocq counterpart).

**The six further auth-on dist admin entries are monotone in their replies** (#101 item 6, the `authAdmin` workload,
2026-12-21): `postMonoMd` of the `AuthDisable`, `UserDelete`, `UserRevokeRole`, `RoleRevokePermission`, `RoleDelete`
and `UserChangePassword` entries (`SvcOnDefs.lean`; they take any reply content `c`), as `AuthOnClientAdmin.lean`'s
for the first five. (Stage (D): their persistent `_Datt` lemmas retired; `AuthOnClientAdminO.lean` has the once-only
successors.)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnClientAdmin

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open authd

section client
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-! ## The entries are monotone in their replies -/

theorem etcdAuthDisableSpecV_mono (Γ : DistView) :
    postMonoMd (Req := pbAuthDisableRequest) (Rep := pbAuthDisableResponse) (etcdAuthDisableSpecV (GF := GF) Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdAuthDisableSpecV
  iintro ⟨⟨%Q, %L₀, %U, #HL₀, Hau, #HUV, Hk⟩, #Hw⟩
  iexists Q, L₀, U
  iframe HL₀ Hau HUV
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro %c Hr
    ihave Hr := Hk $$ %c Hr
    ispecialize Hw $$ %c Hr
    iexact Hw
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

theorem etcdUserDeleteSpecV_mono (Γ : DistView) :
    postMonoMd (Req := pbAuthUserDeleteRequest) (Rep := pbAuthUserDeleteResponse) (etcdUserDeleteSpecV (GF := GF) Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdUserDeleteSpecV
  iintro ⟨⟨%Q, %L₀, %U, #HL₀, Hau, #HUV, Hk⟩, #Hw⟩
  iexists Q, L₀, U
  iframe HL₀ Hau HUV
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro %c Hr
    ihave Hr := Hk $$ %c Hr
    ispecialize Hw $$ %c Hr
    iexact Hw
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

theorem etcdUserRevokeRoleSpecV_mono (Γ : DistView) :
    postMonoMd (Req := pbAuthUserRevokeRoleRequest) (Rep := pbAuthUserRevokeRoleResponse)
      (etcdUserRevokeRoleSpecV (GF := GF) Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdUserRevokeRoleSpecV
  iintro ⟨⟨%Q, %L₀, %U, #HL₀, Hau, #HUV, Hk⟩, #Hw⟩
  iexists Q, L₀, U
  iframe HL₀ Hau HUV
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro %c Hr
    ihave Hr := Hk $$ %c Hr
    ispecialize Hw $$ %c Hr
    iexact Hw
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

theorem etcdRoleRevokePermissionSpecV_mono (Γ : DistView) :
    postMonoMd (Req := pbAuthRoleRevokePermissionRequest) (Rep := pbAuthRoleRevokePermissionResponse)
      (etcdRoleRevokePermissionSpecV (GF := GF) Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdRoleRevokePermissionSpecV
  iintro ⟨⟨%Q, %L₀, %U, #HL₀, Hau, #HUV, Hk⟩, #Hw⟩
  iexists Q, L₀, U
  iframe HL₀ Hau HUV
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro %c Hr
    ihave Hr := Hk $$ %c Hr
    ispecialize Hw $$ %c Hr
    iexact Hw
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

theorem etcdRoleDeleteSpecV_mono (Γ : DistView) :
    postMonoMd (Req := pbAuthRoleDeleteRequest) (Rep := pbAuthRoleDeleteResponse) (etcdRoleDeleteSpecV (GF := GF) Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdRoleDeleteSpecV
  iintro ⟨⟨%Q, %L₀, %U, #HL₀, Hau, #HUV, Hk⟩, #Hw⟩
  iexists Q, L₀, U
  iframe HL₀ Hau HUV
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro %c Hr
    ihave Hr := Hk $$ %c Hr
    ispecialize Hw $$ %c Hr
    iexact Hw
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

theorem etcdUserChangePasswordSpecV_mono (Γ : DistView) :
    postMonoMd (Req := pbAuthUserChangePasswordRequest) (Rep := pbAuthUserChangePasswordResponse)
      (etcdUserChangePasswordSpecV (GF := GF) Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdUserChangePasswordSpecV
  iintro ⟨⟨%Q, %L₀, %U, #HL₀, Hau, #HUV, Hk⟩, #Hw⟩
  iexists Q, L₀, U
  iframe HL₀ Hau HUV
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro %c Hr
    ihave Hr := Hk $$ %c Hr
    ispecialize Hw $$ %c Hr
    iexact Hw
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

end client

end authon
end etcd_dist
end EtcdGrove
end Perennial
