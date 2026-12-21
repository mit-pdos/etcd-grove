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
  iintro ⟨⟨#HΨ, %Q, %L₀, #HL₀, Hau, Hk⟩, #Hw⟩
  isplitr
  · iexact HΨ
  iexists Q, L₀
  iframe HL₀ Hau
  iintro %c Hr
  ihave Hr := Hk $$ %c Hr
  ispecialize Hw $$ %c Hr
  iexact Hw

theorem etcdUserDeleteSpecV_mono (Γ : DistView) :
    postMonoMd (Req := pbAuthUserDeleteRequest) (Rep := pbAuthUserDeleteResponse) (etcdUserDeleteSpecV (GF := GF) Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdUserDeleteSpecV
  iintro ⟨⟨#HΨ, %Q, %L₀, #HL₀, Hau, Hk⟩, #Hw⟩
  isplitr
  · iexact HΨ
  iexists Q, L₀
  iframe HL₀ Hau
  iintro %c Hr
  ihave Hr := Hk $$ %c Hr
  ispecialize Hw $$ %c Hr
  iexact Hw

theorem etcdUserRevokeRoleSpecV_mono (Γ : DistView) :
    postMonoMd (Req := pbAuthUserRevokeRoleRequest) (Rep := pbAuthUserRevokeRoleResponse)
      (etcdUserRevokeRoleSpecV (GF := GF) Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdUserRevokeRoleSpecV
  iintro ⟨⟨#HΨ, %Q, %L₀, #HL₀, Hau, Hk⟩, #Hw⟩
  isplitr
  · iexact HΨ
  iexists Q, L₀
  iframe HL₀ Hau
  iintro %c Hr
  ihave Hr := Hk $$ %c Hr
  ispecialize Hw $$ %c Hr
  iexact Hw

theorem etcdRoleRevokePermissionSpecV_mono (Γ : DistView) :
    postMonoMd (Req := pbAuthRoleRevokePermissionRequest) (Rep := pbAuthRoleRevokePermissionResponse)
      (etcdRoleRevokePermissionSpecV (GF := GF) Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdRoleRevokePermissionSpecV
  iintro ⟨⟨#HΨ, %Q, %L₀, #HL₀, Hau, Hk⟩, #Hw⟩
  isplitr
  · iexact HΨ
  iexists Q, L₀
  iframe HL₀ Hau
  iintro %c Hr
  ihave Hr := Hk $$ %c Hr
  ispecialize Hw $$ %c Hr
  iexact Hw

theorem etcdRoleDeleteSpecV_mono (Γ : DistView) :
    postMonoMd (Req := pbAuthRoleDeleteRequest) (Rep := pbAuthRoleDeleteResponse) (etcdRoleDeleteSpecV (GF := GF) Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdRoleDeleteSpecV
  iintro ⟨⟨#HΨ, %Q, %L₀, #HL₀, Hau, Hk⟩, #Hw⟩
  isplitr
  · iexact HΨ
  iexists Q, L₀
  iframe HL₀ Hau
  iintro %c Hr
  ihave Hr := Hk $$ %c Hr
  ispecialize Hw $$ %c Hr
  iexact Hw

theorem etcdUserChangePasswordSpecV_mono (Γ : DistView) :
    postMonoMd (Req := pbAuthUserChangePasswordRequest) (Rep := pbAuthUserChangePasswordResponse)
      (etcdUserChangePasswordSpecV (GF := GF) Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdUserChangePasswordSpecV
  iintro ⟨⟨#HΨ, %Q, %L₀, #HL₀, Hau, Hk⟩, #Hw⟩
  isplitr
  · iexact HΨ
  iexists Q, L₀
  iframe HL₀ Hau
  iintro %c Hr
  ihave Hr := Hk $$ %c Hr
  ispecialize Hw $$ %c Hr
  iexact Hw

end client

end authon
end etcd_dist
end EtcdGrove
end Perennial
