/- Lean-first (no Rocq counterpart).

**The auth-on dist admin clients' entries are monotone in their replies** (#92 authd G2, 2026-12-10): `postMonoMd` of
the `UserAdd`, `UserGrantRole`, `RoleAdd`, `RoleGrantPermission` and `AuthEnable` entries of `etcdSvcOn`, which the
proofs of `etcd_dist.authd.Auth_<M>_dist.wp_proofO` take (`AuthOnClientAdminO.lean`). (#101 item 6 D, 2026-12-21: the
persistent update's `_Datt` lemmas, `adminAttemptPre` and `adminReplyStep` retired with the direct proofs of the
persistent forms, now derived from the `.specO` forms; their once-only successors are in `AuthOnClientAdminO.lean`.)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnAdminV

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

theorem etcdUserAddSpecV_mono (Γ : DistView) :
    postMonoMd (Req := pbAuthUserAddRequestU) (Rep := pbAuthUserAddResponse) (etcdUserAddSpecV (GF := GF) Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdUserAddSpecV
  iintro ⟨⟨%Q, %L₀, %U, Hl, #HL₀, Hau, #HUV, Hk⟩, #Hw⟩
  iexists Q, L₀, U
  iframe Hl HL₀ Hau HUV
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro Hr
    ihave Hr := Hk $$ Hr
    ispecialize Hw $$ %(() : Unit) Hr
    iexact Hw
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

theorem etcdUserGrantRoleSpecV_mono (Γ : DistView) :
    postMonoMd (Req := pbAuthUserGrantRoleRequestU) (Rep := pbAuthUserGrantRoleResponse)
      (etcdUserGrantRoleSpecV (GF := GF) Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdUserGrantRoleSpecV
  iintro ⟨⟨%Q, %L₀, %U, Hl, #HL₀, Hau, #HUV, Hk⟩, #Hw⟩
  iexists Q, L₀, U
  iframe Hl HL₀ Hau HUV
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro Hr
    ihave Hr := Hk $$ Hr
    ispecialize Hw $$ %(() : Unit) Hr
    iexact Hw
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

theorem etcdRoleAddSpecV_mono (Γ : DistView) :
    postMonoMd (Req := pbAuthRoleAddRequestU) (Rep := pbAuthRoleAddResponse) (etcdRoleAddSpecV (GF := GF) Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdRoleAddSpecV
  iintro ⟨⟨%Q, %L₀, %U, Hl, #HL₀, Hau, #HUV, Hk⟩, #Hw⟩
  iexists Q, L₀, U
  iframe Hl HL₀ Hau HUV
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro Hr
    ihave Hr := Hk $$ Hr
    ispecialize Hw $$ %(() : Unit) Hr
    iexact Hw
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

theorem etcdRoleGrantPermissionSpecV_mono (Γ : DistView) :
    postMonoMd (Req := pbAuthRoleGrantPermissionRequestU) (Rep := pbAuthRoleGrantPermissionResponse)
      (etcdRoleGrantPermissionSpecV (GF := GF) Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdRoleGrantPermissionSpecV
  iintro ⟨⟨%Q, %L₀, %U, Hl, #HL₀, Hau, #HUV, Hk⟩, #Hw⟩
  iexists Q, L₀, U
  iframe Hl HL₀ Hau HUV
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro Hr
    ihave Hr := Hk $$ Hr
    ispecialize Hw $$ %(() : Unit) Hr
    iexact Hw
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

theorem etcdAuthEnableSpecV_mono (Γ : DistView) :
    postMonoMd (Req := pbAuthEnableRequestU) (Rep := pbAuthEnableResponse) (etcdAuthEnableSpecV (GF := GF) Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdAuthEnableSpecV
  iintro ⟨⟨%Q, %L₀, %U, #HL₀, Hau, #HUV, Hk⟩, #Hw⟩
  iexists Q, L₀, U
  iframe HL₀ Hau HUV
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro Hr
    ihave Hr := Hk $$ Hr
    ispecialize Hw $$ %(() : Unit) Hr
    iexact Hw
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

end client

end authon
end etcd_dist
end EtcdGrove
end Perennial
