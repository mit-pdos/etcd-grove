/- Lean-first (no Rocq counterpart).

**The six further auth-on dist admin clients' shared facts** (#101 item 6, the `authAdmin` workload, 2026-12-21):
what the proofs of `etcd_dist.authd.Auth_{AuthDisable,UserDelete,UserRevokeRole,RoleRevokePermission,RoleDelete,
UserChangePassword}_dist` over the client's `authClient.*.spec` take at each attempt, as `AuthOnClientAdmin.lean`'s
for the first five: each entry's `_Datt` direction (its history update told the attempt's token fact, its reply's
continuation under `|={⊤}=>`, told the member that served it) and its monotonicity in the reply (`postMonoMd`).
These entries (`SvcOnDefs.lean`) take any reply content `c`; `UserChangePassword`'s offers the update for every
request the member may propose (`changePwProposed`) and replies for one (`changePwRepliedV`).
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

/-- **`adminSpecV_Datt` for an entry that replies with any content `c`** (the six further entries). -/
theorem adminSpecV_Datt_any [NetProtoGS] {C : Type} (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq Q ⊢
      monoListLbOwn Γ.kv.rlog L₀ ∗ histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) rq Q ∗
        (∀ _c : C, adminRepliedV Γ.kv.rlog Γ.cl Γ.kv (auth.mdTokenOf md) rq Q L₀ -∗
          |={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗ adminRepliedD eps Γ γR P rq Q) := by
  iintro H
  ihave ⟨H0, H1, H2⟩ := adminSpecV_Datt eps Γ γR hr P om ho conn md rq Q L₀ $$ H
  iframe H0 H1
  iintro %_ Hr
  iapply H2
  iexact Hr

theorem etcdAuthDisableSpecV_Datt [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) irrAuthDisable Q ⊢
      etcdAuthDisableSpecV Γ md (⟨[]⟩ : EtcdPb.AuthDisableReqC)
        (fun (_ : (pbAuthDisableResponse (GF := GF)).M) => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedD eps Γ γR P irrAuthDisable Q)) Ψe := by
  unfold etcdAuthDisableSpecV
  iintro ⟨#HΨe, #Ha, #HL₀, #Hau⟩
  isplitr
  · iexact HΨe
  iexists Q, L₀
  iapply (adminSpecV_Datt_any (C := EtcdPb.AuthDisableRespC) eps Γ γR hr P om ho conn md _ Q L₀)
  iframe Ha HL₀ Hau

theorem etcdUserDeleteSpecV_Datt [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (name : GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserDelete name) Q ⊢
      etcdUserDeleteSpecV Γ md (⟨name, []⟩ : EtcdPb.AuthUserDeleteReqC)
        (fun (_ : (pbAuthUserDeleteResponse (GF := GF)).M) => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedD eps Γ γR P (irrUserDelete name) Q)) Ψe := by
  unfold etcdUserDeleteSpecV
  dsimp only
  iintro ⟨#HΨe, #Ha, #HL₀, #Hau⟩
  isplitr
  · iexact HΨe
  iexists Q, L₀
  iapply (adminSpecV_Datt_any (C := EtcdPb.AuthUserDeleteRespC) eps Γ γR hr P om ho conn md _ Q L₀)
  iframe Ha HL₀ Hau

theorem etcdUserRevokeRoleSpecV_Datt [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (name role : GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserRevokeRole name role) Q ⊢
      etcdUserRevokeRoleSpecV Γ md (⟨name, role, []⟩ : EtcdPb.AuthUserRevokeRoleReqC)
        (fun (_ : (pbAuthUserRevokeRoleResponse (GF := GF)).M) => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedD eps Γ γR P (irrUserRevokeRole name role) Q)) Ψe := by
  unfold etcdUserRevokeRoleSpecV
  dsimp only
  iintro ⟨#HΨe, #Ha, #HL₀, #Hau⟩
  isplitr
  · iexact HΨe
  iexists Q, L₀
  iapply (adminSpecV_Datt_any (C := EtcdPb.AuthUserRevokeRoleRespC) eps Γ γR hr P om ho conn md _ Q L₀)
  iframe Ha HL₀ Hau

theorem etcdRoleRevokePermissionSpecV_Datt [NetProtoGS] (eps : List GoString) (Γ : DistView)
    (γR : ServerRaftNames) (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (conn : Loc) (md : GrpcMd) (role key rangeEnd : GoString)
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrRoleRevokePermission role key rangeEnd) Q ⊢
      etcdRoleRevokePermissionSpecV Γ md (⟨role, key, rangeEnd, []⟩ : EtcdPb.AuthRoleRevokePermissionReqC)
        (fun (_ : (pbAuthRoleRevokePermissionResponse (GF := GF)).M) => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedD eps Γ γR P (irrRoleRevokePermission role key rangeEnd) Q)) Ψe := by
  unfold etcdRoleRevokePermissionSpecV
  dsimp only
  iintro ⟨#HΨe, #Ha, #HL₀, #Hau⟩
  isplitr
  · iexact HΨe
  iexists Q, L₀
  iapply (adminSpecV_Datt_any (C := EtcdPb.AuthRoleRevokePermissionRespC) eps Γ γR hr P om ho conn md _ Q L₀)
  iframe Ha HL₀ Hau

theorem etcdRoleDeleteSpecV_Datt [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (role : GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrRoleDelete role) Q ⊢
      etcdRoleDeleteSpecV Γ md (⟨role, []⟩ : EtcdPb.AuthRoleDeleteReqC)
        (fun (_ : (pbAuthRoleDeleteResponse (GF := GF)).M) => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedD eps Γ γR P (irrRoleDelete role) Q)) Ψe := by
  unfold etcdRoleDeleteSpecV
  dsimp only
  iintro ⟨#HΨe, #Ha, #HL₀, #Hau⟩
  isplitr
  · iexact HΨe
  iexists Q, L₀
  iapply (adminSpecV_Datt_any (C := EtcdPb.AuthRoleDeleteRespC) eps Γ γR hr P om ho conn md _ Q L₀)
  iframe Ha HL₀ Hau

/-- **`etcdUserChangePasswordSpecV` at an attempt** (as `etcdUserAddSpecV_Datt`): the caller's update for every
request the member may propose from the client's wire request `⟨name, pw, [], []⟩` (`changePwProposed name pw []`),
the reply for one of them. -/
theorem etcdUserChangePasswordSpecV_Datt [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (name pw : GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        □ (∀ cm : apply.ChangePasswordModel, ⌜changePwProposed name pw [] cm⌝ →
          histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserChangePassword cm) Q) ⊢
      etcdUserChangePasswordSpecV Γ md (⟨name, pw, [], []⟩ : EtcdPb.AuthUserChangePasswordReqC)
        (fun (_ : (pbAuthUserChangePasswordResponse (GF := GF)).M) => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗ ∃ cm : apply.ChangePasswordModel,
          ⌜changePwProposed name pw [] cm⌝ ∗ adminRepliedD eps Γ γR P (irrUserChangePassword cm) Q)) Ψe := by
  unfold etcdUserChangePasswordSpecV changePwRepliedV
  dsimp only
  iintro ⟨#HΨe, #Ha, #HL₀, #Hau⟩
  isplitr
  · iexact HΨe
  iexists Q, L₀
  isplitr
  · rw [← hr]; iunfold srvReqLogLb at HL₀; iexact HL₀
  isplitr
  · iintro %cm %hcm
    iapply (histAuV_of_Datt γR Γ.kv hr P om ho Γ.cl conn md _ Q)
    iframe Ha
    iapply Hau; ipureintro; exact hcm
  iintro %_ Hr
  icases Hr with ⟨%cm, %hcm, #Hr⟩
  iunfold attTokV at Ha
  imod (tokAttV_of_attempt conn Γ.cl P om md ⊤ (fun _ _ => CoPset.mem_full)) $$ [Ha] with #Ht
  · iexact Ha
  imodintro
  iintro %mid #Hs
  iexists cm
  isplitr
  · ipureintro; exact hcm
  iapply (adminRepliedD_of_V eps Γ γR hr P om ho mid _ _ Q L₀)
  iframe Hs Ht Hr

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
