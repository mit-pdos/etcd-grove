/- Lean-first (no Rocq counterpart).

**The auth-on dist admin clients' shared facts** (#92 authd G2, 2026-12-10): what the proofs of
`etcd_dist.authd.Auth_{UserAdd,UserGrantRole,RoleAdd,RoleGrantPermission,AuthEnable}_dist` over the client's
`authClient.*.spec` take at each attempt (`AuthOnClient.lean`'s design (b)).

* The entry's history update (`histAuV`, an atomic update) is told the attempt's token fact each time it is
  opened (`histAuV_of_Datt`, `aupd_post_stash_upd`: its outer mask holds `grpcConnN`).
* The entry's reply continuation is stated under `|={⊤}=>` and takes the token fact there (`adminSpecV_Datt`,
  the `etcd…SpecV_Datt` of the five entries); the dist proof eliminates the update after the call.
* `adminAttemptPre`: an attempt's precondition at the members' conjunction of a member-independent admin entry,
  its reply told the member that served it (`attemptPre_any`).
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

/-- **`histAuV_of_D` at an attempt**: the token fact taken each time the update is opened
(`aupd_post_stash_upd`). -/
theorem histAuV_of_Datt (γR : ServerRaftNames) (γk : KVNames) (hr : γR.raft.log = γk.rlog)
    (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (cl : Option Cluster) (conn : Loc) (md : GrpcMd)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    attTokV conn cl P om md ∗ histAu γR γk (fun hm => iprop(⌜userOk P hm.username⌝)) rq Q ⊢
      histAuV γk.rlog γk (hdrBindV cl (auth.mdTokenOf md)) rq Q := by
  rw [histAu_eq_V, hr]
  unfold histAuV
  iintro ⟨#Ha, #H⟩
  iapply (aupd_post_stash_upd (attTokV conn cl P om md) (tokAttV cl P om (auth.mdTokenOf md))
    (by unfold attTokV; exact tokAttV_of_attempt conn cl P om md _ grpcConnN_kvAuM))
  rotate_left
  · iframe Ha H
  intro x y
  rcases x with ⟨hs, ⟨⟩⟩
  simp only [Std.Tele.app]
  iintro ⟨#HP, %hm, %L, %e, #Hb, Hr⟩
  isplitl [Hr]
  · iexists hm, L, e
    iframe Hr
    iapply (userOk_of_bindV cl P om ho (auth.mdTokenOf md) hm)
    iframe HP Hb
  iintro H
  iexact H

/-- **The admin entries' client step at an attempt** (`adminSpecV_D` with the token fact from the attempt: in
the update for the history, after the reply's update for the continuation). -/
theorem adminSpecV_Datt [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq Q ⊢
      monoListLbOwn Γ.kv.rlog L₀ ∗ histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) rq Q ∗
        (adminRepliedV Γ.kv.rlog Γ.cl Γ.kv (auth.mdTokenOf md) rq Q L₀ -∗
          |={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗ adminRepliedD eps Γ γR P rq Q) := by
  iintro ⟨#Ha, #HL₀, #Hau⟩
  isplitr
  · rw [← hr]; iunfold srvReqLogLb at HL₀; iexact HL₀
  isplitl []
  · iapply (histAuV_of_Datt γR Γ.kv hr P om ho Γ.cl conn md rq Q)
    iframe Ha Hau
  iintro #Hr
  iunfold attTokV at Ha
  imod (tokAttV_of_attempt conn Γ.cl P om md ⊤ (fun _ _ => CoPset.mem_full)) $$ [Ha] with #Ht
  · iexact Ha
  imodintro
  iintro %mid #Hs
  iapply (adminRepliedD_of_V eps Γ γR hr P om ho mid _ rq Q L₀)
  iframe Hs Ht Hr

/-- **`etcdUserAddSpecV_D` at an attempt**. -/
theorem etcdUserAddSpecV_Datt [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (m : UserAddW) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (Ψe : GoString → IProp GF) (hl : m.name.length ≤ backend.maxKeySize) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        □ (∀ um : apply.UserAddModel, ⌜um.name = m.name ∧ um.noPassword = false⌝ →
          histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserAdd um) Q) ⊢
      etcdUserAddSpecV Γ md m
        (fun _ => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗ ∃ um : apply.UserAddModel,
          ⌜um.name = m.name ∧ um.noPassword = false ∧ um.pwSure⌝ ∗
          adminRepliedD eps Γ γR P (irrUserAdd um) Q)) Ψe := by
  unfold etcdUserAddSpecV
  iintro ⟨#HΨe, #Ha, #HL₀, #Hau⟩
  isplitr
  · iexact HΨe
  iexists Q, L₀
  isplitr
  · ipureintro; exact hl
  isplitr
  · rw [← hr]; iunfold srvReqLogLb at HL₀; iexact HL₀
  isplitr
  · iintro %um %hum
    iapply (histAuV_of_Datt γR Γ.kv hr P om ho Γ.cl conn md _ Q)
    iframe Ha
    iapply Hau; ipureintro; exact ⟨hum.1, hum.2.1⟩
  iintro #Hr
  iunfold attTokV at Ha
  imod (tokAttV_of_attempt conn Γ.cl P om md ⊤ (fun _ _ => CoPset.mem_full)) $$ [Ha] with #Ht
  · iexact Ha
  imodintro
  iintro %mid #Hs
  iapply (userAddRepliedD_of_V eps Γ γR hr P om ho mid _ m.name Q L₀)
  iframe Hs Ht Hr

theorem etcdUserGrantRoleSpecV_Datt [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (ur : GoString × GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (Ψe : GoString → IProp GF) (hl : ur.1.length ≤ backend.maxKeySize) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserGrantRole ur.1 ur.2) Q ⊢
      etcdUserGrantRoleSpecV Γ md ur
        (fun _ => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedD eps Γ γR P (irrUserGrantRole ur.1 ur.2) Q)) Ψe := by
  unfold etcdUserGrantRoleSpecV
  iintro ⟨#HΨe, #Ha, #HL₀, #Hau⟩
  isplitr
  · iexact HΨe
  iexists Q, L₀
  isplitr
  · ipureintro; exact hl
  iapply (adminSpecV_Datt eps Γ γR hr P om ho conn md _ Q L₀)
  iframe Ha HL₀ Hau

theorem etcdRoleAddSpecV_Datt [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (name : GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (Ψe : GoString → IProp GF) (hl : name.length ≤ backend.maxKeySize) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrRoleAdd name) Q ⊢
      etcdRoleAddSpecV Γ md name
        (fun _ => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedD eps Γ γR P (irrRoleAdd name) Q)) Ψe := by
  unfold etcdRoleAddSpecV
  iintro ⟨#HΨe, #Ha, #HL₀, #Hau⟩
  isplitr
  · iexact HΨe
  iexists Q, L₀
  isplitr
  · ipureintro; exact hl
  iapply (adminSpecV_Datt eps Γ γR hr P om ho conn md _ Q L₀)
  iframe Ha HL₀ Hau

theorem etcdRoleGrantPermissionSpecV_Datt [NetProtoGS] (eps : List GoString) (Γ : DistView)
    (γR : ServerRaftNames) (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (conn : Loc) (md : GrpcMd) (nw : GoString × auth.PermW)
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Ψe : GoString → IProp GF) (hl : nw.1.length ≤ backend.maxKeySize) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝))
          (irrRoleGrantPermission nw.1 (some nw.2)) Q ⊢
      etcdRoleGrantPermissionSpecV Γ md nw
        (fun _ => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedD eps Γ γR P (irrRoleGrantPermission nw.1 (some nw.2)) Q)) Ψe := by
  unfold etcdRoleGrantPermissionSpecV
  iintro ⟨#HΨe, #Ha, #HL₀, #Hau⟩
  isplitr
  · iexact HΨe
  iexists Q, L₀
  isplitr
  · ipureintro; exact hl
  iapply (adminSpecV_Datt eps Γ γR hr P om ho conn md _ Q L₀)
  iframe Ha HL₀ Hau

theorem etcdAuthEnableSpecV_Datt [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) irrAuthEnable Q ⊢
      etcdAuthEnableSpecV Γ md ()
        (fun _ => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedD eps Γ γR P irrAuthEnable Q)) Ψe := by
  unfold etcdAuthEnableSpecV
  iintro ⟨#HΨe, #Ha, #HL₀, #Hau⟩
  isplitr
  · iexact HΨe
  iexists Q, L₀
  iapply (adminSpecV_Datt eps Γ γR hr P om ho conn md _ Q L₀)
  iframe Ha HL₀ Hau

/-! ## The entries are monotone in their replies -/

theorem etcdUserAddSpecV_mono (Γ : DistView) :
    postMonoMd (Req := pbAuthUserAddRequest) (Rep := pbAuthUserAddResponse) (etcdUserAddSpecV (GF := GF) Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdUserAddSpecV
  iintro ⟨⟨#HΨ, %Q, %L₀, Hl, #HL₀, Hau, Hk⟩, #Hw⟩
  isplitr
  · iexact HΨ
  iexists Q, L₀
  iframe Hl HL₀ Hau
  iintro Hr
  ihave Hr := Hk $$ Hr
  ispecialize Hw $$ %(() : Unit) Hr
  iexact Hw

theorem etcdUserGrantRoleSpecV_mono (Γ : DistView) :
    postMonoMd (Req := pbAuthUserGrantRoleRequest) (Rep := pbAuthUserGrantRoleResponse)
      (etcdUserGrantRoleSpecV (GF := GF) Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdUserGrantRoleSpecV
  iintro ⟨⟨#HΨ, %Q, %L₀, Hl, #HL₀, Hau, Hk⟩, #Hw⟩
  isplitr
  · iexact HΨ
  iexists Q, L₀
  iframe Hl HL₀ Hau
  iintro Hr
  ihave Hr := Hk $$ Hr
  ispecialize Hw $$ %(() : Unit) Hr
  iexact Hw

theorem etcdRoleAddSpecV_mono (Γ : DistView) :
    postMonoMd (Req := pbAuthRoleAddRequest) (Rep := pbAuthRoleAddResponse) (etcdRoleAddSpecV (GF := GF) Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdRoleAddSpecV
  iintro ⟨⟨#HΨ, %Q, %L₀, Hl, #HL₀, Hau, Hk⟩, #Hw⟩
  isplitr
  · iexact HΨ
  iexists Q, L₀
  iframe Hl HL₀ Hau
  iintro Hr
  ihave Hr := Hk $$ Hr
  ispecialize Hw $$ %(() : Unit) Hr
  iexact Hw

theorem etcdRoleGrantPermissionSpecV_mono (Γ : DistView) :
    postMonoMd (Req := pbAuthRoleGrantPermissionRequest) (Rep := pbAuthRoleGrantPermissionResponse)
      (etcdRoleGrantPermissionSpecV (GF := GF) Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdRoleGrantPermissionSpecV
  iintro ⟨⟨#HΨ, %Q, %L₀, Hl, #HL₀, Hau, Hk⟩, #Hw⟩
  isplitr
  · iexact HΨ
  iexists Q, L₀
  iframe Hl HL₀ Hau
  iintro Hr
  ihave Hr := Hk $$ Hr
  ispecialize Hw $$ %(() : Unit) Hr
  iexact Hw

theorem etcdAuthEnableSpecV_mono (Γ : DistView) :
    postMonoMd (Req := pbAuthEnableRequest) (Rep := pbAuthEnableResponse) (etcdAuthEnableSpecV (GF := GF) Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdAuthEnableSpecV
  iintro ⟨⟨#HΨ, %Q, %L₀, #HL₀, Hau, Hk⟩, #Hw⟩
  isplitr
  · iexact HΨ
  iexists Q, L₀
  iframe HL₀ Hau
  iintro Hr
  ihave Hr := Hk $$ Hr
  ispecialize Hw $$ %(() : Unit) Hr
  iexact Hw

/-! ## An admin call's precondition at every member -/

/-- **The precondition of a call to the endpoints of `ms` of a member-independent entry `S`, at every attempt**
(`attemptPre_any` at the constant family): the entry from the attempt's token fact (`attTokV`), its reply `Ψ`
told the member that served it gives the caller's `Φ`. (`Φ`, `Ψ` are explicit, so that a caller passes them with
binders of the reply's model type as its spec states it: `iapply` unifies at reducible transparency.) -/
theorem adminAttemptPre [π : NetProtoGS] {Req Rep : ProtoMsg GF} (Γ : DistView) (conn : Loc) (P : Option GoString)
    (om : GrpcMd) (ms : List (GoString × w64)) (S : GrpcSpecMd Req Rep) (hS : postMonoMd S) (m : Req.M)
    (Φ Ψ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) :
    attemptTokOk conn (userTokP (GF := GF) Γ.cl P) ∗
      (□ ∀ md, attTokV conn Γ.cl P om md -∗ S md m Ψ Ψe) ∗
      (□ ∀ mid r, servedBy (ms.map Prod.fst) Γ mid -∗ Ψ r -∗ Φ r) ∗
      ([∗list] x ∈ ms, etcdAddrAt (Gg := hG.goose_globalGS) x.1 Γ x.2) ⊢
      attemptPre conn om (anySpecMd ms (fun _ => S)) m Φ Ψe := by
  iintro ⟨#Hat, #Hpre, #Hpost, #Hms⟩
  iapply (attemptPre_any Γ conn om ms (fun _ => S) (fun _ => hS) m Φ Ψe (fun _ => Ψ))
  isplitl []
  · imodintro
    iintro %mid %md #Hmd
    iapply Hpre
    iunfold attTokV
    iframe Hat Hmd
  isplitl []
  · iexact Hpost
  iexact Hms

/-- The admin calls' reply step: an update to a post at any member that served the call. -/
theorem adminReplyStep [π : NetProtoGS] (eps : List GoString) (Γ : DistView) (Post : IProp GF) (mid : w64) :
    servedBy eps Γ mid ⊢ ((|={⊤}=> ∀ mid' : w64, servedBy eps Γ mid' -∗ Post) -∗ |={⊤}=> Post) := by
  iintro #Hs H
  imod H with H
  imodintro
  iapply H
  iexact Hs

end client

end authon
end etcd_dist
end EtcdGrove
end Perennial
