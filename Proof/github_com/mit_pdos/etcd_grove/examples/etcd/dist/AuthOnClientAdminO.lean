/- Lean-first (no Rocq counterpart).

**The auth-on dist admin clients' shared facts for the `.specO` forms** (#101 item 6, option 2, stage (D), 2026-12-21):
what the proofs of the eleven `etcd_dist.authd.Auth_<M>_dist.wp_proofO` over the client's `authClient.<M>.spec` take
(the persistent forms `Auth_<M>_dist.spec` are derived from the `.specO` forms).

* The history update fired at most once (`histAu1`, an ordinary resource) is told the attempt's token fact
  (`histAuV_of_Datt1`); it is the entry's caller's resource, so a refused attempt gives it back (`refundBack`).
* The success reply gives `adminRepliedDL` (the caller's `L₀` below the reply's prefix: `adminRepliedDL_of_V`).
* `adminPre_of_au`: the call's precondition (`adminPre`) from the update, given back after each refusal (`refundPre`), on
  any client (S12, 2026-12-22; until then only on a one-attempt one, `onceClient cl`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnClientAdmin6
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnceDefs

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

/-! ## The update fired at most once, at an attempt -/

/-- **The update fired at most once (`histAu1`) at an attempt, at the view**: the token fact taken each time it is opened. -/
theorem histAuV_of_Datt1 (γR : ServerRaftNames) (γk : KVNames) (hr : γR.raft.log = γk.rlog)
    (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (cl : Option Cluster) (conn : Loc) (md : GrpcMd)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    attTokV conn cl P om md ∗ histAu1 γR γk (fun hm => iprop(⌜userOk P hm.username⌝)) rq Q ⊢
      histAuV γk.rlog γk (hdrBindV cl (auth.mdTokenOf md)) rq Q := by
  rw [histAu1_eq_V, hr]
  unfold histAuV
  iintro ⟨#Ha, H⟩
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

/-- **A call's error outcome that gives the resource `R` back after a refusal** (`refundPre`'s, #101 item 6 S12). -/
def refundBack (R : IProp GF) (d : GoString) : IProp GF :=
  iprop(⌜d ∈ go_etcd_io.etcd.cache.v3.refusalDescs⌝ -∗ ▷ R)

/-- An entry that gives `U` back after a refusal does so by its error outcome. -/
theorem adminErrBack_refund (U : IProp GF) : ⊢ adminErrBack U (refundBack (GF := GF) U) := by
  unfold adminErrBack refundBack
  iintro %d H
  iexact H

/-- **The admin entries' client step at an attempt, above `L₀`** (for an update fired at most
once, its reply `adminRepliedDL`): the caller's resource is its update at its principal, which gives the attempt's
(`histAuV_of_Datt1`) and is back after a refusal, for the next attempt at whatever token. -/
theorem adminSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq Q ⊢
      monoListLbOwn Γ.kv.rlog L₀ ∗ histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq Q ∗
        □ (histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq Q -∗
          histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) rq Q) ∗
        ((adminRepliedV Γ.kv.rlog Γ.cl Γ.kv (auth.mdTokenOf md) rq Q L₀ -∗
            |={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗ adminRepliedDL eps Γ γR P rq Q L₀) ∧
          adminErrBack (histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq Q)
            (refundBack (histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq Q))) := by
  iintro ⟨#Ha, #HL₀, Hau⟩
  isplitr
  · rw [← hr]; iunfold srvReqLogLb at HL₀; iexact HL₀
  isplitl [Hau]
  · iexact Hau
  isplitr
  · iintro !> Hau
    iapply (histAuV_of_Datt1 γR Γ.kv hr P om ho Γ.cl conn md rq Q)
    iframe Ha Hau
  isplit
  rotate_left
  · iapply adminErrBack_refund
  iintro #Hr
  iunfold attTokV at Ha
  imod (tokAttV_of_attempt conn Γ.cl P om md ⊤ (fun _ _ => CoPset.mem_full)) $$ [Ha] with #Ht
  · iexact Ha
  imodintro
  iintro %mid #Hs
  iapply (adminRepliedDL_of_V eps Γ γR hr P om ho mid _ rq Q L₀)
  iframe Hs Ht Hr

/-- `adminSpecV_DattL` for an entry that replies with any content `c`. -/
theorem adminSpecV_DattL_any [NetProtoGS] {C : Type} (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq Q ⊢
      monoListLbOwn Γ.kv.rlog L₀ ∗ histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq Q ∗
        □ (histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq Q -∗
          histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) rq Q) ∗
        ((∀ _c : C, adminRepliedV Γ.kv.rlog Γ.cl Γ.kv (auth.mdTokenOf md) rq Q L₀ -∗
            |={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗ adminRepliedDL eps Γ γR P rq Q L₀) ∧
          adminErrBack (histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq Q)
            (refundBack (histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq Q))) := by
  iintro H
  ihave ⟨H0, H1, H2, H3⟩ := adminSpecV_DattL eps Γ γR hr P om ho conn md rq Q L₀ $$ H
  iframe H0 H1 H2
  isplit
  · icases H3 with ⟨H3, -⟩
    iintro %_ Hr
    iapply H3
    iexact Hr
  · icases H3 with ⟨-, H3⟩
    iexact H3

/-! ## The eleven entries at an attempt, above `L₀` -/

theorem etcdUserAddSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (m : UserAddW) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (hl : m.name.length ≤ backend.maxKeySize) :
    attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        (∀ um : apply.UserAddModel, ⌜um.name = m.name ∧ um.noPassword = false⌝ →
          histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserAdd um) Q) ⊢
      etcdUserAddSpecV Γ md m
        (fun _ => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗ ∃ um : apply.UserAddModel,
          ⌜um.name = m.name ∧ um.noPassword = false ∧ um.pwSure⌝ ∗
          adminRepliedDL eps Γ γR P (irrUserAdd um) Q L₀))
        (refundBack iprop(∀ um : apply.UserAddModel, ⌜um.name = m.name ∧ um.noPassword = false⌝ → histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserAdd um) Q)) := by
  unfold etcdUserAddSpecV
  iintro ⟨#Ha, #HL₀, Hau⟩
  iexists Q, L₀, iprop(∀ um : apply.UserAddModel, ⌜um.name = m.name ∧ um.noPassword = false⌝ → histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserAdd um) Q)
  isplitr
  · ipureintro; exact hl
  isplitr
  · rw [← hr]; iunfold srvReqLogLb at HL₀; iexact HL₀
  isplitl [Hau]
  · iexact Hau
  isplitr
  · iintro !> Hau %um %hum
    iapply (histAuV_of_Datt1 γR Γ.kv hr P om ho Γ.cl conn md _ Q)
    iframe Ha
    iapply Hau; ipureintro; exact ⟨hum.1, hum.2.1⟩
  isplit
  rotate_left
  · iapply adminErrBack_refund
  iintro #Hr
  iunfold attTokV at Ha
  imod (tokAttV_of_attempt conn Γ.cl P om md ⊤ (fun _ _ => CoPset.mem_full)) $$ [Ha] with #Ht
  · iexact Ha
  imodintro
  iintro %mid #Hs
  iunfold userAddRepliedV at Hr
  icases Hr with ⟨%um, %Hum, #Hr⟩
  iexists um
  isplitr
  · ipureintro; exact Hum
  iapply (adminRepliedDL_of_V eps Γ γR hr P om ho mid _ (irrUserAdd um) Q L₀)
  iframe Hs Ht Hr

theorem etcdUserGrantRoleSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (ur : GoString × GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (hl : ur.1.length ≤ backend.maxKeySize) :
    attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserGrantRole ur.1 ur.2) Q ⊢
      etcdUserGrantRoleSpecV Γ md ur
        (fun _ => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedDL eps Γ γR P (irrUserGrantRole ur.1 ur.2) Q L₀))
        (refundBack iprop(histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserGrantRole ur.1 ur.2) Q)) := by
  unfold etcdUserGrantRoleSpecV
  iintro H
  iexists Q, L₀, iprop(histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserGrantRole ur.1 ur.2) Q)
  isplitr
  · ipureintro; exact hl
  iapply (adminSpecV_DattL eps Γ γR hr P om ho conn md _ Q L₀)
  iexact H

theorem etcdRoleAddSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (name : GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (hl : name.length ≤ backend.maxKeySize) :
    attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrRoleAdd name) Q ⊢
      etcdRoleAddSpecV Γ md name
        (fun _ => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedDL eps Γ γR P (irrRoleAdd name) Q L₀))
        (refundBack iprop(histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrRoleAdd name) Q)) := by
  unfold etcdRoleAddSpecV
  iintro H
  iexists Q, L₀, iprop(histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrRoleAdd name) Q)
  isplitr
  · ipureintro; exact hl
  iapply (adminSpecV_DattL eps Γ γR hr P om ho conn md _ Q L₀)
  iexact H

theorem etcdRoleGrantPermissionSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView)
    (γR : ServerRaftNames) (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (conn : Loc) (md : GrpcMd) (nw : GoString × auth.PermW)
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (hl : nw.1.length ≤ backend.maxKeySize) :
    attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝))
          (irrRoleGrantPermission nw.1 (some nw.2)) Q ⊢
      etcdRoleGrantPermissionSpecV Γ md nw
        (fun _ => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedDL eps Γ γR P (irrRoleGrantPermission nw.1 (some nw.2)) Q L₀))
        (refundBack iprop(histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrRoleGrantPermission nw.1 (some nw.2)) Q)) := by
  unfold etcdRoleGrantPermissionSpecV
  iintro H
  iexists Q, L₀, iprop(histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrRoleGrantPermission nw.1 (some nw.2)) Q)
  isplitr
  · ipureintro; exact hl
  iapply (adminSpecV_DattL eps Γ γR hr P om ho conn md _ Q L₀)
  iexact H

theorem etcdAuthEnableSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) irrAuthEnable Q ⊢
      etcdAuthEnableSpecV Γ md ()
        (fun _ => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedDL eps Γ γR P irrAuthEnable Q L₀))
        (refundBack iprop(histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) irrAuthEnable Q)) := by
  unfold etcdAuthEnableSpecV
  iintro H
  iexists Q, L₀, iprop(histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) irrAuthEnable Q)
  iapply (adminSpecV_DattL eps Γ γR hr P om ho conn md _ Q L₀)
  iexact H

theorem etcdAuthDisableSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) irrAuthDisable Q ⊢
      etcdAuthDisableSpecV Γ md (⟨[]⟩ : EtcdPb.AuthDisableReqC)
        (fun (_ : (pbAuthDisableResponse (GF := GF)).M) => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedDL eps Γ γR P irrAuthDisable Q L₀))
        (refundBack iprop(histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) irrAuthDisable Q)) := by
  unfold etcdAuthDisableSpecV
  iintro H
  iexists Q, L₀, iprop(histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) irrAuthDisable Q)
  iapply (adminSpecV_DattL_any (C := EtcdPb.AuthDisableRespC) eps Γ γR hr P om ho conn md _ Q L₀)
  iexact H

theorem etcdUserDeleteSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (name : GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserDelete name) Q ⊢
      etcdUserDeleteSpecV Γ md (⟨name, []⟩ : EtcdPb.AuthUserDeleteReqC)
        (fun (_ : (pbAuthUserDeleteResponse (GF := GF)).M) => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedDL eps Γ γR P (irrUserDelete name) Q L₀))
        (refundBack iprop(histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserDelete name) Q)) := by
  unfold etcdUserDeleteSpecV
  dsimp only
  iintro H
  iexists Q, L₀, iprop(histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserDelete name) Q)
  iapply (adminSpecV_DattL_any (C := EtcdPb.AuthUserDeleteRespC) eps Γ γR hr P om ho conn md _ Q L₀)
  iexact H

theorem etcdUserRevokeRoleSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (name role : GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserRevokeRole name role) Q ⊢
      etcdUserRevokeRoleSpecV Γ md (⟨name, role, []⟩ : EtcdPb.AuthUserRevokeRoleReqC)
        (fun (_ : (pbAuthUserRevokeRoleResponse (GF := GF)).M) => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedDL eps Γ γR P (irrUserRevokeRole name role) Q L₀))
        (refundBack iprop(histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserRevokeRole name role) Q)) := by
  unfold etcdUserRevokeRoleSpecV
  dsimp only
  iintro H
  iexists Q, L₀, iprop(histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserRevokeRole name role) Q)
  iapply (adminSpecV_DattL_any (C := EtcdPb.AuthUserRevokeRoleRespC) eps Γ γR hr P om ho conn md _ Q L₀)
  iexact H

theorem etcdRoleRevokePermissionSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView)
    (γR : ServerRaftNames) (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (conn : Loc) (md : GrpcMd) (role key rangeEnd : GoString)
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrRoleRevokePermission role key rangeEnd) Q ⊢
      etcdRoleRevokePermissionSpecV Γ md (⟨role, key, rangeEnd, []⟩ : EtcdPb.AuthRoleRevokePermissionReqC)
        (fun (_ : (pbAuthRoleRevokePermissionResponse (GF := GF)).M) => iprop(|={⊤}=> ∀ mid : w64,
          servedBy eps Γ mid -∗ adminRepliedDL eps Γ γR P (irrRoleRevokePermission role key rangeEnd) Q L₀))
        (refundBack iprop(histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrRoleRevokePermission role key rangeEnd) Q)) := by
  unfold etcdRoleRevokePermissionSpecV
  dsimp only
  iintro H
  iexists Q, L₀, iprop(histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrRoleRevokePermission role key rangeEnd) Q)
  iapply (adminSpecV_DattL_any (C := EtcdPb.AuthRoleRevokePermissionRespC) eps Γ γR hr P om ho conn md _ Q L₀)
  iexact H

theorem etcdRoleDeleteSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (role : GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrRoleDelete role) Q ⊢
      etcdRoleDeleteSpecV Γ md (⟨role, []⟩ : EtcdPb.AuthRoleDeleteReqC)
        (fun (_ : (pbAuthRoleDeleteResponse (GF := GF)).M) => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedDL eps Γ γR P (irrRoleDelete role) Q L₀))
        (refundBack iprop(histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrRoleDelete role) Q)) := by
  unfold etcdRoleDeleteSpecV
  dsimp only
  iintro H
  iexists Q, L₀, iprop(histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrRoleDelete role) Q)
  iapply (adminSpecV_DattL_any (C := EtcdPb.AuthRoleDeleteRespC) eps Γ γR hr P om ho conn md _ Q L₀)
  iexact H

theorem etcdUserChangePasswordSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (name pw : GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        (∀ cm : apply.ChangePasswordModel, ⌜changePwProposed name pw [] cm⌝ →
          histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserChangePassword cm) Q) ⊢
      etcdUserChangePasswordSpecV Γ md (⟨name, pw, [], []⟩ : EtcdPb.AuthUserChangePasswordReqC)
        (fun (_ : (pbAuthUserChangePasswordResponse (GF := GF)).M) => iprop(|={⊤}=> ∀ mid : w64,
          servedBy eps Γ mid -∗ ∃ cm : apply.ChangePasswordModel,
          ⌜changePwProposed name pw [] cm⌝ ∗ adminRepliedDL eps Γ γR P (irrUserChangePassword cm) Q L₀))
        (refundBack iprop(∀ cm : apply.ChangePasswordModel, ⌜changePwProposed name pw [] cm⌝ → histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserChangePassword cm) Q)) := by
  unfold etcdUserChangePasswordSpecV changePwRepliedV
  dsimp only
  iintro ⟨#Ha, #HL₀, Hau⟩
  iexists Q, L₀, iprop(∀ cm : apply.ChangePasswordModel, ⌜changePwProposed name pw [] cm⌝ → histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserChangePassword cm) Q)
  isplitr
  · rw [← hr]; iunfold srvReqLogLb at HL₀; iexact HL₀
  isplitl [Hau]
  · iexact Hau
  isplitr
  · iintro !> Hau %cm %hcm
    iapply (histAuV_of_Datt1 γR Γ.kv hr P om ho Γ.cl conn md _ Q)
    iframe Ha
    iapply Hau; ipureintro; exact hcm
  isplit
  rotate_left
  · iapply adminErrBack_refund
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
  iapply (adminRepliedDL_of_V eps Γ γR hr P om ho mid _ _ Q L₀)
  iframe Hs Ht Hr

/-! ## An admin call's precondition at every member, from its update -/

/-- **`attemptPre_any` with an ordinary resource `R`** that each member's entry takes (the members' conjunction is a
`[∧list]`, so each conjunct may spend `R`). -/
theorem attemptPre_anyR [π : NetProtoGS] {Req Rep : ProtoMsg GF} (Γ : DistView) (conn : Loc) (P : Option GoString)
    (om : GrpcMd) (ms : List (GoString × w64)) (S : GrpcSpecMd Req Rep) (hS : postMonoMd S) (m : Req.M)
    (Φ Ψ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) (R : IProp GF) :
    R ∗ attemptTokOk conn (userTokP (GF := GF) Γ.cl P) ∗
      (□ ∀ md, attTokV conn Γ.cl P om md -∗ R -∗ S md m Ψ Ψe) ∗
      (□ ∀ mid r, servedBy (ms.map Prod.fst) Γ mid -∗ Ψ r -∗ Φ r) ∗
      ([∗list] x ∈ ms, etcdAddrAt (Gg := hG.goose_globalGS) x.1 Γ x.2) ⊢
      attemptPre conn om (anySpecMd ms (fun _ => S)) m Φ Ψe := by
  have key : ∀ (md : GrpcMd) (k : Nat) (x : GoString × w64), ms[k]? = some x →
      (R ∗ attemptTokOk conn (userTokP (GF := GF) Γ.cl P) ∗
        (□ ∀ md, attTokV conn Γ.cl P om md -∗ R -∗ S md m Ψ Ψe) ∗
        (□ ∀ mid r, servedBy (ms.map Prod.fst) Γ mid -∗ Ψ r -∗ Φ r) ∗
        ([∗list] x ∈ ms, etcdAddrAt (Gg := hG.goose_globalGS) x.1 Γ x.2) ∗ clientAttemptMd conn om md) ⊢
        S md m Φ Ψe := by
    intro md k x hk
    iintro ⟨HR, #Hat, #Hpre, #Hpost, #Hms, #Hmd⟩
    ihave #Ha := BigSepL.bigSepL_lookup (Φ := fun _ x => etcdAddrAt (Gg := hG.goose_globalGS) x.1 Γ x.2) hk $$ Hms
    ihave #Hs := servedBy_of_mem Γ ms x (List.mem_of_getElem? hk) $$ Ha
    iapply (hS md m Ψ Φ Ψe)
    isplitl [HR]
    · iapply Hpre $$ [] HR
      iunfold attTokV
      iframe Hat Hmd
    · imodintro
      iintro %r Hr
      iapply Hpost
      · iexact Hs
      iexact Hr
  unfold attemptPre anySpecMd
  iintro ⟨HR, #Hat, #Hpre, #Hpost, #Hms⟩ %md #Hmd
  iapply (BigAndL.bigAndL_intro (key md))
  iframe HR Hat Hpre Hpost Hms Hmd

/-- **An admin call's precondition from its update `R`, on any connection** (`adminPre`'s refund case): each attempt spends
`R` at the attempt's own token fact, and a refusal gives it back for the next (`refundBack`), whose token may be another.
Each attempt's reply `Ψ` told the member that served it gives the caller's `Φ`. -/
theorem adminPre_of_au [π : NetProtoGS] {Req Rep : ProtoMsg GF} (Γ : DistView) (conn : Loc) (P : Option GoString)
    (om : GrpcMd) (ms : List (GoString × w64)) (S : GrpcSpecMd Req Rep) (hS : postMonoMd S) (m : Req.M)
    (Φ Ψ : Rep.M → IProp GF) (R : IProp GF) :
    attemptTokOk conn (userTokP (GF := GF) Γ.cl P) ∗
      (□ ∀ md, attTokV conn Γ.cl P om md -∗ R -∗ S md m Ψ (refundBack R)) ∗
      (□ ∀ mid r, servedBy (ms.map Prod.fst) Γ mid -∗ Ψ r -∗ Φ r) ∗
      ([∗list] x ∈ ms, etcdAddrAt (Gg := hG.goose_globalGS) x.1 Γ x.2) ∗ R ⊢
      adminPre conn (ms.map Prod.fst) (fun Ψe => attemptPre conn om (anySpecMd ms (fun _ => S)) m Φ Ψe) := by
  unfold adminPre refundPre
  iintro ⟨#Hat, #Hpre, #Hpost, #Hms, HR⟩
  iright; iright
  iexists (refundBack R)
  isplitl [HR]
  · inext
    iapply (attemptPre_anyR Γ conn P om ms S hS m Φ Ψ (refundBack R) R)
    iframe HR Hat Hpre Hpost Hms
  iintro !> %d %hd Hb
  iunfold refundBack at Hb
  ihave HR := Hb $$ %hd
  imodintro
  inext
  iapply (attemptPre_anyR Γ conn P om ms S hS m Φ Ψ (refundBack R) R)
  iframe HR Hat Hpre Hpost Hms

end client

end authon
end etcd_dist
end EtcdGrove
end Perennial
