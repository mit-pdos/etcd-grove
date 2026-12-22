/- Lean-first (no Rocq counterpart).

**The auth-on dist admin clients' shared facts for the `.specO` forms** (#101 item 6, option 2, stage (D), 2026-12-21):
what the proofs of the eleven `etcd_dist.authd.Auth_<M>_dist.wp_proofO` over the client's `authClient.<M>.spec` take
(the persistent forms `Auth_<M>_dist.spec` are derived from the `.specO` forms).

* The history update fired at most once (`histAu1`, an ordinary resource) is told the attempt's token fact
  (`histAuV_of_Datt1`); a persistent one is one (`histAu1_of_histAu`), so one set of `_DattL` lemmas serves both arms.
* The success reply gives `adminRepliedDL` (the caller's `L₀` below the reply's prefix: `adminRepliedDL_of_V`).
* `adminPre_of_au`: the call's precondition (`adminPre`) from the update, persistent, or ordinary on a one-attempt
  connection (`etcdConnOnce`), which `authClientAt_connO` gets from `onceClient cl` (`isNewClient_once`).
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

/-! ## The client's connection, one-attempt when the client is -/

/-- **An auth-on admin client's stub, its connection one-attempt with `onceClient cl`** (`authClientAt_conn`'s, the
update's once arm moved from the client to its `*authClient`'s connection: `isNewClient_once`). -/
theorem authClientAt_connO [π : NetProtoGS] (cl ap : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) (A B : IProp GF) :
    authClientAt cl ap eps V Γ cfg ∗ (A ∨ (B ∗ onceClient cl)) ⊢
      ∃ conn : Loc, authObjAtC ap conn eps ∗ attemptTokOk conn (userTokP Γ.cl (principalOf cfg)) ∗
        membersAt (Gg := hG.goose_globalGS) eps Γ ∗ (A ∨ (B ∗ etcdConnOnce conn eps)) := by
  iintro ⟨#Hac, H⟩
  ihave ⟨%conn, #Hobj, #Hat, #Hms⟩ := authClientAt_conn cl ap eps V Γ cfg $$ Hac
  iexists conn
  iframe Hobj Hat Hms
  icases H with (HA | ⟨HB, #Ho⟩)
  · ileft; iexact HA
  iright
  iframe HB
  iunfold authClientAt at Hac
  icases Hac with ⟨#Hnc, -, -, -, #Haf, -⟩
  iapply (isNewClient_once cl ap conn eps V)
  iframe Hnc Ho Haf Hobj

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

/-- **The admin entries' client step at an attempt, above `L₀`** (for an update fired at most
once, its reply `adminRepliedDL`). -/
theorem adminSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq Q ⊢
      monoListLbOwn Γ.kv.rlog L₀ ∗ histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) rq Q ∗
        (adminRepliedV Γ.kv.rlog Γ.cl Γ.kv (auth.mdTokenOf md) rq Q L₀ -∗
          |={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗ adminRepliedDL eps Γ γR P rq Q L₀) := by
  iintro ⟨#Ha, #HL₀, Hau⟩
  isplitr
  · rw [← hr]; iunfold srvReqLogLb at HL₀; iexact HL₀
  isplitl [Hau]
  · iapply (histAuV_of_Datt1 γR Γ.kv hr P om ho Γ.cl conn md rq Q)
    iframe Ha Hau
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
      monoListLbOwn Γ.kv.rlog L₀ ∗ histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) rq Q ∗
        (∀ _c : C, adminRepliedV Γ.kv.rlog Γ.cl Γ.kv (auth.mdTokenOf md) rq Q L₀ -∗
          |={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗ adminRepliedDL eps Γ γR P rq Q L₀) := by
  iintro H
  ihave ⟨H0, H1, H2⟩ := adminSpecV_DattL eps Γ γR hr P om ho conn md rq Q L₀ $$ H
  iframe H0 H1
  iintro %_ Hr
  iapply H2
  iexact Hr

/-! ## The eleven entries at an attempt, above `L₀` -/

theorem etcdUserAddSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (m : UserAddW) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (Ψe : GoString → IProp GF) (hl : m.name.length ≤ backend.maxKeySize) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        (∀ um : apply.UserAddModel, ⌜um.name = m.name ∧ um.noPassword = false⌝ →
          histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserAdd um) Q) ⊢
      etcdUserAddSpecV Γ md m
        (fun _ => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗ ∃ um : apply.UserAddModel,
          ⌜um.name = m.name ∧ um.noPassword = false ∧ um.pwSure⌝ ∗
          adminRepliedDL eps Γ γR P (irrUserAdd um) Q L₀)) Ψe := by
  unfold etcdUserAddSpecV
  iintro ⟨#HΨe, #Ha, #HL₀, Hau⟩
  iexists Q, L₀
  isplitr
  · ipureintro; exact hl
  isplitr
  · rw [← hr]; iunfold srvReqLogLb at HL₀; iexact HL₀
  isplitl [Hau]
  · iintro %um %hum
    iapply (histAuV_of_Datt1 γR Γ.kv hr P om ho Γ.cl conn md _ Q)
    iframe Ha
    iapply Hau; ipureintro; exact ⟨hum.1, hum.2.1⟩
  iapply adminErrBack_of_all
  isplitr
  · iintro #Hr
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
  iexact HΨe

theorem etcdUserGrantRoleSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (ur : GoString × GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (Ψe : GoString → IProp GF) (hl : ur.1.length ≤ backend.maxKeySize) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserGrantRole ur.1 ur.2) Q ⊢
      etcdUserGrantRoleSpecV Γ md ur
        (fun _ => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedDL eps Γ γR P (irrUserGrantRole ur.1 ur.2) Q L₀)) Ψe := by
  unfold etcdUserGrantRoleSpecV
  iintro ⟨#HΨe, H⟩
  iexists Q, L₀
  isplitr
  · ipureintro; exact hl
  ihave ⟨HL, Hau, Hk⟩ := adminSpecV_DattL eps Γ γR hr P om ho conn md _ Q L₀ $$ H
  iframe HL Hau
  iapply adminErrBack_of_all
  iframe Hk HΨe

theorem etcdRoleAddSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (name : GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (Ψe : GoString → IProp GF) (hl : name.length ≤ backend.maxKeySize) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrRoleAdd name) Q ⊢
      etcdRoleAddSpecV Γ md name
        (fun _ => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedDL eps Γ γR P (irrRoleAdd name) Q L₀)) Ψe := by
  unfold etcdRoleAddSpecV
  iintro ⟨#HΨe, H⟩
  iexists Q, L₀
  isplitr
  · ipureintro; exact hl
  ihave ⟨HL, Hau, Hk⟩ := adminSpecV_DattL eps Γ γR hr P om ho conn md _ Q L₀ $$ H
  iframe HL Hau
  iapply adminErrBack_of_all
  iframe Hk HΨe

theorem etcdRoleGrantPermissionSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView)
    (γR : ServerRaftNames) (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (conn : Loc) (md : GrpcMd) (nw : GoString × auth.PermW)
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Ψe : GoString → IProp GF)
    (hl : nw.1.length ≤ backend.maxKeySize) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝))
          (irrRoleGrantPermission nw.1 (some nw.2)) Q ⊢
      etcdRoleGrantPermissionSpecV Γ md nw
        (fun _ => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedDL eps Γ γR P (irrRoleGrantPermission nw.1 (some nw.2)) Q L₀)) Ψe := by
  unfold etcdRoleGrantPermissionSpecV
  iintro ⟨#HΨe, H⟩
  iexists Q, L₀
  isplitr
  · ipureintro; exact hl
  ihave ⟨HL, Hau, Hk⟩ := adminSpecV_DattL eps Γ γR hr P om ho conn md _ Q L₀ $$ H
  iframe HL Hau
  iapply adminErrBack_of_all
  iframe Hk HΨe

theorem etcdAuthEnableSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) irrAuthEnable Q ⊢
      etcdAuthEnableSpecV Γ md ()
        (fun _ => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedDL eps Γ γR P irrAuthEnable Q L₀)) Ψe := by
  unfold etcdAuthEnableSpecV
  iintro ⟨#HΨe, H⟩
  iexists Q, L₀
  ihave ⟨HL, Hau, Hk⟩ := adminSpecV_DattL eps Γ γR hr P om ho conn md _ Q L₀ $$ H
  iframe HL Hau
  iapply adminErrBack_of_all
  iframe Hk HΨe

theorem etcdAuthDisableSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) irrAuthDisable Q ⊢
      etcdAuthDisableSpecV Γ md (⟨[]⟩ : EtcdPb.AuthDisableReqC)
        (fun (_ : (pbAuthDisableResponse (GF := GF)).M) => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedDL eps Γ γR P irrAuthDisable Q L₀)) Ψe := by
  unfold etcdAuthDisableSpecV
  iintro ⟨#HΨe, H⟩
  iexists Q, L₀
  ihave ⟨HL, Hau, Hk⟩ := adminSpecV_DattL_any (C := EtcdPb.AuthDisableRespC) eps Γ γR hr P om ho conn md _ Q L₀ $$ H
  iframe HL Hau
  iapply adminErrBack_of_all
  iframe Hk HΨe

theorem etcdUserDeleteSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (name : GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserDelete name) Q ⊢
      etcdUserDeleteSpecV Γ md (⟨name, []⟩ : EtcdPb.AuthUserDeleteReqC)
        (fun (_ : (pbAuthUserDeleteResponse (GF := GF)).M) => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedDL eps Γ γR P (irrUserDelete name) Q L₀)) Ψe := by
  unfold etcdUserDeleteSpecV
  dsimp only
  iintro ⟨#HΨe, H⟩
  iexists Q, L₀
  ihave ⟨HL, Hau, Hk⟩ := adminSpecV_DattL_any (C := EtcdPb.AuthUserDeleteRespC) eps Γ γR hr P om ho conn md _ Q L₀ $$ H
  iframe HL Hau
  iapply adminErrBack_of_all
  iframe Hk HΨe

theorem etcdUserRevokeRoleSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (name role : GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserRevokeRole name role) Q ⊢
      etcdUserRevokeRoleSpecV Γ md (⟨name, role, []⟩ : EtcdPb.AuthUserRevokeRoleReqC)
        (fun (_ : (pbAuthUserRevokeRoleResponse (GF := GF)).M) => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedDL eps Γ γR P (irrUserRevokeRole name role) Q L₀)) Ψe := by
  unfold etcdUserRevokeRoleSpecV
  dsimp only
  iintro ⟨#HΨe, H⟩
  iexists Q, L₀
  ihave ⟨HL, Hau, Hk⟩ := adminSpecV_DattL_any (C := EtcdPb.AuthUserRevokeRoleRespC) eps Γ γR hr P om ho conn md _ Q L₀ $$ H
  iframe HL Hau
  iapply adminErrBack_of_all
  iframe Hk HΨe

theorem etcdRoleRevokePermissionSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView)
    (γR : ServerRaftNames) (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (conn : Loc) (md : GrpcMd) (role key rangeEnd : GoString)
    (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrRoleRevokePermission role key rangeEnd) Q ⊢
      etcdRoleRevokePermissionSpecV Γ md (⟨role, key, rangeEnd, []⟩ : EtcdPb.AuthRoleRevokePermissionReqC)
        (fun (_ : (pbAuthRoleRevokePermissionResponse (GF := GF)).M) => iprop(|={⊤}=> ∀ mid : w64,
          servedBy eps Γ mid -∗ adminRepliedDL eps Γ γR P (irrRoleRevokePermission role key rangeEnd) Q L₀)) Ψe := by
  unfold etcdRoleRevokePermissionSpecV
  dsimp only
  iintro ⟨#HΨe, H⟩
  iexists Q, L₀
  ihave ⟨HL, Hau, Hk⟩ := adminSpecV_DattL_any (C := EtcdPb.AuthRoleRevokePermissionRespC) eps Γ γR hr P om ho conn md _ Q L₀ $$ H
  iframe HL Hau
  iapply adminErrBack_of_all
  iframe Hk HΨe

theorem etcdRoleDeleteSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (role : GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrRoleDelete role) Q ⊢
      etcdRoleDeleteSpecV Γ md (⟨role, []⟩ : EtcdPb.AuthRoleDeleteReqC)
        (fun (_ : (pbAuthRoleDeleteResponse (GF := GF)).M) => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          adminRepliedDL eps Γ γR P (irrRoleDelete role) Q L₀)) Ψe := by
  unfold etcdRoleDeleteSpecV
  dsimp only
  iintro ⟨#HΨe, H⟩
  iexists Q, L₀
  ihave ⟨HL, Hau, Hk⟩ := adminSpecV_DattL_any (C := EtcdPb.AuthRoleDeleteRespC) eps Γ γR hr P om ho conn md _ Q L₀ $$ H
  iframe HL Hau
  iapply adminErrBack_of_all
  iframe Hk HΨe

theorem etcdUserChangePasswordSpecV_DattL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (name pw : GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        (∀ cm : apply.ChangePasswordModel, ⌜changePwProposed name pw [] cm⌝ →
          histAu1 γR Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrUserChangePassword cm) Q) ⊢
      etcdUserChangePasswordSpecV Γ md (⟨name, pw, [], []⟩ : EtcdPb.AuthUserChangePasswordReqC)
        (fun (_ : (pbAuthUserChangePasswordResponse (GF := GF)).M) => iprop(|={⊤}=> ∀ mid : w64,
          servedBy eps Γ mid -∗ ∃ cm : apply.ChangePasswordModel,
          ⌜changePwProposed name pw [] cm⌝ ∗ adminRepliedDL eps Γ γR P (irrUserChangePassword cm) Q L₀)) Ψe := by
  unfold etcdUserChangePasswordSpecV changePwRepliedV
  dsimp only
  iintro ⟨#HΨe, #Ha, #HL₀, Hau⟩
  iexists Q, L₀
  isplitr
  · rw [← hr]; iunfold srvReqLogLb at HL₀; iexact HL₀
  isplitl [Hau]
  · iintro %cm %hcm
    iapply (histAuV_of_Datt1 γR Γ.kv hr P om ho Γ.cl conn md _ Q)
    iframe Ha
    iapply Hau; ipureintro; exact hcm
  iapply adminErrBack_of_all
  isplitr
  · iintro %_ Hr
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
  iexact HΨe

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

/-- **An admin call's precondition from its update** (`adminPre`): a persistent update `Rp` (which gives the ordinary
`R`) gives it at every attempt; an ordinary `R` gives it on a one-attempt connection (`etcdConnOnce`). Each attempt's
entry from the attempt's token fact and `R`, its reply `Ψ` told the member that served it giving the caller's `Φ`. -/
theorem adminPre_of_au [π : NetProtoGS] {Req Rep : ProtoMsg GF} (Γ : DistView) (conn : Loc) (P : Option GoString)
    (om : GrpcMd) (ms : List (GoString × w64)) (S : GrpcSpecMd Req Rep) (hS : postMonoMd S) (m : Req.M)
    (Φ Ψ : Rep.M → IProp GF) (R Rp : IProp GF) [Persistent Rp] (hR : Rp ⊢ R) :
    attemptTokOk conn (userTokP (GF := GF) Γ.cl P) ∗
      (□ ∀ md, attTokV conn Γ.cl P om md -∗ R -∗ S md m Ψ (fun _ => iprop(True))) ∗
      (□ ∀ mid r, servedBy (ms.map Prod.fst) Γ mid -∗ Ψ r -∗ Φ r) ∗
      ([∗list] x ∈ ms, etcdAddrAt (Gg := hG.goose_globalGS) x.1 Γ x.2) ∗
      (Rp ∨ (R ∗ etcdConnOnce conn (ms.map Prod.fst))) ⊢
      adminPre conn (ms.map Prod.fst) (attemptPre conn om (anySpecMd ms (fun _ => S)) m Φ) := by
  unfold adminPre
  iintro ⟨#Hat, #Hpre, #Hpost, #Hms, Hor⟩
  icases Hor with (#Hp | ⟨HR, #Hc⟩)
  · ileft
    imodintro
    inext
    iapply (attemptPre_anyR Γ conn P om ms S hS m Φ Ψ (fun _ => iprop(True)) R)
    isplitl []
    · iapply hR; iexact Hp
    iframe Hat Hpre Hpost Hms
  · iright
    iframe Hc
    inext
    iapply (attemptPre_anyR Γ conn P om ms S hS m Φ Ψ (fun _ => iprop(True)) R)
    iframe HR Hat Hpre Hpost Hms

end client

end authon
end etcd_dist
end EtcdGrove
end Perennial
