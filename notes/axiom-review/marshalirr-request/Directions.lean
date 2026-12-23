module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqFrozen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.IrrOwn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseGrant
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRevoke
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.IrrDecoded
public import Proof.go_etcd_io.etcd.server.v3.auth.RequestsIntro
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactReq
/-! **The new request premises of the EtcdServer methods imply the old ones** (#91, 2026-12-23): one theorem per
changed premise, new `⊢` old (under an update where the new form owns cells the old one had read-only). So each of
these specs asks more than before and accepts nothing more. Not part of the development; from the repository's root:
  lake env lean notes/axiom-review/marshalirr-request/Directions.lean -/
@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
namespace EtcdGrove
namespace irrDir
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver EtcdPb
section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem uf_of_pbMsg (T : Type) [PbGoType T] [PbLevelCells GF T] (l : Loc) (uf : List w8) :
    pbMsg (GF := GF) T l uf ⊢ apply.ufRoIs T l := by
  unfold pbMsg apply.ufRoIs pbUfRo
  iintro ⟨-, #H, -⟩
  iexists uf; iexact H

theorem authEnable_dir (r : Loc) : iprop(∃ c, authEnableReqRoC (GF := GF) r c) ⊢
    ⌜r ≠ null⌝ ∗ apply.ufRoIs etcdserverpb.AuthEnableRequest r := by
  unfold authEnableReqRoC
  iintro ⟨%c, %h, -, #HM, -⟩
  isplitr
  · ipureintro; exact h
  · iapply uf_of_pbMsg $$ HM

theorem authDisable_dir (r : Loc) : iprop(∃ c, authDisableReqRoC (GF := GF) r c) ⊢
    ⌜r ≠ null⌝ ∗ apply.ufRoIs etcdserverpb.AuthDisableRequest r := by
  unfold authDisableReqRoC
  iintro ⟨%c, %h, -, #HM, -⟩
  isplitr
  · ipureintro; exact h
  · iapply uf_of_pbMsg $$ HM

theorem authStatus_dir (r : Loc) : iprop(∃ c, authStatusReqRoC (GF := GF) r c) ⊢
    ⌜r ≠ null⌝ ∗ apply.ufRoIs etcdserverpb.AuthStatusRequest r := by
  unfold authStatusReqRoC
  iintro ⟨%c, %h, -, #HM, -⟩
  isplitr
  · ipureintro; exact h
  · iapply uf_of_pbMsg $$ HM

theorem authUserList_dir (r : Loc) : iprop(∃ c, authUserListReqRoC (GF := GF) r c) ⊢
    ⌜r ≠ null⌝ ∗ apply.ufRoIs etcdserverpb.AuthUserListRequest r := by
  unfold authUserListReqRoC
  iintro ⟨%c, %h, -, #HM, -⟩
  isplitr
  · ipureintro; exact h
  · iapply uf_of_pbMsg $$ HM

theorem authRoleList_dir (r : Loc) : iprop(∃ c, authRoleListReqRoC (GF := GF) r c) ⊢
    ⌜r ≠ null⌝ ∗ apply.ufRoIs etcdserverpb.AuthRoleListRequest r := by
  unfold authRoleListReqRoC
  iintro ⟨%c, %h, -, #HM, -⟩
  isplitr
  · ipureintro; exact h
  · iapply uf_of_pbMsg $$ HM

theorem authUserGet_dir (r : Loc) (name : GoString) : iprop(∃ c, authUserGetReqRoC (GF := GF) r c ∗ ⌜c.name = name⌝) ⊢
    apply.authUserGetIs r name ∗ apply.ufRoIs etcdserverpb.AuthUserGetRequest r := by
  iintro ⟨%c, #H, %h⟩
  obtain rfl := h
  isplitr
  · iapply apply.userGet_ro $$ H
  · iunfold authUserGetReqRoC at H
    icases H with ⟨-, -, #HM, -⟩
    iapply uf_of_pbMsg $$ HM

theorem authUserDelete_dir (r : Loc) (name : GoString) : iprop(∃ c, authUserDeleteReqRoC (GF := GF) r c ∗ ⌜c.name = name⌝) ⊢
    apply.authUserDeleteIs r name ∗ apply.ufRoIs etcdserverpb.AuthUserDeleteRequest r := by
  iintro ⟨%c, #H, %h⟩
  obtain rfl := h
  isplitr
  · iapply apply.userDelete_ro $$ H
  · iunfold authUserDeleteReqRoC at H
    icases H with ⟨-, -, #HM, -⟩
    iapply uf_of_pbMsg $$ HM

theorem authRoleAdd_dir (r : Loc) (name : GoString) : iprop(∃ c, authRoleAddReqRoC (GF := GF) r c ∗ ⌜c.name = name⌝) ⊢
    apply.authRoleAddIs r name ∗ apply.ufRoIs etcdserverpb.AuthRoleAddRequest r := by
  iintro ⟨%c, #H, %h⟩
  obtain rfl := h
  isplitr
  · iapply apply.roleAdd_ro $$ H
  · iunfold authRoleAddReqRoC at H
    icases H with ⟨-, -, #HM, -⟩
    iapply uf_of_pbMsg $$ HM

theorem authRoleGet_dir (r : Loc) (name : GoString) : iprop(∃ c, authRoleGetReqRoC (GF := GF) r c ∗ ⌜c.role = name⌝) ⊢
    apply.authRoleGetIs r name ∗ apply.ufRoIs etcdserverpb.AuthRoleGetRequest r := by
  iintro ⟨%c, #H, %h⟩
  obtain rfl := h
  isplitr
  · iapply apply.roleGet_ro $$ H
  · iunfold authRoleGetReqRoC at H
    icases H with ⟨-, -, #HM, -⟩
    iapply uf_of_pbMsg $$ HM

theorem authRoleDelete_dir (r : Loc) (role : GoString) : iprop(∃ c, authRoleDeleteReqRoC (GF := GF) r c ∗ ⌜c.role = role⌝) ⊢
    apply.authRoleDeleteIs r role ∗ apply.ufRoIs etcdserverpb.AuthRoleDeleteRequest r := by
  iintro ⟨%c, #H, %h⟩
  obtain rfl := h
  isplitr
  · iapply apply.roleDelete_ro $$ H
  · iunfold authRoleDeleteReqRoC at H
    icases H with ⟨-, -, #HM, -⟩
    iapply uf_of_pbMsg $$ HM

theorem authUserGrantRole_dir (r : Loc) (user role : GoString) : iprop(∃ c, authUserGrantRoleReqRoC (GF := GF) r c ∗ ⌜c.user = user ∧ c.role = role⌝) ⊢
    apply.authUserGrantRoleIs r (user, role) ∗ apply.ufRoIs etcdserverpb.AuthUserGrantRoleRequest r := by
  iintro ⟨%c, #H, %h⟩
  obtain ⟨rfl, rfl⟩ := h
  isplitr
  · iapply apply.grantRole_ro $$ H
  · iunfold authUserGrantRoleReqRoC at H
    icases H with ⟨-, -, #HM, -⟩
    iapply uf_of_pbMsg $$ HM

theorem authUserRevokeRole_dir (r : Loc) (name role : GoString) : iprop(∃ c, authUserRevokeRoleReqRoC (GF := GF) r c ∗ ⌜c.name = name ∧ c.role = role⌝) ⊢
    apply.authUserRevokeRoleIs r (name, role) ∗ apply.ufRoIs etcdserverpb.AuthUserRevokeRoleRequest r := by
  iintro ⟨%c, #H, %h⟩
  obtain ⟨rfl, rfl⟩ := h
  isplitr
  · iapply apply.revokeRole_ro $$ H
  · iunfold authUserRevokeRoleReqRoC at H
    icases H with ⟨-, -, #HM, -⟩
    iapply uf_of_pbMsg $$ HM

theorem authRoleRevokePermission_dir (r : Loc) (role key rangeEnd : GoString) : iprop(∃ c, authRoleRevokePermissionReqRoC (GF := GF) r c ∗ ⌜c.role = role ∧ c.key = key ∧ c.rangeEnd = rangeEnd⌝) ⊢
    apply.authRoleRevokePermissionIs r (role, key, rangeEnd) ∗ apply.ufRoIs etcdserverpb.AuthRoleRevokePermissionRequest r := by
  iintro ⟨%c, #H, %h⟩
  obtain ⟨rfl, rfl, rfl⟩ := h
  isplitr
  · iapply apply.revokePerm_ro $$ H
  · iunfold authRoleRevokePermissionReqRoC at H
    icases H with ⟨-, -, #HM, -⟩
    iapply uf_of_pbMsg $$ HM

theorem alarm_dir (r : Loc) (am : apply.AlarmModel) : iprop(∃ c, alarmReqRoC (GF := GF) r c ∗ ⌜c.action = am.action ∧ c.alarm = am.alarm ∧ c.memberID = am.memberID⌝) ⊢
    apply.alarmRequestIs r am ∗ apply.ufRoIs etcdserverpb.AlarmRequest r := by
  obtain ⟨a1, a2, a3⟩ := am
  iintro ⟨%c, #H, %h⟩
  simp only at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  isplitr
  · iapply apply.alarm_ro $$ H
  · iunfold alarmReqRoC at H
    icases H with ⟨-, -, #HM, -⟩
    iapply uf_of_pbMsg $$ HM

theorem grantPerm_dir (r : Loc) (name : GoString) (w : Option auth.PermW) :
    iprop(∃ c, authRoleGrantPermissionReqRoC (GF := GF) r c ∗
      ⌜c.name = name ∧ c.perm.map apply.permOfC = w ∧ ∀ p, c.perm = some p → apply.keyFits p.key⌝) ⊢
    apply.authRoleGrantPermissionIs r (name, w) ∗ apply.ufRoIs etcdserverpb.AuthRoleGrantPermissionRequest r := by
  iintro ⟨%c, #H, %h⟩
  obtain ⟨rfl, rfl, hk⟩ := h
  iunfold authRoleGrantPermissionReqRoC at H
  icases H with ⟨%hn, #HS, #HM, -⟩
  isplitr
  · iunfold authRoleGrantPermissionReqSubs at HS
    icases HS with ⟨%po, #Name, #Perm, #HO⟩
    iapply apply.authRoleGrantPermissionIs_intro
    rcases ho : c.perm with _ | o
    · simp only [Option.map_none, optGrPerm]
      ihave %hop := HO
      iapply auth.roleGrantPermissionReqIs_none_intro
      isplitr
      · ipureintro; exact hn
      iframe Name
      iexists po
      iframe Perm
      ipureintro; exact hop
    · simp only [Option.map_some, optGrPerm]
      iapply auth.roleGrantPermissionReqIs_some_intro
      isplitr
      · ipureintro; exact hn
      iframe Name
      iexists po
      iframe Perm
      have hk' := (apply.keyFits_iff _).1 (hk o ho)
      ihave #HP := auth.ownPermW_of_roC po o (by omega) $$ HO
      iExactEq HP; rfl
  · iapply uf_of_pbMsg $$ HM

theorem put_dir (r : Loc) (op : OpFull) :
    txn.putRequestIsU (GF := GF) r op ∗ pbUfValid etcdserverpb.PutRequest putReqSchema r ⊢ txn.putRequestIsU r op := by
  iintro ⟨H, -⟩; iexact H

theorem delete_dir (r : Loc) (op : OpFull) :
    txn.deleteRangeRequestIsU (GF := GF) r op ∗ pbHiddenOk etcdserverpb.DeleteRangeRequest delRangeReqSchema r ⊢
      txn.deleteRangeRequestIsU r op := by
  iintro ⟨H, -⟩; iexact H

theorem txn_dir (r : Loc) (t : TxnModel) : txnReqFrozen (GF := GF) r t ⊢ txn.txnRequestIsU r t := by
  unfold txnReqFrozen; iintro ⟨H, -⟩; iexact H

theorem leaseRevoke_dir (r : Loc) (id : w64) : leaseRevokeReqRO (GF := GF) r id ⊢
    ⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.LeaseRevokeRequest go!"ID" r ↦□ id ∗
      ∃ u : List w8, pbUfRo etcdserverpb.LeaseRevokeRequest r u := by
  unfold leaseRevokeReqRO leaseRevokeReqRoC leaseRevokeReqCells leaseRevokeReqFields
  iintro ⟨%c, ⟨%hn, #HI, #HM, -⟩, %h⟩
  subst h
  isplitr
  · ipureintro; exact hn
  isplitr
  · iexact HI
  ihave #HU := uf_of_pbMsg _ _ _ $$ HM
  unfold apply.ufRoIs
  iexact HU

theorem leaseGrant_dir (r : Loc) (ttl id : w64) : leaseGrantReqOwn (GF := GF) r ttl id ⊢ |==>
    (⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.LeaseGrantRequest go!"TTL" r ↦□ ttl ∗
      structFieldRef etcdserverpb.LeaseGrantRequest go!"ID" r ↦ id ∗
      ∃ u : List w8, pbUfRo etcdserverpb.LeaseGrantRequest r u) := by
  unfold leaseGrantReqOwn leaseGrantReqOwnC leaseGrantReqOwnAt leaseGrantReqOwnV pbUfRo
  iintro ⟨%c, ⟨%sc, %v, Hl, ⟨⟨%du, Hu⟩, %hv⟩, -⟩, %hc⟩
  obtain ⟨h1, h2, -⟩ := hv
  obtain ⟨h3, h4⟩ := hc
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %hn⟩
  iStructNamed Hl
  ipersist TTL
  ipersist unknownFields
  imod ownSlice_persist _ _ _ $$ Hu with #Hu
  rw [h1, h3, h2, h4]
  imodintro
  isplitr
  · ipureintro; exact hn
  iframe TTL ID
  iexists c.uf, v.unknownFields'
  iframe unknownFields Hu

theorem compact_dir (p : Loc) (r : Int) : compactReqIs (GF := GF) p r ⊢
    ∃ v : etcdserverpb.CompactionRequest, p ↦ v ∗ ⌜sint.Z v.Revision' = r ∧ v.Physical' = false⌝ ∗
      ∃ (du : DFrac) (u : List w8), v.unknownFields' ↦*{du} u := by
  unfold compactReqIs compactReqOwnC compactReqOwnAt compactReqOwnV
  iintro ⟨%c, ⟨%sc, %v, Hl, ⟨⟨%du, Hu⟩, %hv⟩, -⟩, %hc⟩
  iexists v
  iframe Hl
  isplitr
  · ipureintro; rw [hv.1, hv.2.1]; exact hc
  iexists du, c.uf
  iexact Hu

theorem changePassword_dir (r : Loc) (name pw hpw : GoString) :
    iprop(∃ c, authUserChangePasswordReqOwnC (GF := GF) r c ∗ ⌜c.name = name ∧ c.password = pw ∧ c.hashedPassword = hpw⌝) ⊢ |==>
    (⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthUserChangePasswordRequest go!"Name" r ↦□ name ∗
      apply.ufRoIs etcdserverpb.AuthUserChangePasswordRequest r ∗
      structFieldRef etcdserverpb.AuthUserChangePasswordRequest go!"Password" r ↦ pw ∗
      structFieldRef etcdserverpb.AuthUserChangePasswordRequest go!"HashedPassword" r ↦ hpw) := by
  unfold authUserChangePasswordReqOwnC authUserChangePasswordReqOwnAt authUserChangePasswordReqOwnV apply.ufRoIs pbUfRo
  iintro ⟨%c, ⟨%sc, %v, Hl, ⟨⟨%du, Hu⟩, %hv⟩, -⟩, %hc⟩
  obtain ⟨h1, h2, h3, -⟩ := hv
  obtain ⟨h4, h5, h6⟩ := hc
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %hn⟩
  iStructNamed Hl
  ipersist Name
  ipersist unknownFields
  imod ownSlice_persist _ _ _ $$ Hu with #Hu
  rw [h1, h4, h2, h5, h3, h6]
  imodintro
  isplitr
  · ipureintro; exact hn
  iframe Name Password HashedPassword
  iexists c.uf, v.unknownFields'
  iframe unknownFields Hu

theorem userAdd_dir (r : Loc) (name pw hpw : GoString) (b : Bool) :
    iprop(∃ c, authUserAddReqOwnC (GF := GF) r c ∗ ⌜c.name = name ∧ c.password = pw ∧ c.hashedPassword = hpw ∧
      (c.options.map UserAddOptsC.noPassword).getD false = b⌝) ⊢ |==> ∃ o : Loc,
    ⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthUserAddRequest go!"Name" r ↦□ name ∗
      apply.ufRoIs etcdserverpb.AuthUserAddRequest r ∗
      structFieldRef etcdserverpb.AuthUserAddRequest go!"Password" r ↦ pw ∗
      structFieldRef etcdserverpb.AuthUserAddRequest go!"HashedPassword" r ↦ hpw ∗
      structFieldRef etcdserverpb.AuthUserAddRequest go!"Options" r ↦□ o ∗ auth.userOptsAt o b := by
  unfold authUserAddReqOwnC authUserAddReqOwnP apply.ufRoIs pbUfRo
  iintro ⟨%c, ⟨%sc, %po, %v, Hl, %hv, #Ho, ⟨%du, Hu⟩⟩, %hc⟩
  obtain ⟨h1, h2, h3, h7, -, -⟩ := hv
  obtain ⟨h4, h5, h6, hb⟩ := hc
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %hn⟩
  iStructNamed Hl
  ipersist Name
  ipersist Options
  ipersist unknownFields
  imod ownSlice_persist _ _ _ $$ Hu with #Hu
  rw [h1, h4, h2, h5, h3, h7, h6]
  imodintro
  iexists po
  isplitr
  · ipureintro; exact hn
  iframe Name Password HashedPassword Options
  isplitr
  · iexists c.uf, v.unknownFields'
    iframe unknownFields Hu
  cases hco : c.options with
  | none =>
    rw [hco] at hb
    simp only [optUao]
    ihave %ho := Ho
    iunfold auth.userOptsAt
    iexists none
    isplitr
    · ipureintro; exact auth.userOptsUfOk_none
    iunfold auth.userOptsIs
    ileft
    ipureintro; exact ⟨ho, hb.symm, rfl⟩
  | some oc =>
    rw [hco] at hb
    simp only [optUao]
    rw [← show oc.noPassword = b from hb]
    iapply auth.userOptsAt_of_roC $$ Ho

end
end irrDir
end EtcdGrove
end Perennial
#print axioms Perennial.EtcdGrove.irrDir.authEnable_dir
#print axioms Perennial.EtcdGrove.irrDir.authDisable_dir
#print axioms Perennial.EtcdGrove.irrDir.authStatus_dir
#print axioms Perennial.EtcdGrove.irrDir.authUserList_dir
#print axioms Perennial.EtcdGrove.irrDir.authRoleList_dir
#print axioms Perennial.EtcdGrove.irrDir.authUserGet_dir
#print axioms Perennial.EtcdGrove.irrDir.authUserDelete_dir
#print axioms Perennial.EtcdGrove.irrDir.authRoleAdd_dir
#print axioms Perennial.EtcdGrove.irrDir.authRoleGet_dir
#print axioms Perennial.EtcdGrove.irrDir.authRoleDelete_dir
#print axioms Perennial.EtcdGrove.irrDir.authUserGrantRole_dir
#print axioms Perennial.EtcdGrove.irrDir.authUserRevokeRole_dir
#print axioms Perennial.EtcdGrove.irrDir.authRoleRevokePermission_dir
#print axioms Perennial.EtcdGrove.irrDir.alarm_dir
#print axioms Perennial.EtcdGrove.irrDir.grantPerm_dir
#print axioms Perennial.EtcdGrove.irrDir.put_dir
#print axioms Perennial.EtcdGrove.irrDir.delete_dir
#print axioms Perennial.EtcdGrove.irrDir.txn_dir
#print axioms Perennial.EtcdGrove.irrDir.leaseRevoke_dir
#print axioms Perennial.EtcdGrove.irrDir.leaseGrant_dir
#print axioms Perennial.EtcdGrove.irrDir.compact_dir
#print axioms Perennial.EtcdGrove.irrDir.changePassword_dir
#print axioms Perennial.EtcdGrove.irrDir.userAdd_dir
