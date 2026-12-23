module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqFrozen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.IrrOwn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseGrant
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRevoke
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.IrrDecoded
public import Proof.go_etcd_io.etcd.server.v3.auth.RequestsIntro
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactReq
public import Proof.go_etcd_io.etcd.client.v3.ReqRecv
/-! **What the frozen request (`irrRoC`, the new premise of `proto.MarshalIRR`) lacks of the old one** (#91, 2026-12-23):
given the old predicates of the request's `Range`, `DeleteRange` and `Txn` alone, it gives the whole old premise
(`apply.internalRaftRequestFullIs`). So all the old one had more is in those three: that a range end is nil or not
empty (each `RangeRequest`, `DeleteRangeRequest` and `Compare`), which the codec's message does not say. Not part of the development; from the repository's root:
  lake env lean notes/axiom-review/marshalirr-request/MixedDirection.lean -/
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

open apply

theorem uf2 (T : Type) [PbGoType T] [PbLevelCells GF T] (l : Loc) (uf : List w8) :
    pbMsg (GF := GF) T l uf ⊢ pbUfRo T l uf := by
  unfold pbMsg pbUfRo
  iintro ⟨-, #H, -⟩
  iexact H

section opt
variable {W : SubW} (S : SubO (GF := GF) W) (p : Loc) (o : Option W.C) (U : Loc → W.C → IProp GF) (E : CoPset)

theorem roO_uf (hU : ∀ x, S.roC p x ⊢ U p x) : optRo S p o ⊢ |={E}=> optUfRo U p o := by
  iintro H; imodintro
  cases o with
  | none => simp only [optRo, optUfRo]; iexact H
  | some x => simp only [optRo, optUfRo]; iapply (hU x); iexact H
end opt

theorem roO_req {W : SubW} (S : SubO (GF := GF) W) (p : Loc) (o : Option W.C) {α : Type} (f : W.C → α)
    (P : Loc → α → IProp GF) (U : Loc → W.C → IProp GF) (E : CoPset)
    (h : ∀ x, o = some x → S.roC p x ⊢ P p (f x) ∗ U p x) :
    optRo S p o ⊢ |={E}=> optReqIs p (o.map f) P ∗ optUfRo U p o := by
  iintro H; imodintro
  cases o with
  | none =>
    simp only [optRo, optUfRo, Option.map_none]
    ihave %hp := H
    isplitl
    · iapply optReqIs_none_intro
      ipureintro; exact hp
    · ipureintro; exact hp
  | some x =>
    simp only [optRo, optUfRo, Option.map_some]
    ihave ⟨H, HU⟩ := (h x rfl) $$ H
    isplitl [H]
    · iapply optReqIs_some_intro
      iexact H
    · iexact HU

theorem roO_reqRo {W : SubW} (S : SubO (GF := GF) W) (p : Loc) (o : Option W.C) {α : Type} (f : W.C → α)
    (P : Loc → α → IProp GF) (U : Loc → W.C → IProp GF) (E : CoPset)
    (h : ∀ x, S.roC p x ⊢ P p (f x)) (hU : ∀ x, S.roC p x ⊢ U p x) :
    optRo S p o ⊢ |={E}=> optReqIs p (o.map f) P ∗ optUfRo U p o :=
  roO_req S p o f P U E (fun x _ => by
    have := S.roC_persistent p x
    iintro #H
    isplitr
    · iapply (h x); iexact H
    · iapply (hU x); iexact H)

theorem roO_presentUf (T : Type) {W : SubW} (S : SubO (GF := GF) W) (p : Loc) (o : Option W.C)
    (U : Loc → W.C → IProp GF) (E : CoPset) (hn : ∀ x, S.roC p x ⊢ ⌜p ≠ null⌝)
    (hU : ∀ x, S.roC p x ⊢ U p x) (hV : ∀ x, S.roC p x ⊢ ufRoIs T p) :
    optRo S p o ⊢ |={E}=> presentUfIs T p o.isSome ∗ optUfRo U p o := by
  cases o with
  | none =>
    simp only [optRo, optUfRo, Option.isSome, presentUfIs]
    iintro %hp; imodintro
    isplitl
    · ipureintro; exact hp
    · ipureintro; exact hp
  | some x =>
    have := S.roC_persistent p x
    simp only [optRo, optUfRo, Option.isSome, presentUfIs]
    iintro #H; imodintro
    isplitr
    · isplitr
      · iapply (hn x); iexact H
      · iapply (hV x); iexact H
    · iapply (hU x); iexact H

theorem roO_dvt {W : SubW} (S : SubO (GF := GF) W) (p : Loc) (o : Option W.C)
    (U : Loc → W.C → IProp GF) (E : CoPset) (hn : ∀ x, S.roC p x ⊢ ⌜p ≠ null⌝) (hU : ∀ x, S.roC p x ⊢ U p x)
    (hV : ∀ x, S.roC p x ⊢
      ∃ v : GoString, structFieldRef etcdserverpb.DowngradeVersionTestRequest go!"Ver" p ↦□ v) :
    optRo S p o ⊢ |={E}=> downgradeVersionTestIs p o.isSome ∗ optUfRo U p o := by
  cases o with
  | none =>
    simp only [optRo, optUfRo, Option.isSome, downgradeVersionTestIs]
    iintro %hp; imodintro
    isplitl
    · ipureintro; exact hp
    · ipureintro; exact hp
  | some x =>
    have := S.roC_persistent p x
    simp only [optRo, optUfRo, Option.isSome, downgradeVersionTestIs]
    iintro #H; imodintro
    isplitr
    · isplitr
      · iapply (hn x); iexact H
      · iapply (hV x); iexact H
    · iapply (hU x); iexact H

theorem put_ro (p : Loc) (x : PutReqC) (hk : keyFits x.key) :
    putReqRoC (GF := GF) p x ⊢ txn.putRequestIs p (putOfC x) ∗ pbUfRo etcdserverpb.PutRequest p x.uf := by
  have hk' := (keyFits_iff _).1 hk
  iintro #H
  isplitr
  · ihave #H1 := txn.putRequestIs_of_roC p x (by omega) $$ H
    iExactEq H1; rfl
  · unfold putReqRoC
    icases H with ⟨-, -, #H, -⟩
    iapply uf2 $$ H

theorem userAdd_ro (p : Loc) (x : AuthUserAddReqC) :
    authUserAddReqRoC (GF := GF) p x ⊢ authUserAddIs p
      { name := x.name, password := x.password, hashed := x.hashedPassword, noPassword := (x.options.map UserAddOptsC.noPassword).getD false } ∗
      authUserAddReqUfRo p x := by
  unfold authUserAddReqRoC authUserAddReqSubs authUserAddIs authUserAddReqUfRo
  iintro ⟨%hn, ⟨%po, #A, #B, #C, #D, #HO⟩, #HM, -⟩
  ihave #HU := uf2 _ _ _ $$ HM
  isplitr
  · isplitr
    · ipureintro; exact hn
    iframe A B D
    iexists po
    iframe C
    cases ho : x.options with
    | none =>
      simp only [optUao]
      ihave %hp := HO
      iunfold auth.userOptsAt
      iexists none
      isplitr
      · ipureintro; exact auth.userOptsUfOk_none
      iunfold auth.userOptsIs
      ileft
      ipureintro; exact ⟨hp, rfl, rfl⟩
    | some oc =>
      simp only [optUao]
      ihave #H := auth.userOptsAt_of_roC po oc $$ HO
      iExactEq H; rfl
  · iframe HU
    iexists po
    iframe C
    cases ho : x.options with
    | none => simp only [optUao, optUfRo]; iexact HO
    | some oc =>
      simp only [optUao, optUfRo]
      unfold userAddOptsRoC
      icases HO with ⟨-, -, #H, -⟩
      iapply uf2 $$ H

theorem grantPerm_ro (p : Loc) (x : AuthRoleGrantPermissionReqC) (hk : ∀ q, x.perm = some q → keyFits q.key) :
    authRoleGrantPermissionReqRoC (GF := GF) p x ⊢
      authRoleGrantPermissionIs p (x.name, x.perm.map permOfC) ∗ grantPermReqUfRo p x := by
  unfold authRoleGrantPermissionReqRoC authRoleGrantPermissionReqSubs grantPermReqUfRo
  iintro ⟨%hn, ⟨%po, #Name, #Perm, #HO⟩, #HM, -⟩
  ihave #HU := uf2 _ _ _ $$ HM
  isplitr
  · iapply authRoleGrantPermissionIs_intro
    rcases ho : x.perm with _ | o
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
      have hk' := (keyFits_iff _).1 (hk o ho)
      ihave #HP := auth.ownPermW_of_roC po o (by omega) $$ HO
      iExactEq HP; rfl
  · iframe HU
    iexists po
    iframe Perm
    rcases ho : x.perm with _ | o
    · simp only [optGrPerm, optUfRo]; iexact HO
    · simp only [optGrPerm, optUfRo]
      unfold permRoC
      icases HO with ⟨-, -, #H, -⟩
      iapply uf2 $$ H

theorem memberAttr_ro (p : Loc) (x : ClusterMemberAttrSetReqC) (ha : x.memberAttributes.isSome) :
    clusterMemberAttrSetReqRoC (GF := GF) p x ⊢ memberAttrSetIs p
        { memberID := x.memberID, name := (x.memberAttributes.map AttrsC.name).getD [], clientURLs := (x.memberAttributes.map AttrsC.clientUrls).getD [] } ∗
      memberAttrSetReqUfRo p x := by
  iintro #H
  ihave #HUf := clusterMemberAttrSetReqRoC_ufRo p x $$ H
  iframe HUf
  icases clusterMemberAttrSetReqRoC_elim p x $$ H with ⟨%h, %po, #A, #B, #HO⟩
  rcases hm : x.memberAttributes with _ | m
  · rw [hm] at ha; simp at ha
  rw [optAttributes_some]
  icases attrsRoC_elim po m $$ HO with ⟨%hpo, %s1, ⟨#C, #D⟩, #F⟩
  iapply memberAttrSetIs_intro
  simp only [Option.map_some, Option.getD_some]
  isplitr
  · ipureintro; exact h
  iexists po, s1
  iframe A B C D F
  ipureintro; exact hpo

set_option maxHeartbeats 4000000 in
theorem irrRoC_dir (l : Loc) (c : IrrC) (hr : irrRepr c) (E : CoPset) :
    irrRoC (GF := GF) l c ∗
      irrField l go!"Range" (fun q => optReqIs q (c.range.map rangeOfC) txn.rangeRequestIs) ∗
      irrField l go!"DeleteRange" (fun q => optReqIs q (c.deleteRange.map delOfC) txn.deleteRangeRequestIs) ∗
      irrField l go!"Txn" (fun q => optReqIs q (c.txn.map txnOfC) txn.txnRequestIsW) ⊢ |={E}=>
    internalRaftRequestFullIs l (irrOfC c) := by
  unfold irrRoC irrSubs
  iintro ⟨⟨%Hl0, ⟨#ID, ⟨%fRange, #Range, DRange⟩, ⟨%fPut, #Put, DPut⟩, ⟨%fDeleteRange, #DeleteRange, DDeleteRange⟩, ⟨%fTxn, #Txn, DTxn⟩, ⟨%fCompaction, #Compaction, DCompaction⟩, ⟨%fLeaseGrant, #LeaseGrant, DLeaseGrant⟩, ⟨%fLeaseRevoke, #LeaseRevoke, DLeaseRevoke⟩, ⟨%fAlarm, #Alarm, DAlarm⟩, ⟨%fLeaseCheckpoint, #LeaseCheckpoint, DLeaseCheckpoint⟩, ⟨%fHeader, #Header, DHeader⟩, ⟨%fAuthEnable, #AuthEnable, DAuthEnable⟩, ⟨%fAuthDisable, #AuthDisable, DAuthDisable⟩, ⟨%fAuthenticate, #Authenticate, DAuthenticate⟩, ⟨%fAuthStatus, #AuthStatus, DAuthStatus⟩, ⟨%fAuthUserAdd, #AuthUserAdd, DAuthUserAdd⟩, ⟨%fAuthUserDelete, #AuthUserDelete, DAuthUserDelete⟩, ⟨%fAuthUserGet, #AuthUserGet, DAuthUserGet⟩, ⟨%fAuthUserChangePassword, #AuthUserChangePassword, DAuthUserChangePassword⟩, ⟨%fAuthUserGrantRole, #AuthUserGrantRole, DAuthUserGrantRole⟩, ⟨%fAuthUserRevokeRole, #AuthUserRevokeRole, DAuthUserRevokeRole⟩, ⟨%fAuthUserList, #AuthUserList, DAuthUserList⟩, ⟨%fAuthRoleList, #AuthRoleList, DAuthRoleList⟩, ⟨%fAuthRoleAdd, #AuthRoleAdd, DAuthRoleAdd⟩, ⟨%fAuthRoleDelete, #AuthRoleDelete, DAuthRoleDelete⟩, ⟨%fAuthRoleGet, #AuthRoleGet, DAuthRoleGet⟩, ⟨%fAuthRoleGrantPermission, #AuthRoleGrantPermission, DAuthRoleGrantPermission⟩, ⟨%fAuthRoleRevokePermission, #AuthRoleRevokePermission, DAuthRoleRevokePermission⟩, ⟨%fClusterVersionSet, #ClusterVersionSet, DClusterVersionSet⟩, ⟨%fClusterMemberAttrSet, #ClusterMemberAttrSet, DClusterMemberAttrSet⟩, ⟨%fDowngradeInfoSet, #DowngradeInfoSet, DDowngradeInfoSet⟩, ⟨%fDowngradeVersionTest, #DowngradeVersionTest, DDowngradeVersionTest⟩, #LeaseRevokeClaim, ⟨%fLeasePrimary, #LeasePrimary, DLeasePrimary⟩⟩, #HM, -⟩, #PRange, #PDeleteRange, #PTxn⟩
  ihave #HUf := uf2 _ _ _ $$ HM
  imod (roO_reqRo irrOHeader fHeader c.header headerOfC headerIs (fun q (x : irrWHeader.C) => pbUfRo etcdserverpb.RequestHeader q (ReqHeaderC.uf x)) E (fun x => by
    rw [irrOHeader_roC]; exact hdr_ro fHeader x) (fun x => by rw [irrOHeader_roC]; exact reqHeaderRoC_ufRo fHeader x)) $$ DHeader with ⟨#DHeader, UHeader⟩
  imod (roO_uf irrORange fRange c.range (fun q (x : irrWRange.C) => pbUfRo etcdserverpb.RangeRequest q (RangeReqC.uf x)) E (fun x => by rw [irrORange_roC]; unfold rangeReqRoC; iintro ⟨-, -, H, -⟩; iapply uf2 $$ H)) $$ DRange with URange
  imod (roO_req irrOPut fPut c.put putOfC txn.putRequestIs (fun q (x : irrWPut.C) => pbUfRo etcdserverpb.PutRequest q (PutReqC.uf x)) E (fun x hx => by rw [irrOPut_roC]; exact put_ro fPut x (irrRepr_put hr x hx))) $$ DPut with ⟨#DPut, UPut⟩
  imod (roO_uf irrODeleteRange fDeleteRange c.deleteRange (fun q (x : irrWDeleteRange.C) => pbUfRo etcdserverpb.DeleteRangeRequest q (DelRangeReqC.uf x)) E (fun x => by rw [irrODeleteRange_roC]; unfold delRangeReqRoC; iintro ⟨-, -, H, -⟩; iapply uf2 $$ H)) $$ DDeleteRange with UDeleteRange
  imod (roO_uf irrOTxn fTxn c.txn (fun q (x : irrWTxn.C) => txnReqUfRo q x) E (fun x => by rw [irrOTxn_roC]; exact txnReqRoC_ufRo fTxn x)) $$ DTxn with UTxn
  imod (roO_reqRo irrOCompaction fCompaction c.compaction CompactReqC.revision (fun l r => iprop(compactionIs l r ∗ compactionPhysIs l)) (fun q (x : irrWCompaction.C) => pbUfRo etcdserverpb.CompactionRequest q (CompactReqC.uf x)) E (fun x => by
    rw [irrOCompaction_roC]; exact compact_ro_full fCompaction x) (fun x => by rw [irrOCompaction_roC]; exact compactReqRoC_ufRo fCompaction x)) $$ DCompaction with ⟨#DCompaction, UCompaction⟩
  ihave ⟨#DCompaction, #DCompactionP⟩ := optReqIs_sep _ _ _ _ $$ DCompaction
  imod (roO_reqRo irrOLeaseGrant fLeaseGrant c.leaseGrant _ _ (fun q (x : irrWLeaseGrant.C) => pbUfRo etcdserverpb.LeaseGrantRequest q (LeaseGrantReqC.uf x)) E (fun x => by
    rw [irrOLeaseGrant_roC]; exact leaseGrant_ro fLeaseGrant x) (fun x => by rw [irrOLeaseGrant_roC]; exact leaseGrantReqRoC_ufRo fLeaseGrant x)) $$ DLeaseGrant with ⟨#DLeaseGrant, ULeaseGrant⟩
  imod (roO_reqRo irrOLeaseRevoke fLeaseRevoke c.leaseRevoke LeaseRevokeReqC.id leaseRevokeIs (fun q (x : irrWLeaseRevoke.C) => pbUfRo etcdserverpb.LeaseRevokeRequest q (LeaseRevokeReqC.uf x)) E (fun x => by
    rw [irrOLeaseRevoke_roC]; exact leaseRevoke_ro fLeaseRevoke x) (fun x => by rw [irrOLeaseRevoke_roC]; exact leaseRevokeReqRoC_ufRo fLeaseRevoke x)) $$ DLeaseRevoke with ⟨#DLeaseRevoke, ULeaseRevoke⟩
  imod (roO_reqRo irrOAlarm fAlarm c.alarm _ _ (fun q (x : irrWAlarm.C) => pbUfRo etcdserverpb.AlarmRequest q (AlarmReqC.uf x)) E (fun x => by
    rw [irrOAlarm_roC]; exact alarm_ro fAlarm x) (fun x => by rw [irrOAlarm_roC]; exact alarmReqRoC_ufRo fAlarm x)) $$ DAlarm with ⟨#DAlarm, UAlarm⟩
  imod (roO_reqRo irrOLeaseCheckpoint fLeaseCheckpoint c.leaseCheckpoint _ _ (fun q (x : irrWLeaseCheckpoint.C) => leaseCheckpointReqUfRo q x) E (fun x => by
    rw [irrOLeaseCheckpoint_roC]; exact leaseCheckpoint_ro fLeaseCheckpoint x) (fun x => by rw [irrOLeaseCheckpoint_roC]; exact leaseCheckpointReqRoC_ufRo fLeaseCheckpoint x)) $$ DLeaseCheckpoint with ⟨#DLeaseCheckpoint, ULeaseCheckpoint⟩
  imod (roO_reqRo irrOLeasePrimary fLeasePrimary c.leasePrimary LeasePrimaryReqC.id leasePrimaryIs (fun q (x : irrWLeasePrimary.C) => pbUfRo etcdserverpb.LeasePrimaryRequest q (LeasePrimaryReqC.uf x)) E (fun x => by
    rw [irrOLeasePrimary_roC]; exact leasePrimary_ro fLeasePrimary x) (fun x => by rw [irrOLeasePrimary_roC]; exact leasePrimaryReqRoC_ufRo fLeasePrimary x)) $$ DLeasePrimary with ⟨#DLeasePrimary, ULeasePrimary⟩
  imod (roO_presentUf etcdserverpb.AuthEnableRequest irrOAuthEnable fAuthEnable c.authEnable (fun q (x : irrWAuthEnable.C) => pbUfRo etcdserverpb.AuthEnableRequest q (AuthEnableReqC.uf x)) E (fun x => by rw [irrOAuthEnable_roC]; unfold authEnableReqRoC; iintro ⟨H, -⟩; iexact H) (fun x => by rw [irrOAuthEnable_roC]; exact authEnableReqRoC_ufRo fAuthEnable x) (fun x => by rw [irrOAuthEnable_roC]; iintro H; iunfold ufRoIs; iexists (AuthEnableReqC.uf x); iapply authEnableReqRoC_ufRo fAuthEnable x; iexact H)) $$ DAuthEnable with ⟨#DAuthEnable, UAuthEnable⟩
  imod (roO_presentUf etcdserverpb.AuthDisableRequest irrOAuthDisable fAuthDisable c.authDisable (fun q (x : irrWAuthDisable.C) => pbUfRo etcdserverpb.AuthDisableRequest q (AuthDisableReqC.uf x)) E (fun x => by rw [irrOAuthDisable_roC]; unfold authDisableReqRoC; iintro ⟨H, -⟩; iexact H) (fun x => by rw [irrOAuthDisable_roC]; exact authDisableReqRoC_ufRo fAuthDisable x) (fun x => by rw [irrOAuthDisable_roC]; iintro H; iunfold ufRoIs; iexists (AuthDisableReqC.uf x); iapply authDisableReqRoC_ufRo fAuthDisable x; iexact H)) $$ DAuthDisable with ⟨#DAuthDisable, UAuthDisable⟩
  imod (roO_presentUf etcdserverpb.AuthStatusRequest irrOAuthStatus fAuthStatus c.authStatus (fun q (x : irrWAuthStatus.C) => pbUfRo etcdserverpb.AuthStatusRequest q (AuthStatusReqC.uf x)) E (fun x => by rw [irrOAuthStatus_roC]; unfold authStatusReqRoC; iintro ⟨H, -⟩; iexact H) (fun x => by rw [irrOAuthStatus_roC]; exact authStatusReqRoC_ufRo fAuthStatus x) (fun x => by rw [irrOAuthStatus_roC]; iintro H; iunfold ufRoIs; iexists (AuthStatusReqC.uf x); iapply authStatusReqRoC_ufRo fAuthStatus x; iexact H)) $$ DAuthStatus with ⟨#DAuthStatus, UAuthStatus⟩
  imod (roO_reqRo irrOAuthenticate fAuthenticate c.authenticate _ _ (fun q (x : irrWAuthenticate.C) => pbUfRo etcdserverpb.InternalAuthenticateRequest q (InternalAuthReqC.uf x)) E (fun x => by
    rw [irrOAuthenticate_roC]; exact authenticate_ro fAuthenticate x) (fun x => by rw [irrOAuthenticate_roC]; exact internalAuthReqRoC_ufRo fAuthenticate x)) $$ DAuthenticate with ⟨#DAuthenticate, UAuthenticate⟩
  imod (roO_req irrOAuthUserAdd fAuthUserAdd c.authUserAdd _ _ (fun q (x : irrWAuthUserAdd.C) => authUserAddReqUfRo q x) E (fun x hx => by rw [irrOAuthUserAdd_roC]; exact userAdd_ro fAuthUserAdd x)) $$ DAuthUserAdd with ⟨#DAuthUserAdd, UAuthUserAdd⟩
  imod (roO_reqRo irrOAuthUserDelete fAuthUserDelete c.authUserDelete AuthUserDeleteReqC.name authUserDeleteIs (fun q (x : irrWAuthUserDelete.C) => pbUfRo etcdserverpb.AuthUserDeleteRequest q (AuthUserDeleteReqC.uf x)) E (fun x => by
    rw [irrOAuthUserDelete_roC]; exact userDelete_ro fAuthUserDelete x) (fun x => by rw [irrOAuthUserDelete_roC]; exact authUserDeleteReqRoC_ufRo fAuthUserDelete x)) $$ DAuthUserDelete with ⟨#DAuthUserDelete, UAuthUserDelete⟩
  imod (roO_reqRo irrOAuthUserGet fAuthUserGet c.authUserGet AuthUserGetReqC.name authUserGetIs (fun q (x : irrWAuthUserGet.C) => pbUfRo etcdserverpb.AuthUserGetRequest q (AuthUserGetReqC.uf x)) E (fun x => by
    rw [irrOAuthUserGet_roC]; exact userGet_ro fAuthUserGet x) (fun x => by rw [irrOAuthUserGet_roC]; exact authUserGetReqRoC_ufRo fAuthUserGet x)) $$ DAuthUserGet with ⟨#DAuthUserGet, UAuthUserGet⟩
  imod (roO_reqRo irrOAuthUserChangePassword fAuthUserChangePassword c.authUserChangePassword _ _ (fun q (x : irrWAuthUserChangePassword.C) => pbUfRo etcdserverpb.AuthUserChangePasswordRequest q (AuthUserChangePasswordReqC.uf x)) E (fun x => by
    rw [irrOAuthUserChangePassword_roC]; exact changePassword_ro fAuthUserChangePassword x) (fun x => by rw [irrOAuthUserChangePassword_roC]; exact authUserChangePasswordReqRoC_ufRo fAuthUserChangePassword x)) $$ DAuthUserChangePassword with ⟨#DAuthUserChangePassword, UAuthUserChangePassword⟩
  imod (roO_reqRo irrOAuthUserGrantRole fAuthUserGrantRole c.authUserGrantRole _ _ (fun q (x : irrWAuthUserGrantRole.C) => pbUfRo etcdserverpb.AuthUserGrantRoleRequest q (AuthUserGrantRoleReqC.uf x)) E (fun x => by
    rw [irrOAuthUserGrantRole_roC]; exact grantRole_ro fAuthUserGrantRole x) (fun x => by rw [irrOAuthUserGrantRole_roC]; exact authUserGrantRoleReqRoC_ufRo fAuthUserGrantRole x)) $$ DAuthUserGrantRole with ⟨#DAuthUserGrantRole, UAuthUserGrantRole⟩
  imod (roO_reqRo irrOAuthUserRevokeRole fAuthUserRevokeRole c.authUserRevokeRole _ _ (fun q (x : irrWAuthUserRevokeRole.C) => pbUfRo etcdserverpb.AuthUserRevokeRoleRequest q (AuthUserRevokeRoleReqC.uf x)) E (fun x => by
    rw [irrOAuthUserRevokeRole_roC]; exact revokeRole_ro fAuthUserRevokeRole x) (fun x => by rw [irrOAuthUserRevokeRole_roC]; exact authUserRevokeRoleReqRoC_ufRo fAuthUserRevokeRole x)) $$ DAuthUserRevokeRole with ⟨#DAuthUserRevokeRole, UAuthUserRevokeRole⟩
  imod (roO_presentUf etcdserverpb.AuthUserListRequest irrOAuthUserList fAuthUserList c.authUserList (fun q (x : irrWAuthUserList.C) => pbUfRo etcdserverpb.AuthUserListRequest q (AuthUserListReqC.uf x)) E (fun x => by rw [irrOAuthUserList_roC]; unfold authUserListReqRoC; iintro ⟨H, -⟩; iexact H) (fun x => by rw [irrOAuthUserList_roC]; exact authUserListReqRoC_ufRo fAuthUserList x) (fun x => by rw [irrOAuthUserList_roC]; iintro H; iunfold ufRoIs; iexists (AuthUserListReqC.uf x); iapply authUserListReqRoC_ufRo fAuthUserList x; iexact H)) $$ DAuthUserList with ⟨#DAuthUserList, UAuthUserList⟩
  imod (roO_presentUf etcdserverpb.AuthRoleListRequest irrOAuthRoleList fAuthRoleList c.authRoleList (fun q (x : irrWAuthRoleList.C) => pbUfRo etcdserverpb.AuthRoleListRequest q (AuthRoleListReqC.uf x)) E (fun x => by rw [irrOAuthRoleList_roC]; unfold authRoleListReqRoC; iintro ⟨H, -⟩; iexact H) (fun x => by rw [irrOAuthRoleList_roC]; exact authRoleListReqRoC_ufRo fAuthRoleList x) (fun x => by rw [irrOAuthRoleList_roC]; iintro H; iunfold ufRoIs; iexists (AuthRoleListReqC.uf x); iapply authRoleListReqRoC_ufRo fAuthRoleList x; iexact H)) $$ DAuthRoleList with ⟨#DAuthRoleList, UAuthRoleList⟩
  imod (roO_reqRo irrOAuthRoleAdd fAuthRoleAdd c.authRoleAdd AuthRoleAddReqC.name authRoleAddIs (fun q (x : irrWAuthRoleAdd.C) => pbUfRo etcdserverpb.AuthRoleAddRequest q (AuthRoleAddReqC.uf x)) E (fun x => by
    rw [irrOAuthRoleAdd_roC]; exact roleAdd_ro fAuthRoleAdd x) (fun x => by rw [irrOAuthRoleAdd_roC]; exact authRoleAddReqRoC_ufRo fAuthRoleAdd x)) $$ DAuthRoleAdd with ⟨#DAuthRoleAdd, UAuthRoleAdd⟩
  imod (roO_reqRo irrOAuthRoleDelete fAuthRoleDelete c.authRoleDelete AuthRoleDeleteReqC.role authRoleDeleteIs (fun q (x : irrWAuthRoleDelete.C) => pbUfRo etcdserverpb.AuthRoleDeleteRequest q (AuthRoleDeleteReqC.uf x)) E (fun x => by
    rw [irrOAuthRoleDelete_roC]; exact roleDelete_ro fAuthRoleDelete x) (fun x => by rw [irrOAuthRoleDelete_roC]; exact authRoleDeleteReqRoC_ufRo fAuthRoleDelete x)) $$ DAuthRoleDelete with ⟨#DAuthRoleDelete, UAuthRoleDelete⟩
  imod (roO_reqRo irrOAuthRoleGet fAuthRoleGet c.authRoleGet AuthRoleGetReqC.role authRoleGetIs (fun q (x : irrWAuthRoleGet.C) => pbUfRo etcdserverpb.AuthRoleGetRequest q (AuthRoleGetReqC.uf x)) E (fun x => by
    rw [irrOAuthRoleGet_roC]; exact roleGet_ro fAuthRoleGet x) (fun x => by rw [irrOAuthRoleGet_roC]; exact authRoleGetReqRoC_ufRo fAuthRoleGet x)) $$ DAuthRoleGet with ⟨#DAuthRoleGet, UAuthRoleGet⟩
  imod (roO_req irrOAuthRoleGrantPermission fAuthRoleGrantPermission c.authRoleGrantPermission _ _ (fun q (x : irrWAuthRoleGrantPermission.C) => grantPermReqUfRo q x) E (fun x hx => by rw [irrOAuthRoleGrantPermission_roC]; exact grantPerm_ro fAuthRoleGrantPermission x (fun p hp => irrRepr_authRoleGrantPermission hr x p hx hp))) $$ DAuthRoleGrantPermission with ⟨#DAuthRoleGrantPermission, UAuthRoleGrantPermission⟩
  imod (roO_reqRo irrOAuthRoleRevokePermission fAuthRoleRevokePermission c.authRoleRevokePermission _ _ (fun q (x : irrWAuthRoleRevokePermission.C) => pbUfRo etcdserverpb.AuthRoleRevokePermissionRequest q (AuthRoleRevokePermissionReqC.uf x)) E (fun x => by
    rw [irrOAuthRoleRevokePermission_roC]; exact revokePerm_ro fAuthRoleRevokePermission x) (fun x => by rw [irrOAuthRoleRevokePermission_roC]; exact authRoleRevokePermissionReqRoC_ufRo fAuthRoleRevokePermission x)) $$ DAuthRoleRevokePermission with ⟨#DAuthRoleRevokePermission, UAuthRoleRevokePermission⟩
  imod (roO_reqRo irrOClusterVersionSet fClusterVersionSet c.clusterVersionSet ClusterVersionSetReqC.ver clusterVersionSetIs (fun q (x : irrWClusterVersionSet.C) => pbUfRo membershippb.ClusterVersionSetRequest q (ClusterVersionSetReqC.uf x)) E (fun x => by
    rw [irrOClusterVersionSet_roC]; exact clusterVersionSet_ro fClusterVersionSet x) (fun x => by rw [irrOClusterVersionSet_roC]; exact clusterVersionSetReqRoC_ufRo fClusterVersionSet x)) $$ DClusterVersionSet with ⟨#DClusterVersionSet, UClusterVersionSet⟩
  imod (roO_req irrOClusterMemberAttrSet fClusterMemberAttrSet c.clusterMemberAttrSet _ _ (fun q (x : irrWClusterMemberAttrSet.C) => memberAttrSetReqUfRo q x) E (fun x hx => by rw [irrOClusterMemberAttrSet_roC]; exact memberAttr_ro fClusterMemberAttrSet x (irrRepr_clusterMemberAttrSet hr x hx))) $$ DClusterMemberAttrSet with ⟨#DClusterMemberAttrSet, UClusterMemberAttrSet⟩
  imod (roO_reqRo irrODowngradeInfoSet fDowngradeInfoSet c.downgradeInfoSet _ _ (fun q (x : irrWDowngradeInfoSet.C) => pbUfRo membershippb.DowngradeInfoSetRequest q (DowngradeInfoSetReqC.uf x)) E (fun x => by
    rw [irrODowngradeInfoSet_roC]; exact downgradeInfoSet_ro fDowngradeInfoSet x) (fun x => by rw [irrODowngradeInfoSet_roC]; exact downgradeInfoSetReqRoC_ufRo fDowngradeInfoSet x)) $$ DDowngradeInfoSet with ⟨#DDowngradeInfoSet, UDowngradeInfoSet⟩
  imod (roO_dvt irrODowngradeVersionTest fDowngradeVersionTest c.downgradeVersionTest (fun q (x : irrWDowngradeVersionTest.C) => pbUfRo etcdserverpb.DowngradeVersionTestRequest q (DowngradeVersionTestReqC.uf x)) E (fun x => by rw [irrODowngradeVersionTest_roC]; unfold downgradeVersionTestReqRoC; iintro ⟨H, -⟩; iexact H) (fun x => by rw [irrODowngradeVersionTest_roC]; exact downgradeVersionTestReqRoC_ufRo fDowngradeVersionTest x) (fun x => by rw [irrODowngradeVersionTest_roC]; exact dvt_ro fDowngradeVersionTest x)) $$ DDowngradeVersionTest with ⟨#DDowngradeVersionTest, UDowngradeVersionTest⟩
  ihave #Huf : iprop(irrUfRo (GF := GF) l c) $$ [UHeader URange UPut UDeleteRange UTxn UCompaction ULeaseGrant ULeaseRevoke UAlarm ULeaseCheckpoint ULeasePrimary UAuthEnable UAuthDisable UAuthStatus UAuthenticate UAuthUserAdd UAuthUserDelete UAuthUserGet UAuthUserChangePassword UAuthUserGrantRole UAuthUserRevokeRole UAuthUserList UAuthRoleList UAuthRoleAdd UAuthRoleDelete UAuthRoleGet UAuthRoleGrantPermission UAuthRoleRevokePermission UClusterVersionSet UClusterMemberAttrSet UDowngradeInfoSet UDowngradeVersionTest]
  · unfold irrUfRo irrUfField
    dsimp only
    iframe HUf
    isplitl [UHeader]
    · iexists fHeader; iframe Header; iexact UHeader
    isplitl [URange]
    · iexists fRange; iframe Range; iexact URange
    isplitl [UPut]
    · iexists fPut; iframe Put; iexact UPut
    isplitl [UDeleteRange]
    · iexists fDeleteRange; iframe DeleteRange; iexact UDeleteRange
    isplitl [UTxn]
    · iexists fTxn; iframe Txn; iexact UTxn
    isplitl [UCompaction]
    · iexists fCompaction; iframe Compaction; iexact UCompaction
    isplitl [ULeaseGrant]
    · iexists fLeaseGrant; iframe LeaseGrant; iexact ULeaseGrant
    isplitl [ULeaseRevoke]
    · iexists fLeaseRevoke; iframe LeaseRevoke; iexact ULeaseRevoke
    isplitl [UAlarm]
    · iexists fAlarm; iframe Alarm; iexact UAlarm
    isplitl [ULeaseCheckpoint]
    · iexists fLeaseCheckpoint; iframe LeaseCheckpoint; iexact ULeaseCheckpoint
    isplitl [ULeasePrimary]
    · iexists fLeasePrimary; iframe LeasePrimary; iexact ULeasePrimary
    isplitl [UAuthEnable]
    · iexists fAuthEnable; iframe AuthEnable; iexact UAuthEnable
    isplitl [UAuthDisable]
    · iexists fAuthDisable; iframe AuthDisable; iexact UAuthDisable
    isplitl [UAuthStatus]
    · iexists fAuthStatus; iframe AuthStatus; iexact UAuthStatus
    isplitl [UAuthenticate]
    · iexists fAuthenticate; iframe Authenticate; iexact UAuthenticate
    isplitl [UAuthUserAdd]
    · iexists fAuthUserAdd; iframe AuthUserAdd; iexact UAuthUserAdd
    isplitl [UAuthUserDelete]
    · iexists fAuthUserDelete; iframe AuthUserDelete; iexact UAuthUserDelete
    isplitl [UAuthUserGet]
    · iexists fAuthUserGet; iframe AuthUserGet; iexact UAuthUserGet
    isplitl [UAuthUserChangePassword]
    · iexists fAuthUserChangePassword; iframe AuthUserChangePassword; iexact UAuthUserChangePassword
    isplitl [UAuthUserGrantRole]
    · iexists fAuthUserGrantRole; iframe AuthUserGrantRole; iexact UAuthUserGrantRole
    isplitl [UAuthUserRevokeRole]
    · iexists fAuthUserRevokeRole; iframe AuthUserRevokeRole; iexact UAuthUserRevokeRole
    isplitl [UAuthUserList]
    · iexists fAuthUserList; iframe AuthUserList; iexact UAuthUserList
    isplitl [UAuthRoleList]
    · iexists fAuthRoleList; iframe AuthRoleList; iexact UAuthRoleList
    isplitl [UAuthRoleAdd]
    · iexists fAuthRoleAdd; iframe AuthRoleAdd; iexact UAuthRoleAdd
    isplitl [UAuthRoleDelete]
    · iexists fAuthRoleDelete; iframe AuthRoleDelete; iexact UAuthRoleDelete
    isplitl [UAuthRoleGet]
    · iexists fAuthRoleGet; iframe AuthRoleGet; iexact UAuthRoleGet
    isplitl [UAuthRoleGrantPermission]
    · iexists fAuthRoleGrantPermission; iframe AuthRoleGrantPermission; iexact UAuthRoleGrantPermission
    isplitl [UAuthRoleRevokePermission]
    · iexists fAuthRoleRevokePermission; iframe AuthRoleRevokePermission; iexact UAuthRoleRevokePermission
    isplitl [UClusterVersionSet]
    · iexists fClusterVersionSet; iframe ClusterVersionSet; iexact UClusterVersionSet
    isplitl [UClusterMemberAttrSet]
    · iexists fClusterMemberAttrSet; iframe ClusterMemberAttrSet; iexact UClusterMemberAttrSet
    isplitl [UDowngradeInfoSet]
    · iexists fDowngradeInfoSet; iframe DowngradeInfoSet; iexact UDowngradeInfoSet
    iexists fDowngradeVersionTest; iframe DowngradeVersionTest; iexact UDowngradeVersionTest
  ihave #Hdvp : irrField l go!"DowngradeVersionTest" (fun q => presentIs q c.downgradeVersionTest.isSome) $$ []
  · iexists fDowngradeVersionTest; iframe DowngradeVersionTest; iapply downgradeVersionTestIs_present; iexact DDowngradeVersionTest
  ihave #Hnh := irrUfNoHdrIs_of_ufRo l c hr $$ Huf Hdvp
  icases Hnh with ⟨#Hnh1, #Hnh2⟩
  imodintro
  iunfold internalRaftRequestFullIs
  isplitr
  · iapply internalRaftRequestIs_intro
    simp only [irrOfC_id, irrOfC_header, irrOfC_range, irrOfC_put, irrOfC_deleteRange, irrOfC_txnW, irrOfC_compaction, irrOfC_leaseGrant, irrOfC_leaseRevoke, irrOfC_alarm, irrOfC_leaseCheckpoint, irrOfC_leaseRevokeClaim, irrOfC_leasePrimary, irrOfC_authEnable, irrOfC_authDisable, irrOfC_authStatus, irrOfC_authenticate, irrOfC_authUserAdd, irrOfC_authUserDelete, irrOfC_authUserGet, irrOfC_authUserChangePassword, irrOfC_authUserGrantRole, irrOfC_authUserRevokeRole, irrOfC_authUserList, irrOfC_authRoleList, irrOfC_authRoleAdd, irrOfC_authRoleDelete, irrOfC_authRoleGet, irrOfC_authRoleGrantPermission, irrOfC_authRoleRevokePermission, irrOfC_clusterVersionSet, irrOfC_clusterMemberAttrSet, irrOfC_downgradeInfoSet, irrOfC_downgradeVersionTest]
    dsimp only [irrWRange_C, irrWPut_C, irrWDeleteRange_C, irrWTxn_C, irrWHeader_C, irrWCompaction_C, irrWLeaseRevoke_C, irrWLeasePrimary_C, irrWAuthUserDelete_C, irrWAuthUserGet_C, irrWAuthRoleAdd_C, irrWAuthRoleDelete_C, irrWAuthRoleGet_C, irrWClusterVersionSet_C]
    isplitr
    · ipureintro; exact Hl0
    isplitr
    · iexact ID
    isplitr
    · iexists fHeader; iframe Header; iexact DHeader
    isplitr
    · iexact PRange
    isplitr
    · iexists fPut; iframe Put; iexact DPut
    isplitr
    · iexact PDeleteRange
    isplitr
    · iexact PTxn
    isplitr
    · iexists fCompaction; iframe Compaction; iexact DCompaction
    isplitr
    · iexists fLeaseGrant; iframe LeaseGrant; iexact DLeaseGrant
    isplitr
    · iexists fLeaseRevoke; iframe LeaseRevoke; iexact DLeaseRevoke
    isplitr
    · iexists fAlarm; iframe Alarm; iexact DAlarm
    isplitr
    · iexists fLeaseCheckpoint; iframe LeaseCheckpoint; iexact DLeaseCheckpoint
    isplitr
    · iexact LeaseRevokeClaim
    isplitr
    · iexists fLeasePrimary; iframe LeasePrimary; iexact DLeasePrimary
    isplitr
    · iexists fAuthEnable; iframe AuthEnable; iapply presentUfIs_present; iexact DAuthEnable
    isplitr
    · iexists fAuthDisable; iframe AuthDisable; iapply presentUfIs_present; iexact DAuthDisable
    isplitr
    · iexists fAuthStatus; iframe AuthStatus; iapply presentUfIs_present; iexact DAuthStatus
    isplitr
    · iexists fAuthenticate; iframe Authenticate; iexact DAuthenticate
    isplitr
    · iexists fAuthUserAdd; iframe AuthUserAdd; iexact DAuthUserAdd
    isplitr
    · iexists fAuthUserDelete; iframe AuthUserDelete; iexact DAuthUserDelete
    isplitr
    · iexists fAuthUserGet; iframe AuthUserGet; iexact DAuthUserGet
    isplitr
    · iexists fAuthUserChangePassword; iframe AuthUserChangePassword; iexact DAuthUserChangePassword
    isplitr
    · iexists fAuthUserGrantRole; iframe AuthUserGrantRole; iexact DAuthUserGrantRole
    isplitr
    · iexists fAuthUserRevokeRole; iframe AuthUserRevokeRole; iexact DAuthUserRevokeRole
    isplitr
    · iexists fAuthUserList; iframe AuthUserList; iapply presentUfIs_present; iexact DAuthUserList
    isplitr
    · iexists fAuthRoleList; iframe AuthRoleList; iapply presentUfIs_present; iexact DAuthRoleList
    isplitr
    · iexists fAuthRoleAdd; iframe AuthRoleAdd; iexact DAuthRoleAdd
    isplitr
    · iexists fAuthRoleDelete; iframe AuthRoleDelete; iexact DAuthRoleDelete
    isplitr
    · iexists fAuthRoleGet; iframe AuthRoleGet; iexact DAuthRoleGet
    isplitr
    · iexists fAuthRoleGrantPermission; iframe AuthRoleGrantPermission; iexact DAuthRoleGrantPermission
    isplitr
    · iexists fAuthRoleRevokePermission; iframe AuthRoleRevokePermission; iexact DAuthRoleRevokePermission
    isplitr
    · iexists fClusterVersionSet; iframe ClusterVersionSet; iexact DClusterVersionSet
    isplitr
    · iexists fClusterMemberAttrSet; iframe ClusterMemberAttrSet; iexact DClusterMemberAttrSet
    isplitr
    · iexists fDowngradeInfoSet; iframe DowngradeInfoSet; iexact DDowngradeInfoSet
    iexists fDowngradeVersionTest; iframe DowngradeVersionTest
    iapply downgradeVersionTestIs_present; iexact DDowngradeVersionTest
  iunfold irrMarshalExtraIs
  simp only [irrOfC_compaction, irrOfC_authEnable, irrOfC_authDisable, irrOfC_authStatus, irrOfC_authUserList, irrOfC_authRoleList, irrOfC_downgradeVersionTest]
  dsimp only [irrWCompaction_C]
  isplitr
  · iexists fCompaction; iframe Compaction; iexact DCompactionP
  isplitr
  · iexists fAuthEnable; iframe AuthEnable; iexact DAuthEnable
  isplitr
  · iexists fAuthDisable; iframe AuthDisable; iexact DAuthDisable
  isplitr
  · iexists fAuthStatus; iframe AuthStatus; iexact DAuthStatus
  isplitr
  · iexists fAuthUserList; iframe AuthUserList; iexact DAuthUserList
  isplitr
  · iexists fAuthRoleList; iframe AuthRoleList; iexact DAuthRoleList
  isplitr
  · iexists fDowngradeVersionTest; iframe DowngradeVersionTest; iexact DDowngradeVersionTest
  isplitr
  · iexact Hnh1
  iexact Hnh2

end
end irrDir
end EtcdGrove
end Perennial
#print axioms Perennial.EtcdGrove.irrDir.irrRoC_dir
