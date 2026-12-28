/-
**A decoded raft request, as its text method reads it** (`InternalRaftRequest.textRo`): the applier's view of the request
(`internalRaftRequestFullIs`: every exported field) with the decoder's (`EtcdPb.irrUfRo`: every level's unknown fields,
which parse). For the case of `InternalRaftStringer.String` that formats the request as it is, in which the seven fields
the stringer tests before are nil. One lemma per message type, then the fields together.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbIrrElim
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.InternalRaftRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.WireOk

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apply

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem header_text (l : Loc) (a : _) (uf : List w8) (hv : WFields 10001 uf) :
    headerIs l a ∗ EtcdPb.pbUfRo (GF := GF) etcdserverpb.RequestHeader l uf ⊢ RequestHeader.textRo l := by
  unfold headerIs RequestHeader.textRo
  iintro ⟨⟨%h, #F1, #F2, #F3⟩, #HU⟩
  isplitr
  · ipureintro; exact h
  isplitr
  · iexists _; iexact F1
  isplitr
  · iexists _; iexact F2
  isplitr
  · iexists _; iexact F3
  iexists uf
  isplitr
  · iexact HU
  ipureintro; exact hv

theorem compaction_text (l : Loc) (a : _) (uf : List w8) (hv : WFields 10001 uf) :
    (compactionIs l a ∗ compactionPhysIs l) ∗ EtcdPb.pbUfRo (GF := GF) etcdserverpb.CompactionRequest l uf ⊢ CompactionRequest.textRo l := by
  unfold compactionIs compactionPhysIs CompactionRequest.textRo
  iintro ⟨⟨⟨%h, #F1⟩, #F2⟩, #HU⟩
  isplitr
  · ipureintro; exact h
  isplitr
  · iexists _; iexact F1
  isplitr
  · iexact F2
  iexists uf
  isplitr
  · iexact HU
  ipureintro; exact hv

theorem leasePrimary_text (l : Loc) (a : _) (uf : List w8) (hv : WFields 10001 uf) :
    leasePrimaryIs l a ∗ EtcdPb.pbUfRo (GF := GF) etcdserverpb.LeasePrimaryRequest l uf ⊢ LeasePrimaryRequest.textRo l := by
  unfold leasePrimaryIs LeasePrimaryRequest.textRo
  iintro ⟨⟨%h, #F1⟩, #HU⟩
  isplitr
  · ipureintro; exact h
  isplitr
  · iexists _; iexact F1
  iexists uf
  isplitr
  · iexact HU
  ipureintro; exact hv

theorem alarm_text (l : Loc) (a : _) (uf : List w8) (hv : WFields 10001 uf) :
    alarmRequestIs l a ∗ EtcdPb.pbUfRo (GF := GF) etcdserverpb.AlarmRequest l uf ⊢ AlarmRequest.textRo l := by
  unfold alarmRequestIs AlarmRequest.textRo
  iintro ⟨⟨%h, #F1, #F2, #F3⟩, #HU⟩
  isplitr
  · ipureintro; exact h
  isplitr
  · iexists _; iexact F1
  isplitr
  · iexists _; iexact F3
  isplitr
  · iexists _; iexact F2
  iexists uf
  isplitr
  · iexact HU
  ipureintro; exact hv

theorem checkpoint_text (l : Loc) (a : _) (uf : List w8) (hv : WFields 10001 uf) :
    checkpointIs l a ∗ EtcdPb.pbUfRo (GF := GF) etcdserverpb.LeaseCheckpoint l uf ⊢ LeaseCheckpoint.textRo l := by
  unfold checkpointIs LeaseCheckpoint.textRo
  iintro ⟨⟨%h, #F1, #F2⟩, #HU⟩
  isplitr
  · ipureintro; exact h
  isplitr
  · iexists _; iexact F1
  isplitr
  · iexists _; iexact F2
  iexists uf
  isplitr
  · iexact HU
  ipureintro; exact hv

theorem authUserGet_text (l : Loc) (a : _) (uf : List w8) (hv : WFields 10001 uf) :
    authUserGetIs l a ∗ EtcdPb.pbUfRo (GF := GF) etcdserverpb.AuthUserGetRequest l uf ⊢ AuthUserGetRequest.textRo l := by
  unfold authUserGetIs AuthUserGetRequest.textRo
  iintro ⟨⟨%h, #F1⟩, #HU⟩
  isplitr
  · ipureintro; exact h
  isplitr
  · iexists _; iexact F1
  iexists uf
  isplitr
  · iexact HU
  ipureintro; exact hv

theorem authRoleGet_text (l : Loc) (a : _) (uf : List w8) (hv : WFields 10001 uf) :
    authRoleGetIs l a ∗ EtcdPb.pbUfRo (GF := GF) etcdserverpb.AuthRoleGetRequest l uf ⊢ AuthRoleGetRequest.textRo l := by
  unfold authRoleGetIs AuthRoleGetRequest.textRo
  iintro ⟨⟨%h, #F1⟩, #HU⟩
  isplitr
  · ipureintro; exact h
  isplitr
  · iexists _; iexact F1
  iexists uf
  isplitr
  · iexact HU
  ipureintro; exact hv

theorem authRoleAdd_text (l : Loc) (a : _) (uf : List w8) (hv : WFields 10001 uf) :
    authRoleAddIs l a ∗ EtcdPb.pbUfRo (GF := GF) etcdserverpb.AuthRoleAddRequest l uf ⊢ AuthRoleAddRequest.textRo l := by
  unfold authRoleAddIs AuthRoleAddRequest.textRo
  iintro ⟨⟨%h, #F1⟩, #HU⟩
  isplitr
  · ipureintro; exact h
  isplitr
  · iexists _; iexact F1
  iexists uf
  isplitr
  · iexact HU
  ipureintro; exact hv

theorem authUserDelete_text (l : Loc) (a : _) (uf : List w8) (hv : WFields 10001 uf) :
    authUserDeleteIs l a ∗ EtcdPb.pbUfRo (GF := GF) etcdserverpb.AuthUserDeleteRequest l uf ⊢ AuthUserDeleteRequest.textRo l := by
  unfold authUserDeleteIs auth.userDeleteReqIs AuthUserDeleteRequest.textRo
  iintro ⟨⟨%h, #F1⟩, #HU⟩
  isplitr
  · ipureintro; exact h
  isplitr
  · iexists _; iexact F1
  iexists uf
  isplitr
  · iexact HU
  ipureintro; exact hv

theorem authRoleDelete_text (l : Loc) (a : _) (uf : List w8) (hv : WFields 10001 uf) :
    authRoleDeleteIs l a ∗ EtcdPb.pbUfRo (GF := GF) etcdserverpb.AuthRoleDeleteRequest l uf ⊢ AuthRoleDeleteRequest.textRo l := by
  unfold authRoleDeleteIs auth.roleDeleteReqIs AuthRoleDeleteRequest.textRo
  iintro ⟨⟨%h, #F1⟩, #HU⟩
  isplitr
  · ipureintro; exact h
  isplitr
  · iexists _; iexact F1
  iexists uf
  isplitr
  · iexact HU
  ipureintro; exact hv

theorem authUserGrantRole_text (l : Loc) (a : _) (uf : List w8) (hv : WFields 10001 uf) :
    authUserGrantRoleIs l a ∗ EtcdPb.pbUfRo (GF := GF) etcdserverpb.AuthUserGrantRoleRequest l uf ⊢ AuthUserGrantRoleRequest.textRo l := by
  unfold authUserGrantRoleIs auth.userGrantRoleReqIs AuthUserGrantRoleRequest.textRo
  iintro ⟨⟨%h, #F1, #F2⟩, #HU⟩
  isplitr
  · ipureintro; exact h
  isplitr
  · iexists _; iexact F1
  isplitr
  · iexists _; iexact F2
  iexists uf
  isplitr
  · iexact HU
  ipureintro; exact hv

theorem authUserRevokeRole_text (l : Loc) (a : _) (uf : List w8) (hv : WFields 10001 uf) :
    authUserRevokeRoleIs l a ∗ EtcdPb.pbUfRo (GF := GF) etcdserverpb.AuthUserRevokeRoleRequest l uf ⊢ AuthUserRevokeRoleRequest.textRo l := by
  unfold authUserRevokeRoleIs auth.userRevokeRoleReqIs AuthUserRevokeRoleRequest.textRo
  iintro ⟨⟨%h, #F1, #F2⟩, #HU⟩
  isplitr
  · ipureintro; exact h
  isplitr
  · iexists _; iexact F1
  isplitr
  · iexists _; iexact F2
  iexists uf
  isplitr
  · iexact HU
  ipureintro; exact hv

theorem authRoleRevokePermission_text (l : Loc) (a : _) (uf : List w8) (hv : WFields 10001 uf) :
    authRoleRevokePermissionIs l a ∗ EtcdPb.pbUfRo (GF := GF) etcdserverpb.AuthRoleRevokePermissionRequest l uf ⊢ AuthRoleRevokePermissionRequest.textRo l := by
  unfold authRoleRevokePermissionIs auth.roleRevokePermissionReqIs AuthRoleRevokePermissionRequest.textRo
  iintro ⟨⟨%h, #F1, ⟨%k, #F2, #B2⟩, ⟨%r, #F3, #B3⟩⟩, #HU⟩
  isplitr
  · ipureintro; exact h
  isplitr
  · iexists _; iexact F1
  isplitr
  · iexists _, _; isplitr
    · iexact F2
    iexact B2
  isplitr
  · iexists _, _; isplitr
    · iexact F3
    iexact B3
  iexists uf
  isplitr
  · iexact HU
  ipureintro; exact hv

theorem clusterVersionSet_text (l : Loc) (a : _) (uf : List w8) (hv : WFields 10001 uf) :
    clusterVersionSetIs l a ∗ EtcdPb.pbUfRo (GF := GF) membershippb.ClusterVersionSetRequest l uf ⊢ ClusterVersionSetRequest.textRo l := by
  unfold clusterVersionSetIs ClusterVersionSetRequest.textRo
  iintro ⟨⟨%h, #F1⟩, #HU⟩
  isplitr
  · ipureintro; exact h
  isplitr
  · iexists _; iexact F1
  iexists uf
  isplitr
  · iexact HU
  ipureintro; exact hv

theorem downgradeInfoSet_text (l : Loc) (a : _) (uf : List w8) (hv : WFields 10001 uf) :
    downgradeInfoSetIs l a ∗ EtcdPb.pbUfRo (GF := GF) membershippb.DowngradeInfoSetRequest l uf ⊢ DowngradeInfoSetRequest.textRo l := by
  unfold downgradeInfoSetIs DowngradeInfoSetRequest.textRo
  iintro ⟨⟨%h, #F1, #F2⟩, #HU⟩
  isplitr
  · ipureintro; exact h
  isplitr
  · iexists _; iexact F1
  isplitr
  · iexists _; iexact F2
  iexists uf
  isplitr
  · iexact HU
  ipureintro; exact hv

theorem range_text (l : Loc) (a : _) (uf : List w8) (hv : WFields 10001 uf) :
    txn.rangeRequestIs l a ∗ EtcdPb.pbUfRo (GF := GF) etcdserverpb.RangeRequest l uf ⊢ RangeRequest.textRo l := by
  unfold txn.rangeRequestIs RangeRequest.textRo RangeRequest.textRoK
  iintro ⟨⟨%h, %ksl, %esl, %k, %e, %rev, %limit, %order, %target, %ser, %ko, %co, %minM, %maxM, %minC, %maxC, #F1, #B1, #F2, #B2, #F3, #F4, #F5, #F6, #F7, #F8, #F9, #F10, #F11, #F12, #F13, -⟩, #HU⟩
  iexists _
  isplitr
  · ipureintro; exact h
  iexists k, e, uf
  isplitr
  · iexists _; isplitr
    · iexact F1
    iexact B1
  isplitr
  · iexists _; isplitr
    · iexact F2
    iexact B2
  isplitr
  · iexists _; iexact F3
  isplitr
  · iexists _; iexact F4
  isplitr
  · iexists _; iexact F5
  isplitr
  · iexists _; iexact F6
  isplitr
  · iexists _; iexact F7
  isplitr
  · iexists _; iexact F8
  isplitr
  · iexists _; iexact F9
  isplitr
  · iexists _; iexact F10
  isplitr
  · iexists _; iexact F11
  isplitr
  · iexists _; iexact F12
  isplitr
  · iexists _; iexact F13
  isplitr
  · iexact HU
  isplitr
  · ipureintro; exact hv
  ipureintro; exact Nat.le_refl _

theorem deleteRange_text (l : Loc) (a : _) (uf : List w8) (hv : WFields 10001 uf) :
    txn.deleteRangeRequestIs l a ∗ EtcdPb.pbUfRo (GF := GF) etcdserverpb.DeleteRangeRequest l uf ⊢ DeleteRangeRequest.textRo l := by
  unfold txn.deleteRangeRequestIs DeleteRangeRequest.textRo DeleteRangeRequest.textRoK
  iintro ⟨⟨%h, %ksl, %esl, %k, %e, %pk, #F1, #B1, #F2, #B2, #F3, -⟩, #HU⟩
  iexists _
  isplitr
  · ipureintro; exact h
  iexists k, e, uf
  isplitr
  · iexists _; isplitr
    · iexact F1
    iexact B1
  isplitr
  · iexists _; isplitr
    · iexact F2
    iexact B2
  isplitr
  · iexists _; iexact F3
  isplitr
  · iexact HU
  isplitr
  · ipureintro; exact hv
  ipureintro; exact Nat.le_refl _

/-- A presence-only request. -/
theorem presence_text (T : Type) (l : Loc) (b : Bool) (uf : List w8) (hv : WFields 10001 uf) :
    presentIs l b ∗ EtcdPb.pbUfRo (GF := GF) T l uf ⊢
      ⌜l = null⌝ ∨ (⌜l ≠ null⌝ ∗ ∃ uf : List w8, EtcdPb.pbUfRo T l uf ∗ ⌜WFields 10001 uf⌝) := by
  unfold presentIs
  iintro ⟨-, #HU⟩
  by_cases h : l = null
  · ileft; ipureintro; exact h
  iright
  isplitr
  · ipureintro; exact h
  iexists uf
  isplitr
  · iexact HU
  ipureintro; exact hv

theorem authEnable_text (l : Loc) (b : Bool) (uf : List w8) (hv : WFields 10001 uf) :
    presentIs l b ∗ EtcdPb.pbUfRo (GF := GF) etcdserverpb.AuthEnableRequest l uf ⊢ ⌜l = null⌝ ∨ AuthEnableRequest.textRo l := by
  unfold AuthEnableRequest.textRo; exact presence_text _ l b uf hv

theorem authDisable_text (l : Loc) (b : Bool) (uf : List w8) (hv : WFields 10001 uf) :
    presentIs l b ∗ EtcdPb.pbUfRo (GF := GF) etcdserverpb.AuthDisableRequest l uf ⊢ ⌜l = null⌝ ∨ AuthDisableRequest.textRo l := by
  unfold AuthDisableRequest.textRo; exact presence_text _ l b uf hv

theorem authStatus_text (l : Loc) (b : Bool) (uf : List w8) (hv : WFields 10001 uf) :
    presentIs l b ∗ EtcdPb.pbUfRo (GF := GF) etcdserverpb.AuthStatusRequest l uf ⊢ ⌜l = null⌝ ∨ AuthStatusRequest.textRo l := by
  unfold AuthStatusRequest.textRo; exact presence_text _ l b uf hv

theorem authUserList_text (l : Loc) (b : Bool) (uf : List w8) (hv : WFields 10001 uf) :
    presentIs l b ∗ EtcdPb.pbUfRo (GF := GF) etcdserverpb.AuthUserListRequest l uf ⊢ ⌜l = null⌝ ∨ AuthUserListRequest.textRo l := by
  unfold AuthUserListRequest.textRo; exact presence_text _ l b uf hv

theorem authRoleList_text (l : Loc) (b : Bool) (uf : List w8) (hv : WFields 10001 uf) :
    presentIs l b ∗ EtcdPb.pbUfRo (GF := GF) etcdserverpb.AuthRoleListRequest l uf ⊢ ⌜l = null⌝ ∨ AuthRoleListRequest.textRo l := by
  unfold AuthRoleListRequest.textRo; exact presence_text _ l b uf hv

theorem downgradeVersionTest_text (l : Loc) (b : Bool) (uf : List w8) (hv : WFields 10001 uf) :
    downgradeVersionTestIs l b ∗ EtcdPb.pbUfRo (GF := GF) etcdserverpb.DowngradeVersionTestRequest l uf ⊢
      ⌜l = null⌝ ∨ DowngradeVersionTestRequest.textRo l := by
  cases b with
  | false => simp only [downgradeVersionTestIs]; iintro ⟨%h, -⟩; ileft; ipureintro; exact h
  | true =>
    simp only [downgradeVersionTestIs]
    unfold DowngradeVersionTestRequest.textRo
    iintro ⟨⟨%h, #F1⟩, #HU⟩
    iright
    isplitr
    · ipureintro; exact h
    isplitr
    · iexact F1
    iexists uf
    isplitr
    · iexact HU
    ipureintro; exact hv

theorem checkpoints_text : ∀ (ps : List Loc) (cms : List CheckpointModel) (xs : List EtcdPb.LeaseCheckpointC),
    ps.length = cms.length → (∀ k ∈ xs, WFields 10001 k.uf) →
    ([∗list] pc ∈ ps.zip cms, checkpointIs pc.1 pc.2) ∗
      ([∗list] q;k ∈ ps;xs, EtcdPb.pbUfRo (GF := GF) etcdserverpb.LeaseCheckpoint q k.uf) ⊢
      [∗list] q ∈ ps, LeaseCheckpoint.textRo q
  | [], _, _, _, _ => by iintro -; iapply BigSepL.bigSepL_nil.2; iempintro
  | _ :: _, [], _, h, _ => by simp at h
  | p :: ps, cm :: cms, [], _, _ => by
    iintro ⟨-, H⟩
    ihave %h := BigSepL2.bigSepL2_length $$ H
    simp at h
  | p :: ps, cm :: cms, x :: xs, h, hv => by
    have ih := checkpoints_text ps cms xs (by simpa using h) (fun k hk => hv k (List.mem_cons_of_mem _ hk))
    have h1 := checkpoint_text (GF := GF) p cm x.uf (hv x List.mem_cons_self)
    simp only [List.zip_cons_cons]
    iintro ⟨HA, HB⟩
    icases BigSepL.bigSepL_cons.1 $$ HA with ⟨A1, A2⟩
    icases BigSepL2.bigSepL2_cons.1 $$ HB with ⟨B1, B2⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [A1 B1]
    · iapply h1; isplitl [A1]
      · iexact A1
      iexact B1
    iapply ih; isplitl [A2]
    · iexact A2
    iexact B2

theorem leaseCheckpoint_text (l : Loc) (a : List CheckpointModel) (x : EtcdPb.LeaseCheckpointReqC)
    (hv : EtcdPb.leaseCheckpointReqUfValid x) :
    leaseCheckpointIs l a ∗ EtcdPb.leaseCheckpointReqUfRo (GF := GF) l x ⊢ LeaseCheckpointRequest.textRo l := by
  have hs := fun ps h => checkpoints_text (GF := GF) ps a x.checkpoints h (fun k hk => ufWire_WFields (hv.2 k hk))
  haveI : ∀ (q : Loc) (k : CheckpointModel), Persistent (checkpointIs (GF := GF) q k) := by
    intro q k; unfold checkpointIs; infer_instance
  unfold leaseCheckpointIs EtcdPb.leaseCheckpointReqUfRo LeaseCheckpointRequest.textRo
  iintro ⟨⟨%h, %s, %ps, #F, #B, %hl, #L⟩, #HU, %s2, %ps2, #F2, #B2, #L2⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ F F2
  subst e1
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ B B2
  subst e2
  isplitr
  · ipureintro; exact h
  isplitr
  · iexists s, ps
    isplitr
    · iexact F
    isplitr
    · iexact B
    iapply hs ps hl
    isplitr
    · iexact L
    iexact L2
  iexists x.uf
  isplitr
  · iexact HU
  ipureintro; exact ufWire_WFields hv.1

theorem permission_text (p : Loc) (w : auth.PermW) : auth.ownPermW (GF := GF) p w ⊢ Permission.textRo p := by
  unfold auth.ownPermW Permission.textRo EtcdPb.pbUfRo
  iintro ⟨%h, %k, %re, %uf, %ub, #F1, #F2, #F3, #F4, #B4, -, #B2, #B3, %hw⟩
  isplitr
  · ipureintro; exact h.1
  isplitr
  · iexists _; iexact F1
  isplitr
  · iexists _, _; isplitr
    · iexact F2
    iexact B2
  isplitr
  · iexists _, _; isplitr
    · iexact F3
    iexact B3
  iexists ub
  isplitr
  · iexists uf; isplitr
    · iexact F4
    iexact B4
  ipureintro; exact ufWire_WFields hw

theorem authRoleGrantPermission_text (l : Loc) (a : GoString × Option auth.PermW) (x : EtcdPb.AuthRoleGrantPermissionReqC)
    (hv : EtcdPb.authRoleGrantPermissionReqUfValid x) :
    authRoleGrantPermissionIs l a ∗ EtcdPb.grantPermReqUfRo (GF := GF) l x ⊢ AuthRoleGrantPermissionRequest.textRo l := by
  unfold authRoleGrantPermissionIs auth.roleGrantPermissionReqIs EtcdPb.grantPermReqUfRo AuthRoleGrantPermissionRequest.textRo
  iintro ⟨⟨%h, #F1, %p, #F2, HP⟩, #HU, -⟩
  isplitr
  · ipureintro; exact h
  isplitr
  · iexists _; iexact F1
  isplitl [HP]
  · iexists p
    isplitr
    · iexact F2
    rcases a with ⟨n, _ | w⟩
    · ileft; iexact HP
    · icases HP with ⟨HP, -⟩
      iright; iapply permission_text; iexact HP
  iexists x.uf
  isplitr
  · iexact HU
  ipureintro; exact ufWire_WFields hv.1

theorem clusterMemberAttrSet_text (l : Loc) (a : MemberAttrModel) (x : EtcdPb.ClusterMemberAttrSetReqC)
    (hv : EtcdPb.clusterMemberAttrSetReqUfValid x) :
    memberAttrSetIs l a ∗ EtcdPb.memberAttrSetReqUfRo (GF := GF) l x ⊢ ClusterMemberAttrSetRequest.textRo l := by
  unfold memberAttrSetIs EtcdPb.memberAttrSetReqUfRo ClusterMemberAttrSetRequest.textRo
  iintro ⟨⟨%h, %p, %s, #F1, #F2, %hp, #G1, #G2, #B2⟩, #HU, %q, #F2', #HQ⟩
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ F2 F2'
  subst e
  isplitr
  · ipureintro; exact h
  isplitr
  · iexists _; iexact F1
  isplitr
  · iexists p
    isplitr
    · iexact F2
    rcases hm : x.memberAttributes with _ | m
    · simp only [hm, EtcdPb.optUfRo]
      ileft; iexact HQ
    · simp only [hm, EtcdPb.optUfRo]
      iright
      unfold Attributes.textRo
      isplitr
      · ipureintro; exact hp
      isplitr
      · iexists _; iexact G1
      isplitr
      · iexists _, _; isplitr
        · iexact G2
        iexact B2
      iexists m.uf
      isplitr
      · iexact HQ
      ipureintro; exact ufWire_WFields (hv.2 m hm)
  iexists x.uf
  isplitr
  · iexact HU
  ipureintro; exact ufWire_WFields hv.1

/-! ## The fields together -/

/-- A field of the request: what the applier's view and the decoder's give of a set one. -/
theorem irrField_text {C : Type} (p : Loc) (F : GoString) (Q R : Loc → IProp GF) (U : Loc → C → IProp GF) (oc : Option C)
    (h : ∀ l x, oc = some x → Q l ∗ U l x ⊢ ⌜l = null⌝ ∨ R l) :
    irrField p F Q ∗ EtcdPb.irrUfField p F (fun q => EtcdPb.optUfRo U q oc) ⊢
      ∃ f : Loc, p.[etcdserverpb.InternalRaftRequest, F] ↦□ f ∗ (⌜f = null⌝ ∨ R f) := by
  unfold EtcdPb.irrUfField
  iintro ⟨⟨%l, #A, HQ⟩, %l2, #A2, HU⟩
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ A A2
  subst e
  iexists l
  isplitr
  · iexact A
  cases hc : oc with
  | none =>
    simp only [EtcdPb.optUfRo]
    ileft; iexact HU
  | some x =>
    simp only [EtcdPb.optUfRo]
    iapply h l x hc
    isplitl [HQ]
    · iexact HQ
    iexact HU

theorem optReq_text {α : Type} (l : Loc) (o : Option α) (P : Loc → α → IProp GF) (U R : IProp GF) (h : ∀ a, P l a ∗ U ⊢ R) :
    optReqIs l o P ∗ U ⊢ ⌜l = null⌝ ∨ R := by
  cases o with
  | none => simp only [optReqIs]; iintro ⟨%h, -⟩; ileft; ipureintro; exact h
  | some a => simp only [optReqIs]; iintro H; iright; iapply h a; iexact H

/-- The two views of a compaction request. -/
theorem compactionField_text (p : Loc) (o : Option w64) :
    irrField p go!"Compaction" (fun l => optReqIs l o compactionIs) ∗
      irrField (GF := GF) p go!"Compaction" (fun l => optReqIs l o (fun c _ => compactionPhysIs c)) ⊢
      irrField p go!"Compaction" (fun l => optReqIs l o (fun l a => iprop(compactionIs l a ∗ compactionPhysIs l))) := by
  iintro ⟨⟨%l, #A, HQ⟩, %l2, #A2, HU⟩
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ A A2
  subst e
  iexists l
  isplitr
  · iexact A
  cases o with
  | none => simp only [optReqIs]; iexact HQ
  | some a =>
    simp only [optReqIs]
    isplitl [HQ]
    · iexact HQ
    iexact HU

/-- What `InternalRaftStringer.String`'s default case formats: the request, the seven fields it tests nil. -/
theorem irrText (p : Loc) (rq : IRRModel) (c : EtcdPb.IrrC) (hv : EtcdPb.irrUfValid c) :
    internalRaftRequestFullIs p rq ∗ EtcdPb.irrUfRo (GF := GF) p c ∗
      p.[etcdserverpb.InternalRaftRequest, go!"Put"] ↦□ (null : Loc) ∗
      p.[etcdserverpb.InternalRaftRequest, go!"Txn"] ↦□ (null : Loc) ∗
      p.[etcdserverpb.InternalRaftRequest, go!"LeaseGrant"] ↦□ (null : Loc) ∗
      p.[etcdserverpb.InternalRaftRequest, go!"LeaseRevoke"] ↦□ (null : Loc) ∗
      p.[etcdserverpb.InternalRaftRequest, go!"Authenticate"] ↦□ (null : Loc) ∗
      p.[etcdserverpb.InternalRaftRequest, go!"AuthUserAdd"] ↦□ (null : Loc) ∗
      p.[etcdserverpb.InternalRaftRequest, go!"AuthUserChangePassword"] ↦□ (null : Loc) ⊢ InternalRaftRequest.textRo p := by
  unfold internalRaftRequestFullIs internalRaftRequestIs irrMarshalExtraIs EtcdPb.irrUfRo InternalRaftRequest.textRo
  haveI := fun q => EtcdPb.optUfRo_pers (GF := GF) (fun q (x : EtcdPb.irrWLeaseCheckpoint.C) => EtcdPb.leaseCheckpointReqUfRo q x)
    (fun p x => EtcdPb.leaseCheckpointReqUfRo_persistent p x) q c.leaseCheckpoint
  haveI := fun q => EtcdPb.optUfRo_pers (GF := GF) (fun q (x : EtcdPb.irrWAuthRoleGrantPermission.C) => EtcdPb.grantPermReqUfRo q x)
    (fun p x => EtcdPb.grantPermReqUfRo_persistent p x) q c.authRoleGrantPermission
  haveI := fun q => EtcdPb.optUfRo_pers (GF := GF) (fun q (x : EtcdPb.irrWClusterMemberAttrSet.C) => EtcdPb.memberAttrSetReqUfRo q x)
    (fun p x => EtcdPb.memberAttrSetReqUfRo_persistent p x) q c.clusterMemberAttrSet
  iintro ⟨⟨⟨%hp, #IID, #IHeader, #IRange, #IPut, #IDeleteRange, #ITxn, #ICompaction, #ILeaseGrant, #ILeaseRevoke, #IAlarm, #ILeaseCheckpoint, #ILeaseRevokeClaim, #ILeasePrimary, #IAuthEnable, #IAuthDisable, #IAuthStatus, #IAuthenticate, #IAuthUserAdd, #IAuthUserDelete, #IAuthUserGet, #IAuthUserChangePassword, #IAuthUserGrantRole, #IAuthUserRevokeRole, #IAuthUserList, #IAuthRoleList, #IAuthRoleAdd, #IAuthRoleDelete, #IAuthRoleGet, #IAuthRoleGrantPermission, #IAuthRoleRevokePermission, #IClusterVersionSet, #IClusterMemberAttrSet, #IDowngradeInfoSet, #IDowngradeVersionTest⟩, #XCompaction, -, -, -, -, -, #XDvt, -, -⟩,
    ⟨#HU, #UHeader, #URange, -, #UDeleteRange, -, #UCompaction, -, -, #UAlarm, #ULeaseCheckpoint, #ULeasePrimary, #UAuthEnable, #UAuthDisable, #UAuthStatus, -, -, #UAuthUserDelete, #UAuthUserGet, -, #UAuthUserGrantRole, #UAuthUserRevokeRole, #UAuthUserList, #UAuthRoleList, #UAuthRoleAdd, #UAuthRoleDelete, #UAuthRoleGet, #UAuthRoleGrantPermission, #UAuthRoleRevokePermission, #UClusterVersionSet, #UClusterMemberAttrSet, #UDowngradeInfoSet, #UDowngradeVersionTest⟩,
    #NPut, #NTxn, #NLeaseGrant, #NLeaseRevoke, #NAuthenticate, #NAuthUserAdd, #NAuthUserChangePassword⟩
  isplitr
  · ipureintro; exact hp
  -- `Header`
  isplitr
  · iapply irrField_text p _ _ _ _ c.header (fun l x hx => optReq_text l _ _ _ _ (fun a => header_text l a _
      (ufWire_WFields (EtcdPb.irrUfValid_header hv x hx _ (List.mem_singleton_self _)))))
    isplitr
    · iexact IHeader
    iexact UHeader
  -- `ID`
  isplitr
  · iexists _; iexact IID
  -- `Range`
  isplitr
  · iapply irrField_text p _ _ _ _ c.range (fun l x hx => optReq_text l _ _ _ _ (fun a => range_text l a _
      (ufWire_WFields (EtcdPb.irrUfValid_range hv x hx _ (List.mem_singleton_self _)))))
    isplitr
    · iexact IRange
    iexact URange
  -- `Put`
  isplitr
  · iexists null
    isplitr
    · iexact NPut
    ileft; ipureintro; rfl
  -- `DeleteRange`
  isplitr
  · iapply irrField_text p _ _ _ _ c.deleteRange (fun l x hx => optReq_text l _ _ _ _ (fun a => deleteRange_text l a _
      (ufWire_WFields (EtcdPb.irrUfValid_deleteRange hv x hx _ (List.mem_singleton_self _)))))
    isplitr
    · iexact IDeleteRange
    iexact UDeleteRange
  -- `Txn`
  isplitr
  · iexists null
    isplitr
    · iexact NTxn
    ileft; ipureintro; rfl
  -- `Compaction`
  isplitr
  · ihave IC := compactionField_text p rq.compaction $$ [ICompaction XCompaction]
    · isplitr
      · iexact ICompaction
      iexact XCompaction
    iapply irrField_text p _ (fun l => optReqIs l rq.compaction (fun l a => iprop(compactionIs l a ∗ compactionPhysIs l))) _ _ c.compaction
      (fun l x hx => optReq_text l rq.compaction (fun l a => iprop(compactionIs l a ∗ compactionPhysIs l)) _ _ (fun a => compaction_text l a _
      (ufWire_WFields (EtcdPb.irrUfValid_compaction hv x hx _ (List.mem_singleton_self _)))))
    isplitl [IC]
    · iexact IC
    iexact UCompaction
  -- `LeaseGrant`
  isplitr
  · iexists null
    isplitr
    · iexact NLeaseGrant
    ileft; ipureintro; rfl
  -- `LeaseRevoke`
  isplitr
  · iexists null
    isplitr
    · iexact NLeaseRevoke
    ileft; ipureintro; rfl
  -- `Alarm`
  isplitr
  · iapply irrField_text p _ _ _ _ c.alarm (fun l x hx => optReq_text l _ _ _ _ (fun a => alarm_text l a _
      (ufWire_WFields (EtcdPb.irrUfValid_alarm hv x hx _ (List.mem_singleton_self _)))))
    isplitr
    · iexact IAlarm
    iexact UAlarm
  -- `LeaseCheckpoint`
  isplitr
  · iapply irrField_text p _ _ _ _ c.leaseCheckpoint (fun l x hx => optReq_text l _ _ _ _ (fun a => leaseCheckpoint_text l a x
      ((EtcdPb.irrLv_leaseCheckpointReq x).1 (EtcdPb.irrUfValid_leaseCheckpoint hv x hx))))
    isplitr
    · iexact ILeaseCheckpoint
    iexact ULeaseCheckpoint
  -- `LeaseRevokeClaim`
  isplitr
  · iexists _; iexact ILeaseRevokeClaim
  -- `LeasePrimary`
  isplitr
  · iapply irrField_text p _ _ _ _ c.leasePrimary (fun l x hx => optReq_text l _ _ _ _ (fun a => leasePrimary_text l a _
      (ufWire_WFields (EtcdPb.irrUfValid_leasePrimary hv x hx _ (List.mem_singleton_self _)))))
    isplitr
    · iexact ILeasePrimary
    iexact ULeasePrimary
  -- `AuthEnable`
  isplitr
  · iapply irrField_text p _ _ _ _ c.authEnable (fun l x hx => authEnable_text l _ _
      (ufWire_WFields (EtcdPb.irrUfValid_authEnable hv x hx _ (List.mem_singleton_self _))))
    isplitr
    · iexact IAuthEnable
    iexact UAuthEnable
  -- `AuthDisable`
  isplitr
  · iapply irrField_text p _ _ _ _ c.authDisable (fun l x hx => authDisable_text l _ _
      (ufWire_WFields (EtcdPb.irrUfValid_authDisable hv x hx _ (List.mem_singleton_self _))))
    isplitr
    · iexact IAuthDisable
    iexact UAuthDisable
  -- `AuthStatus`
  isplitr
  · iapply irrField_text p _ _ _ _ c.authStatus (fun l x hx => authStatus_text l _ _
      (ufWire_WFields (EtcdPb.irrUfValid_authStatus hv x hx _ (List.mem_singleton_self _))))
    isplitr
    · iexact IAuthStatus
    iexact UAuthStatus
  -- `Authenticate`
  isplitr
  · iexists null
    isplitr
    · iexact NAuthenticate
    ileft; ipureintro; rfl
  -- `AuthUserAdd`
  isplitr
  · iexists null
    isplitr
    · iexact NAuthUserAdd
    ileft; ipureintro; rfl
  -- `AuthUserDelete`
  isplitr
  · iapply irrField_text p _ _ _ _ c.authUserDelete (fun l x hx => optReq_text l _ _ _ _ (fun a => authUserDelete_text l a _
      (ufWire_WFields (EtcdPb.irrUfValid_authUserDelete hv x hx _ (List.mem_singleton_self _)))))
    isplitr
    · iexact IAuthUserDelete
    iexact UAuthUserDelete
  -- `AuthUserGet`
  isplitr
  · iapply irrField_text p _ _ _ _ c.authUserGet (fun l x hx => optReq_text l _ _ _ _ (fun a => authUserGet_text l a _
      (ufWire_WFields (EtcdPb.irrUfValid_authUserGet hv x hx _ (List.mem_singleton_self _)))))
    isplitr
    · iexact IAuthUserGet
    iexact UAuthUserGet
  -- `AuthUserChangePassword`
  isplitr
  · iexists null
    isplitr
    · iexact NAuthUserChangePassword
    ileft; ipureintro; rfl
  -- `AuthUserGrantRole`
  isplitr
  · iapply irrField_text p _ _ _ _ c.authUserGrantRole (fun l x hx => optReq_text l _ _ _ _ (fun a => authUserGrantRole_text l a _
      (ufWire_WFields (EtcdPb.irrUfValid_authUserGrantRole hv x hx _ (List.mem_singleton_self _)))))
    isplitr
    · iexact IAuthUserGrantRole
    iexact UAuthUserGrantRole
  -- `AuthUserRevokeRole`
  isplitr
  · iapply irrField_text p _ _ _ _ c.authUserRevokeRole (fun l x hx => optReq_text l _ _ _ _ (fun a => authUserRevokeRole_text l a _
      (ufWire_WFields (EtcdPb.irrUfValid_authUserRevokeRole hv x hx _ (List.mem_singleton_self _)))))
    isplitr
    · iexact IAuthUserRevokeRole
    iexact UAuthUserRevokeRole
  -- `AuthUserList`
  isplitr
  · iapply irrField_text p _ _ _ _ c.authUserList (fun l x hx => authUserList_text l _ _
      (ufWire_WFields (EtcdPb.irrUfValid_authUserList hv x hx _ (List.mem_singleton_self _))))
    isplitr
    · iexact IAuthUserList
    iexact UAuthUserList
  -- `AuthRoleList`
  isplitr
  · iapply irrField_text p _ _ _ _ c.authRoleList (fun l x hx => authRoleList_text l _ _
      (ufWire_WFields (EtcdPb.irrUfValid_authRoleList hv x hx _ (List.mem_singleton_self _))))
    isplitr
    · iexact IAuthRoleList
    iexact UAuthRoleList
  -- `AuthRoleAdd`
  isplitr
  · iapply irrField_text p _ _ _ _ c.authRoleAdd (fun l x hx => optReq_text l _ _ _ _ (fun a => authRoleAdd_text l a _
      (ufWire_WFields (EtcdPb.irrUfValid_authRoleAdd hv x hx _ (List.mem_singleton_self _)))))
    isplitr
    · iexact IAuthRoleAdd
    iexact UAuthRoleAdd
  -- `AuthRoleDelete`
  isplitr
  · iapply irrField_text p _ _ _ _ c.authRoleDelete (fun l x hx => optReq_text l _ _ _ _ (fun a => authRoleDelete_text l a _
      (ufWire_WFields (EtcdPb.irrUfValid_authRoleDelete hv x hx _ (List.mem_singleton_self _)))))
    isplitr
    · iexact IAuthRoleDelete
    iexact UAuthRoleDelete
  -- `AuthRoleGet`
  isplitr
  · iapply irrField_text p _ _ _ _ c.authRoleGet (fun l x hx => optReq_text l _ _ _ _ (fun a => authRoleGet_text l a _
      (ufWire_WFields (EtcdPb.irrUfValid_authRoleGet hv x hx _ (List.mem_singleton_self _)))))
    isplitr
    · iexact IAuthRoleGet
    iexact UAuthRoleGet
  -- `AuthRoleGrantPermission`
  isplitr
  · iapply irrField_text p _ _ _ _ c.authRoleGrantPermission (fun l x hx => optReq_text l _ _ _ _ (fun a => authRoleGrantPermission_text l a x
      ((EtcdPb.irrLv_authRoleGrantPermissionReq x).1 (EtcdPb.irrUfValid_authRoleGrantPermission hv x hx))))
    isplitr
    · iexact IAuthRoleGrantPermission
    iexact UAuthRoleGrantPermission
  -- `AuthRoleRevokePermission`
  isplitr
  · iapply irrField_text p _ _ _ _ c.authRoleRevokePermission (fun l x hx => optReq_text l _ _ _ _ (fun a => authRoleRevokePermission_text l a _
      (ufWire_WFields (EtcdPb.irrUfValid_authRoleRevokePermission hv x hx _ (List.mem_singleton_self _)))))
    isplitr
    · iexact IAuthRoleRevokePermission
    iexact UAuthRoleRevokePermission
  -- `ClusterVersionSet`
  isplitr
  · iapply irrField_text p _ _ _ _ c.clusterVersionSet (fun l x hx => optReq_text l _ _ _ _ (fun a => clusterVersionSet_text l a _
      (ufWire_WFields (EtcdPb.irrUfValid_clusterVersionSet hv x hx _ (List.mem_singleton_self _)))))
    isplitr
    · iexact IClusterVersionSet
    iexact UClusterVersionSet
  -- `ClusterMemberAttrSet`
  isplitr
  · iapply irrField_text p _ _ _ _ c.clusterMemberAttrSet (fun l x hx => optReq_text l _ _ _ _ (fun a => clusterMemberAttrSet_text l a x
      ((EtcdPb.irrLv_clusterMemberAttrSetReq x).1 (EtcdPb.irrUfValid_clusterMemberAttrSet hv x hx))))
    isplitr
    · iexact IClusterMemberAttrSet
    iexact UClusterMemberAttrSet
  -- `DowngradeInfoSet`
  isplitr
  · iapply irrField_text p _ _ _ _ c.downgradeInfoSet (fun l x hx => optReq_text l _ _ _ _ (fun a => downgradeInfoSet_text l a _
      (ufWire_WFields (EtcdPb.irrUfValid_downgradeInfoSet hv x hx _ (List.mem_singleton_self _)))))
    isplitr
    · iexact IDowngradeInfoSet
    iexact UDowngradeInfoSet
  -- `DowngradeVersionTest`
  isplitr
  · iapply irrField_text p _ _ _ _ c.downgradeVersionTest (fun l x hx => downgradeVersionTest_text l _ _
      (ufWire_WFields (EtcdPb.irrUfValid_downgradeVersionTest hv x hx _ (List.mem_singleton_self _))))
    isplitr
    · iexact XDvt
    iexact UDowngradeVersionTest
  iexists c.uf
  isplitr
  · iexact HU
  ipureintro; exact ufWire_WFields hv.1

end laws

end apply
end EtcdGrove
end Perennial
